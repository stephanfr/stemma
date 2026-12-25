//! Loops. For a proof, a loop is cut: what is claimed about it holds when it is
//! reached, and if it holds at the start of any one iteration, it holds at the
//! start of the next. Nothing is said about whether the loop ever ends.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::time::Duration;

use num_bigint::BigUint;
use stemma_core::Op;
use stemma_core::ast::{Expr, Program, StatementKind, Type};
use stemma_solver::z3::ast::Bool;
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::Value;

use crate::contract::Scope;
use crate::encode::{self, Encoded, Term};
use crate::execute::{
    Execution, Leaving, Loops, Loose, Obligation, Run, Shape, State, Unsupported, What, merge,
};
use crate::memory::{Cell, Content, same_log};

/// What was found out about a loop when it was looked at before. Using it again
/// only saves time: what is true of the loop is proved each time.
#[derive(Default, Clone)]
pub(crate) struct Learned {
    /// Guesses that turned out wrong, by number.
    wrong: HashSet<usize>,
    /// Places in the program's own memory that the loop writes to.
    written: BTreeMap<(usize, u64), (Type, u64)>,
}

/// Something simple that is often true of a loop that counts.
#[derive(Debug, Clone, PartialEq)]
struct Guess<'a> {
    variable: &'a str,
    how: Op,
    other: Side<'a>,
}

#[derive(Debug, Clone, PartialEq)]
enum Side<'a> {
    Variable(&'a str),
    Constant(BigUint),
    /// What the variable was when the loop was reached.
    Start,
    /// The other way round: at least what it was.
    AtLeastStart,
    /// It has the same remainder as at the start.
    Steps(BigUint),
}

/// More than a readable loop has any use for.
const GUESSES: usize = 60;

impl<'a> Execution<'a> {
    pub(crate) fn go_around(
        &mut self,
        shape: &Shape<'a>,
        head: usize,
        entry: State<'a>,
    ) -> Run<Leaving<'a>> {
        match self.loops {
            Loops::Refuse => Err(problem(shape, head, "a loop".into())),
            Loops::Cut => self.cut(shape, head, entry),
            Loops::Unroll(times) => {
                let mut all = Leaving::default();
                let mut state = entry;
                for n in 0..times {
                    self.claims(shape, head, &state, n == 0)?;
                    let mut ways = self.follow(shape, Some(head), state)?;
                    all.ends(&mut ways);
                    all.left.append(&mut ways.left);
                    if ways.back.is_empty() {
                        break;
                    }
                    state = merge(ways.back);
                }
                Ok(all)
            }
        }
    }

    fn cut(&mut self, shape: &Shape<'a>, head: usize, entry: State<'a>) -> Run<Leaving<'a>> {
        let block = &shape.program.blocks[head];
        let id = block.loop_id.as_deref().expect("a loop");
        self.loose.push(Loose {
            instance: shape.program.instance.clone(),
            id: id.into(),
            source: block.ending.source,
            claimed: self.contracts.loops.contains_key(&(&*shape.program.instance, id)),
        });
        self.claims(shape, head, &entry, true)?;

        let key = (self.path.clone(), block.name.clone());
        let mut learned = self.learned.get(&key).cloned().unwrap_or_default();
        let assigned = assigned(shape, head);
        let guesses = guesses(shape, head, &entry, &assigned);
        for (n, guess) in guesses.iter().enumerate() {
            if !learned.wrong.contains(&n) && !self.right(guess, &entry, &entry) {
                learned.wrong.insert(n);
            }
        }
        loop {
            let mark = self.mark();
            let start = self.any_iteration(&entry, &assigned, &learned);
            let start = start.map_err(|reason| problem(shape, head, reason))?;
            for (_, t) in self.claimed(shape, head) {
                let holds = self.claim(shape, &start, t);
                let holds = holds.map_err(|reason| problem(shape, head, reason))?;
                self.facts.push(start.when.implies(&holds));
            }
            for (n, guess) in guesses.iter().enumerate() {
                if !learned.wrong.contains(&n) {
                    self.facts.push(start.when.implies(self.truth(guess, &entry, &start)));
                }
            }
            let mut ways = self.follow(shape, Some(head), start.clone())?;
            let mut again = false;
            if !ways.back.is_empty() {
                let back = merge(std::mem::take(&mut ways.back));
                again = changes(&start, &back, &mut learned)
                    .map_err(|reason| problem(shape, head, reason))?;
                if !again {
                    for (n, guess) in guesses.iter().enumerate() {
                        if !learned.wrong.contains(&n) && !self.right(guess, &entry, &back) {
                            learned.wrong.insert(n);
                            again = true;
                        }
                    }
                }
                if !again {
                    self.claims(shape, head, &back, false)?;
                }
            }
            if !again {
                self.learned.insert(key, learned);
                return Ok(ways);
            }
            self.go_back(&mark);
        }
    }

    fn claimed(
        &self,
        shape: &Shape<'a>,
        head: usize,
    ) -> impl Iterator<Item = &'a (stemma_spec::Place, stemma_spec::checked::Truth)> + use<'a> {
        let id = shape.program.blocks[head].loop_id.as_deref().expect("a loop");
        let found = self.contracts.loops.get(&(&*shape.program.instance, id)).copied();
        found.into_iter().flat_map(|l| &l.keeps)
    }

    /// Something that the user claims about a loop.
    fn claim(
        &self,
        shape: &Shape<'a>,
        state: &State<'a>,
        t: &stemma_spec::checked::Truth,
    ) -> Encoded<Bool> {
        let args: Vec<Term> =
            shape.program.params.iter().map(|p| state.variables[p.name.as_str()].clone()).collect();
        let variable = |name: &str| -> Encoded<Term> {
            if state.lost.contains(name) {
                return Err("a pointer that changes in a loop".into());
            }
            let found = state.variables.get(name).cloned();
            found.ok_or_else(|| "a claim about a variable that has no value yet".into())
        };
        let inside = |v: &Value| match v {
            Value::Local(name) => variable(name),
            Value::Held(name, record) => {
                let pointer = variable(name)?;
                let def = self.symbols.package.types.iter().find(|t| t.name == *record);
                let fields = def.expect("resolved").fields.iter().map(|f| {
                    let offset = f.offset.ok_or("a type without a layout")?;
                    let by = crate::whole::Nat::constant(64, &offset.into());
                    let place = pointer.pointer().add(&by, self.symbols);
                    let load = |ty| Ok(state.memory.load(&place, ty, self.symbols)?.value);
                    let value = match f.ty {
                        Type::Bool => {
                            let zero = self.symbols.bits(8, &BigUint::ZERO);
                            let value: Encoded<Term> = load(&Type::Bv(8));
                            Term::Bool(value?.equals(&zero).not())
                        }
                        _ => load(&f.ty)?,
                    };
                    Ok((f.name.clone(), value))
                });
                Ok(Term::Rec(record.clone(), fields.collect::<Encoded<_>>()?))
            }
            _ => unreachable!("only these belong to loops"),
        };
        let mut scope = Scope::new(self.symbols, &args).in_memory(&state.memory, &state.memory);
        scope.inside = Some(&inside);
        scope.truth(t)
    }

    /// What the user claims has to hold here.
    fn claims(
        &mut self,
        shape: &Shape<'a>,
        head: usize,
        state: &State<'a>,
        first: bool,
    ) -> Run<()> {
        let block = &shape.program.blocks[head];
        for (claim, (_, t)) in self.claimed(shape, head).enumerate() {
            let holds = self.claim(shape, state, t);
            let holds = holds.map_err(|reason| problem(shape, head, reason))?;
            let id = block.loop_id.clone().expect("a loop");
            self.obligations.push(Obligation {
                fails: Bool::and(&[&state.when, &holds.not()]),
                facts: self.facts.len(),
                what: What::Claim { id, claim, first },
                instance: shape.program.instance.clone(),
                source: block.ending.source,
            });
            self.facts.push(state.when.implies(&holds));
        }
        Ok(())
    }

    /// The start of some iteration: everything that the loop can change has any
    /// value.
    fn any_iteration(
        &self,
        entry: &State<'a>,
        assigned: &BTreeSet<&'a str>,
        learned: &Learned,
    ) -> Encoded<State<'a>> {
        let mut state = entry.clone();
        let package = self.symbols.package;
        for (name, term) in &mut state.variables {
            if !assigned.contains(name) {
                continue;
            }
            match again(name, term, self.symbols) {
                Some(any) => *term = any,
                None => drop(state.lost.insert(name)),
            }
        }
        state.variables.retain(|name, _| !state.lost.contains(name));
        for ((region, at), (ty, bytes)) in &learned.written {
            if crate::contract::has_pointer(package, ty) {
                return Err("a pointer in a local variable, which changes in a loop".into());
            }
            let own = state.memory.own.get_mut(region).expect("made before the loop");
            let always = own.cells.get(at).is_some_and(|c| c.written.as_bool() == Some(true));
            let written = match always {
                true => Bool::from_bool(true),
                false => Bool::fresh_const("written"),
            };
            let value = Term::fresh("memory", ty, self.symbols)?;
            own.cells.insert(*at, Cell { written, ..Cell::value(ty, *bytes, value) });
        }
        Ok(state)
    }

    fn truth(&self, guess: &Guess<'a>, entry: &State<'a>, state: &State<'a>) -> Bool {
        let apply = |op, args: &[Term]| {
            encode::apply(op, &[], args, self.symbols).expect("on fixed-width integers")
        };
        let now = state.variables[guess.variable].clone();
        let start = || entry.variables[guess.variable].clone();
        let constant = |n: &BigUint| {
            let width = match &now {
                Term::Bv(b) => b.get_size(),
                Term::Nat(n) => n.width,
                _ => unreachable!("only fixed-width integers"),
            };
            self.symbols.bits(width, n)
        };
        let other = match &guess.other {
            Side::Variable(name) => entry.variables[name].clone(),
            Side::Constant(n) => constant(n),
            Side::Start => start(),
            Side::AtLeastStart => return apply(guess.how, &[start(), now]).bool(),
            Side::Steps(n) => {
                let rest = |of| apply(Op::Urem, &[of, constant(n)]);
                return rest(now.clone()).equals(&rest(start()));
            }
        };
        apply(guess.how, &[now, other]).bool()
    }

    /// Whether a guess is proved to be true here.
    fn right(&self, guess: &Guess<'a>, entry: &State<'a>, state: &State<'a>) -> bool {
        let wrong = self.truth(guess, entry, state).not();
        let limits = self.options.limits;
        // A guess that takes long is not worth it.
        let limits = Limits { time: limits.time.min(Duration::from_secs(1)), ..limits };
        let general = self.symbols.facts();
        let query = Query::new(general.iter().chain(&self.facts).chain([&state.when, &wrong]));
        matches!(query.ask(limits), Answer::Unsatisfiable)
            && (!self.options.cross_check || matches!(query.ask_cvc5(limits), Ok(Some(false))))
    }
}

fn problem(shape: &Shape, head: usize, reason: String) -> Unsupported {
    Unsupported {
        reason,
        instance: shape.program.instance.clone(),
        source: Some(shape.program.blocks[head].ending.source),
    }
}

/// Any value of the type that a term has. `None` for pointers.
fn again(name: &str, term: &Term, symbols: &crate::symbols::Symbols) -> Option<Term> {
    let fresh = |ty: &Type| Term::fresh(name, ty, symbols).ok();
    match term {
        Term::Unit => Some(Term::Unit),
        Term::Bool(_) => fresh(&Type::Bool),
        Term::Bv(b) => fresh(&Type::Bv(b.get_size())),
        Term::Nat(n) => fresh(&Type::Bv(n.width)),
        Term::Int(_) => fresh(&Type::Int),
        Term::Ptr(_) => None,
        Term::Rec(record, fields) => {
            let fields = fields.iter().map(|(f, t)| Some((f.clone(), again(name, t, symbols)?)));
            Some(Term::Rec(record.clone(), fields.collect::<Option<_>>()?))
        }
    }
}

/// Notes the places in memory that differ after an iteration, and says whether
/// there are new ones.
fn changes(before: &State, after: &State, learned: &mut Learned) -> Encoded<bool> {
    let mut found = false;
    if !same_log(&before.memory.log, &after.memory.log) {
        return Err("a loop that writes to memory that the function was given".into());
    }
    for (n, old) in &before.memory.own {
        let new = after.memory.own.get(n).ok_or("memory that a loop loses")?;
        if new.live != old.live {
            return Err("memory whose life ends in a loop".into());
        }
        let places: BTreeSet<&u64> = old.cells.keys().chain(new.cells.keys()).collect();
        for at in places {
            let (x, y) = (old.cells.get(at), new.cells.get(at));
            if x == y {
                continue;
            }
            let ty = |c: &Cell| match &c.content {
                Content::Value(ty, _) => Some(ty.clone()),
                _ => None,
            };
            let (Some(cell), Some(new)) = (y, y.and_then(ty)) else {
                return Err("memory that a loop uses for different things".into());
            };
            if x.is_some_and(|x| ty(x).as_ref() != Some(&new)) {
                return Err("memory that a loop uses for different things".into());
            }
            let new = learned.written.insert((*n, *at), (new, cell.bytes));
            found |= new.is_none();
        }
    }
    Ok(found)
}

/// The variables that some block of the loop assigns.
fn assigned<'a>(shape: &Shape<'a>, head: usize) -> BTreeSet<&'a str> {
    let program: &'a Program = shape.program;
    let blocks = shape.bodies[&head].iter().map(|b| &program.blocks[*b]);
    blocks.flat_map(|b| &b.statements).filter_map(|s| s.kind.target()).collect()
}

/// Collects the comparisons in an expression, and the constants that are added.
fn look<'a>(e: &'a Expr, compared: &mut Vec<&'a Expr>, steps: &mut BTreeSet<BigUint>) {
    if let Expr::Op { op, args, .. } = e {
        match op {
            Op::Ult | Op::Ule | Op::Slt | Op::Sle | Op::Eq | Op::Ne => compared.extend(args),
            Op::Bvadd | Op::Bvsub => steps.extend(args.iter().filter_map(|a| match a {
                Expr::Bv { value, .. } if *value > BigUint::from(1u8) => Some(value.clone()),
                _ => None,
            })),
            _ => {}
        }
    }
    e.children().into_iter().for_each(|child| look(child, compared, steps));
}

/// Counters stay below what they are compared with, only go one way, and go in
/// steps. Which of these are true is for the solver to say.
fn guesses<'a>(
    shape: &Shape<'a>,
    head: usize,
    entry: &State<'a>,
    assigned: &BTreeSet<&'a str>,
) -> Vec<Guess<'a>> {
    let program: &'a Program = shape.program;
    let blocks: Vec<_> = shape.bodies[&head].iter().map(|b| &program.blocks[*b]).collect();
    let (mut compared, mut steps) = (vec![], BTreeSet::new());
    let mut defined: HashMap<&str, Vec<&'a Expr>> = HashMap::new();
    for block in &blocks {
        for s in &block.statements {
            for e in s.kind.exprs() {
                look(e, &mut compared, &mut steps);
            }
            if let StatementKind::Assign { target, value } = &s.kind {
                defined.entry(target).or_default().push(value);
            }
        }
        block.ending.kind.expr().iter().for_each(|e| look(e, &mut compared, &mut steps));
    }
    // Everything that the compared values are made of.
    let (mut related, mut constants) = (vec![], vec![]);
    let mut waiting = compared;
    let mut seen = HashSet::new();
    while let Some(e) = waiting.pop() {
        match e {
            Expr::Var(name) => {
                if seen.insert(name.as_str()) {
                    related.push(name.as_str());
                    waiting.extend(defined.get(name.as_str()).into_iter().flatten());
                }
            }
            Expr::Bv { value, .. } if !constants.contains(value) => constants.push(value.clone()),
            _ => waiting.extend(e.children()),
        }
    }
    let width = |name: &str| match entry.variables.get(name) {
        Some(Term::Bv(b)) => Some(b.get_size()),
        Some(Term::Nat(n)) => Some(n.width),
        _ => None,
    };
    related.retain(|name| width(name).is_some());
    related.sort_unstable();
    constants.sort_unstable();
    let mut all = vec![];
    for variable in related.iter().copied().filter(|v| assigned.contains(v)) {
        let width = width(variable);
        let mut add = |how, other| all.push(Guess { variable, how, other });
        for step in steps.iter().filter(|n| width.is_some_and(|w| n.bits() <= u64::from(w))) {
            add(Op::Eq, Side::Steps(step.clone()));
        }
        for how in [Op::Ule, Op::Sle] {
            add(how, Side::Start);
            add(how, Side::AtLeastStart);
            for other in related.iter().filter(|o| !assigned.contains(*o)) {
                if entry.variables.contains_key(other) && self::same_width(entry, variable, other) {
                    add(how, Side::Variable(other));
                }
            }
            for n in constants.iter().filter(|n| width.is_some_and(|w| n.bits() <= u64::from(w))) {
                add(how, Side::Constant(n.clone()));
            }
        }
    }
    all.truncate(GUESSES);
    all
}

fn same_width(entry: &State, a: &str, b: &str) -> bool {
    match (&entry.variables[a], &entry.variables[b]) {
        (Term::Bv(a), Term::Bv(b)) => a.get_size() == b.get_size(),
        (Term::Nat(a), Term::Nat(b)) => a.width == b.width,
        _ => false,
    }
}
