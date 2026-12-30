//! Runs a program on unknown values, following every path at once. Where paths
//! meet, their values are merged under the conditions that lead there. Loops
//! are in `loops.rs`.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;

use stemma_core::Op;
use stemma_core::ast::*;
use stemma_core::graph;
use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Int};
use stemma_spec::checked::{Bytes, Contract, Outcome, Truth};

use crate::check::Options;
use crate::contract::{Contracts, Part, Scope, valid_contents, valid_place, visit};
use crate::encode::{self, Term};
use crate::interpret::{Site, changed, payload, promise, statement_name};
use crate::loops::Learned;
use crate::memory::{Cell, Memory, Own, Within, certain, never};
use crate::pointer::{Base, Pointer, Way};
use crate::shared::{Tracked, Use, Watch, Who, claims, counts, stays};

use crate::symbols::Symbols;
use crate::whole::Nat;
use stemma_solver::{Answer, Query};

/// Something the engine cannot handle, which makes the function unsupported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub reason: String,
    /// The program it is in, and the location there.
    pub instance: String,
    pub source: Option<u32>,
}

pub(crate) type Run<T> = Result<T, Unsupported>;

/// One thing to prove: control never gets here with the condition false.
pub struct Obligation {
    /// True when the check fails.
    pub fails: Bool,
    /// How many of the facts were known by then.
    pub facts: usize,
    /// How many of those that are always true.
    pub learned: usize,
    pub what: What,
    pub instance: String,
    pub source: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum What {
    Check(String),
    /// The function ends with an exception that no contract allows.
    Raises(String),
    /// A call meets a condition that the callee's contract requires.
    Requires {
        callee: String,
        /// Counted from 0.
        condition: usize,
    },
    /// A call is given a valid object for a reference.
    Object {
        callee: String,
        /// Counted from 0.
        param: usize,
    },
    /// What a call is given keeps a rule of its type.
    Rule {
        callee: String,
        /// Counted from 0, among those that the callee relies on.
        rule: usize,
    },
    /// What the function returns or changes keeps a rule of its type. Counted
    /// from 0, among those of its contract.
    Kept(usize),
    /// The function only writes to objects that its contract says it changes,
    /// and leaves values in all their fields.
    Changes,
    /// What is claimed about a loop holds each time it starts over.
    Claim {
        /// The loop's ID.
        id: String,
        /// Counted from 0.
        claim: usize,
        /// Whether this is about the first time the loop is reached.
        first: bool,
    },
    /// The function does what this case of its contract says. Counted from 0.
    Case(usize),
    /// An atomic operation changes an object of this type only as the type
    /// allows the task that calls the function.
    Step(String),
    /// After each such change, the object still keeps a rule of its type.
    /// Counted from 0.
    Stays {
        ty: String,
        rule: usize,
    },
    /// What the function reads or writes without an atomic operation has nothing
    /// to do with what other tasks may do to an object of this type.
    Race(String),
    /// Bytes of the stream that were at their places in the ring of an object of
    /// this type are still there, unless their places were given up.
    Held(String),
}

/// What a value is that nothing determines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Free {
    Havoc,
    /// The result of a call, as far as the callee's contract leaves it open.
    Result(String),
    /// What the call raises.
    Raised(String),
    /// An object that the call changes or makes.
    Changed(String),
}

/// The ways a program can end, each with the condition for it.
#[derive(Default)]
pub struct Exits {
    pub returned: Option<(Bool, Term, Memory)>,
    pub raised: Vec<Raised>,
}

#[derive(Clone)]
pub struct Raised {
    pub when: Bool,
    pub kind: String,
    pub payload: Term,
    pub memory: Memory,
    /// Where it left the outermost program.
    pub source: u32,
}

/// What to do with a loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Loops {
    Refuse,
    /// Prove what is claimed about it, and assume nothing else afterwards. This
    /// covers every run.
    Cut,
    /// Go around so many times, and ignore runs that take longer. Good for
    /// finding mistakes, and never enough to prove anything.
    Unroll(usize),
}

/// A value that nothing determines, and when it is needed.
pub struct Choice {
    pub site: Site,
    pub free: Free,
    pub value: Term,
    pub when: Bool,
}

/// A loop that was cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loose {
    pub instance: String,
    pub id: String,
    pub source: u32,
    /// Whether the user has said something about it.
    pub claimed: bool,
}

/// A way out of a block that has two, and where the program was then.
pub(crate) struct Branch {
    /// The calls that lead there from the outermost program, each by its block
    /// and statement.
    pub path: Vec<(String, usize)>,
    pub instance: String,
    pub block: String,
    pub source: u32,
    /// When it is reached and the condition is false, and when it is true.
    pub ways: [Bool; 2],
    pub facts: usize,
}

pub struct Execution<'a> {
    pub symbols: &'a Symbols<'a>,
    pub(crate) options: &'a Options,
    programs: HashMap<(&'a str, bool), &'a Program>,
    pub loops: Loops,
    /// What is known: assertions already passed and assumptions, each only on
    /// the paths that reach it.
    pub facts: Vec<Bool>,
    pub obligations: Vec<Obligation>,
    pub choices: Vec<Choice>,
    pub(crate) contracts: &'a Contracts<'a>,
    /// The functions whose contracts were used instead of their code.
    pub relies_on: BTreeSet<String>,
    /// The assumptions met, with their reasons and places.
    pub assumptions: Vec<(AssumeReason, String, u32)>,
    pub loose: Vec<Loose>,
    /// What was found out about a loop, by the calls that lead to it and its
    /// first block.
    pub(crate) learned: HashMap<(Vec<(String, usize)>, String), Learned>,
    pub(crate) path: Vec<(String, usize)>,
    /// Instances being executed, outermost first.
    pub(crate) active: Vec<&'a str>,
    /// The memory when each of them was called.
    pub(crate) entered: Vec<Memory>,
    pub(crate) statements: usize,
    /// So many facts were known before the first statement.
    pub(crate) given: usize,
    /// How many loops are being followed one iteration at a time.
    pub(crate) around: usize,
    /// How many regions the program has made.
    pub(crate) made: usize,
    /// For code that is going to rely on the result: nothing is known but what
    /// the program itself computes and tests. That an assertion was passed says
    /// nothing, and memory that the program was given can change at any time.
    /// The branches are noted.
    pub(crate) wary: bool,
    pub(crate) branches: Vec<Branch>,
    /// All programs that were looked at.
    pub(crate) inlined: BTreeSet<&'a str>,
    /// The objects that other tasks use as well.
    pub(crate) tracked: Vec<Rc<Tracked<'a>>>,
    /// The task that the function belongs to, if its contract says so.
    pub(crate) by: Option<String>,
    /// What its contract claims about wake-ups, and what it was given.
    pub(crate) watched: Vec<Watch>,
    pub(crate) args: Vec<Term>,
    /// By the type of an object, where another one is in it, and a task there:
    /// whether the task could break a rule of the outer one.
    pub(crate) breaks: RefCell<HashMap<(String, u64, usize), bool>>,
    /// The functions with a contract whose code was followed all the same.
    pub(crate) followed: BTreeSet<String>,
    /// The facts that are about steps inside of a call that was summed up by its
    /// contract.
    pub(crate) inside: Vec<Range<usize>>,
    /// The paths to those calls.
    pub(crate) summed: HashSet<Vec<(String, usize)>>,
}

/// To go back to an earlier point.
pub(crate) struct Mark([usize; 7]);

#[derive(Clone)]
pub(crate) struct State<'a> {
    pub when: Bool,
    /// If nothing gets here, as a call before never returned: when it would have.
    pub gone: Option<Bool>,
    pub variables: HashMap<&'a str, Term>,
    /// Variables that have a value, but not one that is known here.
    pub lost: BTreeSet<&'a str>,
    pub raised: Vec<Raised>,
    pub memory: Memory,
}

impl<'a> State<'a> {
    /// When something would get here if every call returned.
    fn way(&self) -> &Bool {
        self.gone.as_ref().unwrap_or(&self.when)
    }

    pub fn set(&mut self, variable: &'a str, value: Term) {
        self.lost.remove(variable);
        self.variables.insert(variable, value);
    }
}

/// A program and its loops.
pub(crate) struct Shape<'a> {
    pub program: &'a Program,
    /// Each block after all that lead to it, but for jumps back.
    order: Vec<usize>,
    index: HashMap<&'a str, usize>,
    /// The blocks of each loop, by its first block.
    pub bodies: HashMap<usize, BTreeSet<usize>>,
}

impl<'a> Shape<'a> {
    fn new(program: &'a Program) -> Shape<'a> {
        let next = graph::successors(program);
        let order = graph::in_order(&next);
        let heads = (0..program.blocks.len()).filter(|b| program.blocks[*b].loop_id.is_some());
        let bodies = heads.map(|head| (head, graph::loop_body(&next, &order, head))).collect();
        let index = program.blocks.iter().enumerate().map(|(i, b)| (b.name.as_str(), i)).collect();
        Shape { program, order, index, bodies }
    }
}

/// The ways out of a part of a program.
#[derive(Default)]
pub(crate) struct Leaving<'a> {
    /// To the start of the loop that it is the body of.
    pub back: Vec<State<'a>>,
    /// To blocks that are not part of it.
    pub left: Vec<(usize, State<'a>)>,
    returned: Vec<(Bool, Term, Memory)>,
    raised: Vec<Raised>,
}

impl Leaving<'_> {
    /// Adds the ends of the whole program.
    pub fn ends(&mut self, other: &mut Self) {
        self.returned.append(&mut other.returned);
        self.raised.append(&mut other.raised);
    }
}

pub fn programs_by_view(package: &Package) -> HashMap<(&str, bool), &Program> {
    let mut programs = HashMap::new();
    for p in &package.programs {
        let views: &[bool] = match p.view {
            View::Safety => &[true],
            View::Contract => &[false],
            View::Both => &[true, false],
        };
        views.iter().for_each(|safety| {
            programs.insert((p.instance.as_str(), *safety), p);
        });
    }
    programs
}

impl<'a> Execution<'a> {
    pub fn new(
        symbols: &'a Symbols<'a>,
        contracts: &'a Contracts<'a>,
        options: &'a Options,
        loops: Loops,
    ) -> Self {
        Execution {
            symbols,
            options,
            programs: programs_by_view(symbols.package),
            loops,
            facts: vec![],
            obligations: vec![],
            choices: vec![],
            contracts,
            relies_on: BTreeSet::new(),
            assumptions: vec![],
            loose: vec![],
            around: 0,
            given: 0,
            learned: HashMap::new(),
            path: vec![],
            active: vec![],
            entered: vec![],
            statements: 0,
            made: 0,
            wary: false,
            branches: vec![],
            inlined: BTreeSet::new(),
            tracked: vec![],
            by: None,
            watched: vec![],
            args: vec![],
            breaks: RefCell::default(),
            followed: BTreeSet::new(),
            inside: vec![],
            summed: HashSet::new(),
        }
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark([
            self.facts.len(),
            self.obligations.len(),
            self.choices.len(),
            self.assumptions.len(),
            self.loose.len(),
            self.made,
            self.branches.len(),
        ])
    }

    /// Forgets what was found out since then. What the unknowns are is no
    /// matter of paths and stays.
    pub(crate) fn go_back(&mut self, mark: &Mark) {
        let Mark([facts, obligations, choices, assumptions, loose, made, branches]) = *mark;
        self.facts.truncate(facts);
        self.obligations.truncate(obligations);
        self.choices.truncate(choices);
        self.assumptions.truncate(assumptions);
        self.loose.truncate(loose);
        self.made = made;
        self.branches.truncate(branches);
    }

    pub fn run(
        &mut self,
        program: &'a Program,
        args: Vec<Term>,
        when: Bool,
        memory: Memory,
    ) -> Run<Exits> {
        if self.active.is_empty() {
            self.given = self.facts.len();
        }
        self.active.push(&program.instance);
        self.entered.push(memory.clone());
        self.inlined.insert(&program.instance);
        let names = program.params.iter().map(|p| p.name.as_str());
        let variables = names.zip(args).collect();
        let lost = BTreeSet::new();
        let start = State { when, gone: None, variables, lost, raised: vec![], memory };
        let ways = self.follow(&Shape::new(program), None, start)?;
        self.symbols.follow(None);
        self.active.pop();
        self.entered.pop();

        let returned = meet(
            ways.returned,
            |(when, ..)| when,
            |(_, x, m), (_, y, n), first, both| (both, x.choose(first, &y), m.choose(first, n)),
        );
        Ok(Exits { returned, raised: ways.raised })
    }

    /// Runs a whole program, or only the body of a loop, given its first block.
    pub(crate) fn follow(
        &mut self,
        shape: &Shape<'a>,
        only: Option<usize>,
        start: State<'a>,
    ) -> Run<Leaving<'a>> {
        let body = only.map(|head| &shape.bodies[&head]);
        let mut waiting: HashMap<usize, Vec<State>> = HashMap::new();
        waiting.insert(only.unwrap_or(0), vec![start]);
        let mut leaving = Leaving::default();
        for &b in shape.order.iter().filter(|b| body.is_none_or(|body| body.contains(b))) {
            // Nothing leads to the handler of a call that never raises, and
            // inner loops are done all at once.
            let Some(states) = waiting.remove(&b) else { continue };
            self.symbols.follow(None);
            let state = merge(states);
            let mut ways = match shape.bodies.contains_key(&b) && only != Some(b) {
                true => self.go_around(shape, b, state)?,
                false => self.block(shape, b, state)?,
            };
            leaving.ends(&mut ways);
            // A loop that is followed one by one ends where it cannot go on. The
            // iteration after its last one would be followed for nothing.
            let stays = |to: &usize| body.is_none_or(|body| body.contains(to));
            if self.around > 0 && ways.left.iter().any(|(to, _)| !stays(to)) {
                ways.left.retain(|(to, state)| !stays(to) || !self.cannot_be(state));
            }
            for (to, state) in ways.left {
                if only == Some(to) {
                    leaving.back.push(state);
                } else if body.is_none_or(|body| body.contains(&to)) {
                    waiting.entry(to).or_default().push(state);
                } else {
                    leaving.left.push((to, state));
                }
            }
        }
        Ok(leaving)
    }

    fn block(
        &mut self,
        shape: &Shape<'a>,
        number: usize,
        mut state: State<'a>,
    ) -> Run<Leaving<'a>> {
        let (program, block) = (shape.program, &shape.program.blocks[number]);
        let mut ways = Leaving::default();
        for (i, statement) in block.statements.iter().enumerate() {
            self.statements += 1;
            let source = statement.source;
            let at = |reason: String| Unsupported {
                reason,
                instance: program.instance.clone(),
                source: Some(source),
            };
            if self.statements > self.options.statements {
                return Err(at("it is too large after inlining".into()));
            }
            if self.options.limits.left().is_none() {
                return Err(at("it takes too long to follow in the time that there is".into()));
            }
            let symbols = self.symbols;
            symbols.follow(Some(&state.when));
            let eval = |s: &State<'a>, e| self::eval(s, e, symbols).map_err(at);
            match &statement.kind {
                StatementKind::Assign { target, value } => {
                    let value = eval(&state, value)?;
                    state.set(target, value);
                }
                StatementKind::Havoc { target } => {
                    let local = program.locals.iter().find(|l| l.name == *target);
                    let ty = &local.expect("validated").ty;
                    if crate::contract::has_pointer(symbols.package, ty) {
                        return Err(at("an arbitrary pointer".into()));
                    }
                    let value = Term::fresh(target, ty, symbols).map_err(at)?;
                    self.choices.push(Choice {
                        site: (self.path.clone(), block.name.clone(), i),
                        free: Free::Havoc,
                        value: value.clone(),
                        when: state.when.clone(),
                    });
                    state.set(target, value);
                }
                StatementKind::Assert { .. } if self.wary => {}
                StatementKind::Assume { .. } if self.wary => {
                    return Err(at("an assumption".into()));
                }
                StatementKind::Assert { condition, check } => {
                    let condition = eval(&state, condition)?.bool();
                    self.obligations.push(Obligation {
                        fails: Bool::and(&[&state.when, &condition.not()]),
                        facts: self.facts.len(),
                        learned: self.symbols.learned(),
                        what: What::Check(check.clone()),
                        instance: program.instance.clone(),
                        source,
                    });
                    self.facts.push(state.when.implies(&condition));
                }
                StatementKind::Assume { condition, reason } => {
                    let condition = eval(&state, condition)?.bool();
                    self.assumptions.push((*reason, program.instance.clone(), source));
                    self.facts.push(state.when.implies(&condition));
                }
                StatementKind::Load { target, ty, pointer } => {
                    let pointer = eval(&state, pointer)?;
                    if !self.tracked.is_empty() {
                        let size = crate::memory::size_of(ty, symbols).map_err(at)?;
                        let these = (pointer.pointer(), &Int::from_u64(size));
                        let here = (program.instance.as_str(), source);
                        self.no_race(these, Use::Read, &state.when, &state.memory, here, &[])
                            .map_err(at)?;
                    }
                    let value = match self.wary && pointer.pointer().is_given() {
                        true => Term::fresh("shared", ty, symbols).map_err(at)?,
                        false => self.load(&state, pointer.pointer(), ty).map_err(at)?,
                    };
                    state.set(target, value);
                }
                StatementKind::Store { ty, pointer, value } => {
                    let (pointer, value) = (eval(&state, pointer)?, eval(&state, value)?);
                    let pointer = pointer.pointer();
                    if !self.tracked.is_empty() {
                        let size = crate::memory::size_of(ty, symbols).map_err(at)?;
                        let these = (pointer, &Int::from_u64(size));
                        let here = (program.instance.as_str(), source);
                        self.no_race(these, Use::Write, &state.when, &state.memory, here, &[])
                            .map_err(at)?;
                    }
                    let when = state.when.clone();
                    let surely = |b: &Bool| self.knows(&when, b);
                    let stored = state.memory.store(pointer, ty, &value, symbols, &surely);
                    stored.map_err(at)?;
                    self.keeps_to_itself(&state.memory).map_err(at)?;
                }
                StatementKind::Atomic(_) if self.wary => {
                    return Err(at("an atomic operation".into()));
                }
                StatementKind::Atomic(a) => {
                    let strongest = Order::SequentiallyConsistent;
                    if a.order != strongest || a.failure.is_some_and(|o| o != strongest) {
                        if self.never_here(&state) {
                            return Ok(ways);
                        }
                        let reason = "an atomic operation that is not sequentially consistent";
                        return Err(at(reason.into()));
                    }
                    let pointer = eval(&state, &a.pointer)?;
                    let pointer = pointer.pointer();
                    let args = a.args.iter().map(|e| eval(&state, e)).collect::<Run<Vec<_>>>()?;
                    // Whatever others did in the meantime is seen from here on.
                    let size = crate::memory::size_of(&a.ty, symbols).map_err(at)?;
                    let object = self.about_shared(pointer, size, &state.when, &mut state.memory);
                    let object = object.map_err(at)?;
                    if object.is_none() && pointer.is_given() {
                        state.memory.others_run(symbols);
                    }
                    let old = match a.action {
                        Action::Store => None,
                        _ => Some(self.load(&state, pointer, &a.ty).map_err(at)?),
                    };
                    let calculated = |op, old: &Option<Term>| {
                        let old = old.clone().expect("it was read");
                        let new = encode::apply(op, &[], &[old, args[0].clone()], symbols);
                        new.ok_or_else(|| at(format!("operation {}", op.text())))
                    };
                    let new = match a.action {
                        Action::Load => None,
                        Action::Store | Action::Exchange => Some(args[0].clone()),
                        Action::Add => Some(calculated(Op::Bvadd, &old)?),
                        Action::Or => Some(calculated(Op::Bvor, &old)?),
                        // Otherwise it writes what is there already.
                        Action::CompareExchange => {
                            let there = calculated(Op::Eq, &old)?.bool();
                            let old = old.as_ref().expect("it was read");
                            Some(args[1].choose(&there, old))
                        }
                    };
                    if let Some(new) = new {
                        let when = state.when.clone();
                        let before = object.is_some().then(|| state.memory.clone());
                        let surely = |b: &Bool| object.is_some() || self.knows(&when, b);
                        let stored = state.memory.store(pointer, &a.ty, &new, symbols, &surely);
                        stored.map_err(at)?;
                        if let (Some((t, place)), Some(before)) = (&object, before) {
                            let there = before.load(pointer, &a.ty, symbols).map_err(at)?.value;
                            let here = (program.instance.as_str(), source);
                            let of = (&**t, *place, size);
                            let memory = &mut state.memory;
                            self.has_changed(of, (&there, &new), &before, &when, memory, here)
                                .map_err(at)?;
                        }
                        self.keeps_to_itself(&state.memory).map_err(at)?;
                    }
                    if let (Some(target), Some(old)) = (&a.target, old) {
                        state.set(target, old);
                    }
                }
                StatementKind::Alloc { target, size, align, .. } => {
                    let size = eval(&state, size)?;
                    let known = match &size {
                        Term::Nat(Nat { known: Some(n), .. }) => u64::try_from(n).ok(),
                        _ => None,
                    };
                    let Some(size) = known else {
                        return Err(at("memory of a size that is not constant".into()));
                    };
                    state.memory.own.insert(self.made, Own::new(size, *align));
                    let pointer = Pointer::to(Base::Own(self.made));
                    state.set(target, Term::Ptr(pointer));
                    self.made += 1;
                }
                StatementKind::Copy { destination, source, count } => {
                    let to = eval(&state, destination)?;
                    let from = eval(&state, source)?;
                    let Term::Nat(count) = eval(&state, count)? else {
                        return Err(at("byte memory".into()));
                    };
                    let when = state.when.clone();
                    if !self.tracked.is_empty() {
                        let here = (program.instance.as_str(), statement.source);
                        for (pointer, how) in [(&from, Use::Read), (&to, Use::Write)] {
                            let these = (pointer.pointer(), &count.value);
                            self.no_race(these, how, &when, &state.memory, here, &[])
                                .map_err(at)?;
                        }
                    }
                    let surely = |b: &Bool| self.knows(&when, b);
                    // Each copy may find something else there.
                    let there = match self.wary && from.pointer().is_given() {
                        true => symbols.anything(&count).map_err(at)?,
                        false => from.pointer().clone(),
                    };
                    let to = to.pointer();
                    if count.known.is_none() && !self.wary {
                        let count = &count.value;
                        let (from, into) =
                            (self.ranges(&there, count, &when), self.ranges(to, count, &when));
                        let from = (&there, &from[..]);
                        let copied = state.memory.copy_some(to, from, count, symbols, &surely);
                        copied.map_err(at)?;
                        if let [(region, (start, size))] = &into[..] {
                            state.memory.all_among(region, start, size);
                        }
                    } else {
                        let copied = state.memory.copy(to, &there, &count, symbols, &surely);
                        copied.map_err(at)?;
                    }
                    self.keeps_to_itself(&state.memory).map_err(at)?;
                }
                StatementKind::Fill { destination, byte, count } => {
                    let to = eval(&state, destination)?;
                    let (byte, count) = (eval(&state, byte)?, eval(&state, count)?);
                    let (Term::Nat(byte), Term::Nat(count)) = (byte, count) else {
                        return Err(at("byte memory".into()));
                    };
                    let when = state.when.clone();
                    if !self.tracked.is_empty() {
                        let these = (to.pointer(), &count.value);
                        let here = (program.instance.as_str(), source);
                        self.no_race(these, Use::Write, &when, &state.memory, here, &[])
                            .map_err(at)?;
                    }
                    let surely = |b: &Bool| self.knows(&when, b);
                    let filled = state.memory.fill(to.pointer(), &byte, &count, symbols, &surely);
                    filled.map_err(at)?;
                }
                StatementKind::Free { pointer } => {
                    let pointer = eval(&state, pointer)?;
                    state.memory.free(pointer.pointer()).map_err(at)?;
                }
                StatementKind::Call { target, callee, args, raises_to } => {
                    let Callee::Direct(name) = callee else {
                        return Err(at("an indirect call".into()));
                    };
                    let args = args.iter().map(|a| eval(&state, a)).collect::<Run<Vec<_>>>()?;
                    let safety = program.view != View::Contract;
                    self.path.push((block.name.clone(), i));
                    let memory = state.memory.clone();
                    let (exits, returns) = if let Some(&promised) =
                        self.contracts.get(name.as_str())
                        && !self.goes_into(promised, &args).map_err(at)?
                    {
                        let here = (program.instance.as_str(), source);
                        let exits = self.promised(promised, args, &state.when, memory, here);
                        (exits.map_err(at)?, &promised.returns)
                    } else {
                        let callee = self.programs.get(&(name.as_str(), safety)).copied();
                        let whole = |p: &&Program| {
                            let gaps = &symbols.package.gaps;
                            !gaps.iter().any(|g| g.instance.as_ref() == Some(&p.instance))
                        };
                        let Some(callee) = callee.filter(whole) else {
                            if self.never_here(&state) {
                                self.path.pop();
                                return Ok(ways);
                            }
                            return Err(at(self.no_program(name)));
                        };
                        if self.active.contains(&name.as_str()) {
                            return Err(at(format!("a recursive call of {name}")));
                        }
                        if self.active.len() > self.options.depth {
                            return Err(at("calls nested too deeply".into()));
                        }
                        let promised = self.contracts.get(name.as_str()).copied();
                        let summed = match promised {
                            Some(c) if self.sums_up(c, &args).map_err(at)? => {
                                let here = (program.instance.as_str(), source);
                                let (args, memory) = (args.clone(), memory.clone());
                                let exits = self.promised(c, args, &state.when, memory, here);
                                Some(exits.map_err(at)?)
                            }
                            _ => None,
                        };
                        let from = self.facts.len();
                        let mut exits = self.run(callee, args, state.when.clone(), memory)?;
                        if let Some(summed) = summed {
                            exits = summed;
                            self.inside.push(from..self.facts.len());
                            self.summed.insert(self.path.clone());
                        }
                        (exits, &callee.returns)
                    };
                    self.path.pop();

                    let raises = !exits.raised.is_empty();
                    if raises {
                        let here = exits.raised.into_iter().map(|r| Raised { source, ..r });
                        let here: Vec<Raised> = here.collect();
                        match raises_to {
                            Some(handler) => {
                                let any: Vec<_> = here.iter().map(|r| r.when.clone()).collect();
                                let memory =
                                    here.iter().map(|r| (r.when.clone(), r.memory.clone()));
                                let memory = memory.reduce(|(a, m), (b, n)| {
                                    (Bool::or(&[&a, &b]), m.choose(&a, n))
                                });
                                let caught = State {
                                    when: Bool::or(&any),
                                    gone: None,
                                    raised: here,
                                    memory: memory.expect("at least one").1,
                                    variables: state.variables.clone(),
                                    lost: state.lost.clone(),
                                };
                                ways.left.push((shape.index[handler.as_str()], caught));
                            }
                            None => ways.raised.extend(here),
                        }
                    }
                    match exits.returned {
                        Some((when, value, memory)) => {
                            state.when = when;
                            state.memory = memory;
                            if let Some(target) = target {
                                state.set(target, value);
                            }
                        }
                        // Nothing after this call ever runs.
                        None if crate::contract::has_pointer(symbols.package, returns) => {
                            return Ok(ways);
                        }
                        None => {
                            // The block is still read to its end, with the
                            // memory from before the call.
                            let when = std::mem::replace(&mut state.when, Bool::from_bool(false));
                            if !raises && !never(&when) {
                                self.facts.push(when.not());
                                state.gone = Some(when);
                            }
                            if let Some(target) = target {
                                let term = Term::fresh(target, returns, symbols).map_err(at)?;
                                state.set(target, term);
                            }
                        }
                    }
                }
                StatementKind::Gap { gap } => {
                    if self.never_here(&state) {
                        return Ok(ways);
                    }
                    let gap = &symbols.package.gaps[*gap as usize - 1];
                    return Err(at(format!("{}: {}", gap.reason, gap.explanation)));
                }
                other => return Err(at(statement_name(other).into())),
            }
        }

        let source = block.ending.source;
        let symbols = self.symbols;
        let eval = |s: &State<'a>, e| {
            self::eval(s, e, symbols).map_err(|reason| Unsupported {
                reason,
                instance: program.instance.clone(),
                source: Some(source),
            })
        };
        let mut go = |to: &str, condition: &Bool| {
            if never(condition) {
                return;
            }
            let mut next = state.clone();
            // Not simplified by Z3: it would use operations of its own, which
            // other solvers do not know.
            if condition.as_bool() != Some(true) {
                next.when = Bool::and(&[&state.when, condition]);
                next.gone = state.gone.as_ref().map(|gone| Bool::and(&[gone, condition]));
            }
            ways.left.push((shape.index[to], next));
        };
        match &block.ending.kind {
            EndingKind::Goto(next) => go(next, &Bool::from_bool(true)),
            EndingKind::If { condition, then, otherwise } => {
                let condition = eval(&state, condition)?.bool();
                if self.wary {
                    self.branches.push(Branch {
                        path: self.path.clone(),
                        instance: program.instance.clone(),
                        block: block.name.clone(),
                        source,
                        ways: [
                            Bool::and(&[&state.when, &condition.not()]),
                            Bool::and(&[&state.when, &condition]),
                        ],
                        facts: self.facts.len(),
                    });
                }
                go(then, &condition);
                go(otherwise, &opposite(&condition));
            }
            EndingKind::Switch { value, cases, otherwise } => {
                let value = eval(&state, value)?;
                let width = match &value {
                    Term::Bv(b) => b.get_size(),
                    Term::Nat(n) => n.width,
                    _ => unreachable!("validated"),
                };
                let mut none = vec![];
                for (case, block) in cases {
                    let hit = value.equals(&symbols.bits(width, case));
                    go(block, &hit);
                    none.push(hit.not());
                }
                go(otherwise, &encode::all(&none));
            }
            EndingKind::Return(e) => {
                let value = eval(&state, e)?;
                ways.returned.push((state.when, value, state.memory));
            }
            EndingKind::Raise { kind, payload } => {
                let payload = eval(&state, payload)?;
                ways.raised.push(Raised {
                    when: state.when,
                    kind: kind.clone(),
                    payload,
                    memory: state.memory,
                    source,
                });
            }
            EndingKind::Unreachable { check } => {
                self.obligations.push(Obligation {
                    fails: state.when.clone(),
                    facts: self.facts.len(),
                    learned: self.symbols.learned(),
                    what: What::Check(check.clone()),
                    instance: program.instance.clone(),
                    source,
                });
                self.facts.push(state.when.not());
            }
        }
        Ok(ways)
    }

    /// Local variables that others can get to could change at any time too.
    fn keeps_to_itself(&self, memory: &Memory) -> encode::Encoded<()> {
        match self.wary && !memory.reached(vec![]).is_empty() {
            true => Err("a pointer to a local variable that is stored elsewhere".into()),
            false => Ok(()),
        }
    }

    /// Whether an assertion that was passed on the way here says so.
    fn knows(&self, when: &Bool, condition: &Bool) -> bool {
        let known = when.implies(condition);
        certain(condition) || self.facts.iter().rev().any(|f| *f == known)
    }

    fn load(&self, state: &State, pointer: &Pointer, ty: &Type) -> encode::Encoded<Term> {
        let symbols = self.symbols;
        let found = state.memory.load(pointer, ty, symbols)?;
        let as_else = "bytes of a value that was stored as something else";
        if certain(&found.strange) {
            return Err(as_else.into());
        }
        // An arbitrary pointer could lead anywhere, even into this memory.
        let is_pointer = *ty == Type::Ptr;
        if is_pointer && !never(&found.strange) && !self.impossible(state, &found.strange) {
            return Err(as_else.into());
        }
        if certain(&found.written) || (found.open && !is_pointer) {
            return Ok(found.value);
        }
        let size = Int::from_u64(crate::memory::size_of(ty, symbols)?);
        let written = state.memory.initialized(pointer, &size, symbols);
        let live = state.memory.live(pointer);
        if self.knows(&state.when, &written) && self.knows(&state.when, &live) {
            return Ok(found.value);
        }
        if is_pointer {
            return match self.impossible(state, &found.written.not()) {
                true => Ok(found.value),
                false => Err("a pointer that may not have a value".into()),
            };
        }
        Ok(found.value.choose(&found.written, &Term::fresh("anything", ty, symbols)?))
    }

    /// Whether the solver can tell that this does not happen here.
    fn impossible(&self, state: &State, condition: &Bool) -> bool {
        let general = self.symbols.facts();
        let all = general.iter().chain(&self.facts).chain([&state.when, condition]);
        matches!(Query::new(all).ask(self.options.limits), Answer::Unsatisfiable)
    }

    /// What is known to be around so many bytes at a place, by region: one of
    /// the ranges that something is claimed about.
    fn ranges(&self, pointer: &Pointer, count: &Int, when: &Bool) -> Vec<Within> {
        let mut found = vec![];
        for way in &pointer.ways {
            let Base::Given(region) = &way.base else { continue };
            let from = &way.offset.value;
            let around = |(start, size): &(Int, Int)| {
                let inside = [from.ge(start), (from + count).le(start + size)];
                let inside = Bool::or(&[&count.le(0), &Bool::and(&inside)]);
                self.is_sure(&Bool::and(&[when, &way.when]), &inside)
            };
            if let Some(range) = region.ranges().into_iter().find(around) {
                found.push((region.clone(), range));
            }
        }
        found
    }

    /// The same for the bytes of streams that a call needs. A function that gets
    /// some bytes often passes on a part of them.
    fn around_parts(
        &self,
        contract: &'a Contract,
        args: &[Term],
        memory: &Memory,
        when: &Bool,
    ) -> Vec<(Int, Int, Within)> {
        let mut parts: Vec<&Bytes> = vec![];
        for (_, t) in &contract.requires {
            visit(Part::Truth(t), &mut |part| match part {
                Part::Truth(Truth::Holds(h)) if !h.ring => parts.push(&h.bytes),
                _ => {}
            });
        }
        let mut found = vec![];
        for bytes in parts {
            let scope = Scope::new(self.symbols, args).in_memory(memory, memory);
            let there = (scope.value(&bytes.pointer), scope.integer(&bytes.size));
            let (Ok(pointer), Ok(count)) = there else { continue };
            let pointer = pointer.pointer();
            for (region, range) in self.ranges(pointer, &count, when) {
                let ways = pointer.ways.iter();
                let mut here =
                    ways.filter(|w| matches!(&w.base, Base::Given(r) if Rc::ptr_eq(r, &region)));
                if let (Some(way), None) = (here.next(), here.next()) {
                    found.push((way.offset.value.clone(), count.clone(), (region, range)));
                }
            }
        }
        found
    }

    /// Whether the solver can soon tell that this always holds here.
    pub(crate) fn is_sure(&self, when: &Bool, condition: &Bool) -> bool {
        let wrong = condition.not();
        let general = self.symbols.facts();
        let all = general.iter().chain(&self.facts).chain([when, &wrong]);
        self.knows(when, condition) || self.refuted(all, 1000)
    }

    pub(crate) fn oblige(
        &mut self,
        when: &Bool,
        holds: &Bool,
        what: What,
        (instance, source): (&str, u32),
    ) {
        if certain(holds) {
            return;
        }
        self.obligations.push(Obligation {
            fails: Bool::and(&[when, &holds.not()]),
            facts: self.facts.len(),
            learned: self.symbols.learned(),
            what,
            instance: instance.into(),
            source,
        });
        self.facts.push(when.implies(holds));
    }

    /// A call of a function with a contract. The code is not looked at, so a
    /// function may also call itself: if every call it makes keeps the contract,
    /// then so does it, whenever it returns.
    fn promised(
        &mut self,
        contract: &'a Contract,
        args: Vec<Term>,
        when: &Bool,
        memory: Memory,
        here: (&str, u32),
    ) -> encode::Encoded<Exits> {
        self.symbols.calling.set(true);
        let exits = self.promise(contract, args, when, memory, here);
        self.symbols.calling.set(false);
        exits
    }

    /// Notes whether a call is followed into the code though there is a contract.
    fn goes_into(&mut self, contract: &'a Contract, args: &[Term]) -> encode::Encoded<bool> {
        let follows = self.follows(contract, args)?;
        if follows {
            self.followed.insert(contract.instance.clone());
        }
        Ok(follows)
    }

    /// Whether a call that is followed into the code is summed up by its contract
    /// all the same. Each step in it is checked, but what comes after the call
    /// need not look at them again. Only wake-ups that this function promises
    /// something about can depend on moments in there.
    fn sums_up(&self, contract: &'a Contract, args: &[Term]) -> encode::Encoded<bool> {
        Ok(!self.wary
            && self.watched.is_empty()
            && contract.assumed.is_none()
            && claims(contract).is_empty()
            && self.may_act(contract, args)?)
    }

    fn promise(
        &mut self,
        contract: &'a Contract,
        args: Vec<Term>,
        when: &Bool,
        mut before: Memory,
        here: (&str, u32),
    ) -> encode::Encoded<Exits> {
        let symbols = self.symbols;
        let callee = &contract.instance;
        self.relies_on.insert(callee.clone());
        let (common, by) = self.given_to(contract, &args)?;
        self.before_call(&common, when, &mut before)?;
        for (param, (p, arg)) in contract.params.iter().zip(&args).enumerate() {
            let Some(refers) = &p.refers else { continue };
            let pointer = arg.pointer();
            let mut there = valid_place(symbols, &before, pointer, &refers.ty)?;
            if refers.what == Referred::Object {
                let contents = valid_contents(symbols, &before, pointer, &refers.ty)?;
                there = encode::all(&[there, contents]);
            } else {
                // The callee relies on being the only one who knows this place.
                let [Way { base: Base::Own(n), .. }] = &pointer.ways[..] else {
                    return Err(format!(
                        "an object that {} makes elsewhere than in a local variable",
                        contract.function
                    ));
                };
                let others = args.iter().enumerate().filter(|(i, _)| *i != param);
                let others = others.flat_map(|(_, a)| pointers(a)).collect();
                if before.reached(others).contains(n) {
                    return Err(format!(
                        "a place for a new object that {} can also get to in another way",
                        contract.function
                    ));
                }
            }
            self.oblige(when, &there, What::Object { callee: callee.clone(), param }, here);
        }
        let scope = Scope::new(symbols, &args).in_memory(&before, &before);
        for (rule, r) in contract.given.iter().enumerate() {
            if !counts(symbols.package, self.contracts, contract, r, by) {
                continue;
            }
            let what = What::Rule { callee: callee.clone(), rule };
            self.oblige(when, &scope.truth(&r.truth)?, what, here);
        }
        let around = self.around_parts(contract, &args, &before, when);
        let mut scope = scope;
        scope.around = around;
        for (condition, (_, t)) in contract.requires.iter().enumerate() {
            let what = What::Requires { callee: callee.clone(), condition };
            let met = scope.truth(t)?;
            self.obligations.push(Obligation {
                fails: Bool::and(&[when, &met.not()]),
                facts: self.facts.len(),
                learned: self.symbols.learned(),
                what,
                instance: here.0.into(),
                source: here.1,
            });
            self.facts.push(when.implies(&met));
        }

        if !self.tracked.is_empty() {
            // What the callee does to the objects that it is given is proved
            // there, and nobody there knows of the others.
            for (p, arg) in contract.params.iter().zip(&args) {
                if let Some(Refers { ty, what: Referred::Object }) = &p.refers {
                    let size = Int::from_u64(ty.size(symbols.package).ok_or("no size")?);
                    let these = (arg.pointer(), &size);
                    self.no_race(these, Use::Read, when, &before, here, &common)?;
                }
            }
            for bytes in crate::contract::reads(contract) {
                let (pointer, count) = (scope.value(&bytes.pointer)?, scope.integer(&bytes.size)?);
                let these = (pointer.pointer(), &count);
                self.no_race(these, Use::Read, when, &before, here, &common)?;
            }
            for (place, ty) in changed(contract) {
                let size = Int::from_u64(ty.size(symbols.package).ok_or("no size")?);
                let place = scope.value(&place)?;
                let these = (place.pointer(), &size);
                self.no_race(these, Use::Write, when, &before, here, &common)?;
            }
        }

        // Whatever the callee can change is now unknown.
        let owns = before.reached(args.iter().flat_map(pointers).collect());
        let mut after = before.clone();
        // An assumed contract also says that nobody else changes the rest.
        if contract.assumed.is_none()
            && contract.by.is_empty()
            && may_wait(symbols.package, self.contracts, callee)
        {
            if !self.tracked.is_empty() {
                return Err(format!(
                    "a call of {}, which uses atomic operations, but no contract says `by` which                      task",
                    contract.function
                ));
            }
            after.others_run(symbols);
        }
        let mut touched = vec![];
        for (n, (place, ty)) in changed(contract).into_iter().enumerate() {
            let size = ty.size(symbols.package).ok_or("a change of something without a size")?;
            let contents = symbols.contents("changed", size, owns.clone());
            let start = contents.start.clone();
            let mut pointer = Pointer::to(Base::Given(contents.clone()));
            pointer.ways[0].offset = start.clone();
            self.choices.push(Choice {
                site: promise(&self.path, 1 + contract.cases.len() + n),
                free: Free::Changed(callee.clone()),
                value: Term::Ptr(pointer),
                when: when.clone(),
            });
            let place = scope.value(&place)?;
            // Objects that others use too only change as their types say.
            let found = self.within(place.pointer(), size)?;
            let cells: Vec<(u64, Cell)> = self
                .ordinary(&found, size)
                .into_iter()
                .map(|(at, size)| {
                    (at, Cell::kept(size, contents.clone(), start.plus(&at.into()), None))
                })
                .collect();
            for (t, at) in found {
                let fields = self.steps_in(&t, at, size);
                let whole = at >= 0 && at as u64 + t.size <= size;
                if whole && t.own.is_empty() || !fields.is_empty() {
                    touched.push((t, (at, size), contents.clone(), whole, fields));
                }
            }
            // It is a part of a valid object.
            after.put(place.pointer(), &cells, size, symbols, &|_| true)?;
        }
        if !touched.is_empty() && contract.by.is_empty() {
            return Err(format!(
                "a call of {}, which changes an object that several tasks use, but no contract \
                 says `by` which task",
                contract.function
            ));
        }
        if !contract.by.is_empty() {
            for t in self.tracked.clone().iter().filter(|t| common.contains(&t.common.id)) {
                let own = touched.iter().find(|(o, ..)| Rc::ptr_eq(o, t));
                let who = match own {
                    Some((.., true, _)) => Who::Anyone,
                    Some((.., false, fields)) => Who::Around(fields),
                    None => Who::Others,
                };
                self.others(t, who, when, &mut after)?;
                if let Some((_, at, contents, ..)) = own {
                    self.same_fields(t, *at, contents, &after)?;
                }
                self.after_call(t, own.is_some(), &mut after)?;
            }
        }
        let result = Term::fresh_or_own("result", &contract.returns, &owns, symbols)?;
        let mut scope = Scope::new(symbols, &args).in_memory(&before, &after);
        scope.result = Some(&result);

        let mut raised = vec![];
        // When the contract leaves nothing open.
        let mut settled = vec![];
        for (i, case) in contract.cases.iter().enumerate() {
            let applies = Bool::and(&[when, &scope.truth(&case.when)?]);
            match &case.outcome {
                Outcome::Unspecified => {}
                Outcome::Such(t) => self.facts.push(applies.implies(&scope.truth(t)?)),
                Outcome::Returns(v) => {
                    self.facts.push(applies.implies(&scope.is(v, &result)?));
                    settled.push(applies);
                }
                Outcome::Raises(kind) => {
                    let ty = payload(symbols.package, callee, kind);
                    let payload = Term::fresh("raised", ty, symbols)?;
                    self.choices.push(Choice {
                        site: promise(&self.path, i + 1),
                        free: Free::Raised(callee.clone()),
                        value: payload.clone(),
                        when: applies.clone(),
                    });
                    settled.push(applies.clone());
                    raised.push(Raised {
                        when: applies,
                        kind: kind.clone(),
                        payload,
                        memory: after.clone(),
                        source: here.1,
                    });
                }
            }
        }
        self.choices.push(Choice {
            site: promise(&self.path, 0),
            free: Free::Result(callee.clone()),
            value: result.clone(),
            when: Bool::and(&[when, &encode::any(&settled).not()]),
        });
        let mut returns = when.clone();
        if !raised.is_empty() {
            let any: Vec<Bool> = raised.iter().map(|r| r.when.clone()).collect();
            returns = Bool::and(&[when, &Bool::or(&any).not()]);
        }
        for r in &contract.kept {
            if !stays(symbols.package, self.contracts, contract, r, by) {
                continue;
            }
            self.facts.push(returns.implies(&scope.truth(&r.truth)?));
        }
        for (p, arg) in contract.params.iter().zip(&args) {
            if let Some(Refers { ty, what: Referred::Object }) = &p.refers {
                let valid = valid_contents(symbols, &after, arg.pointer(), ty)?;
                if !certain(&valid) {
                    self.facts.push(when.implies(&valid));
                }
            }
        }
        Ok(Exits { returned: Some((returns, result, after)), raised })
    }

    /// Whether no run gets here, so that it does not matter what comes next.
    fn never_here(&self, state: &State<'a>) -> bool {
        !self.wary && (self.cannot_be(state) || self.shown(&Bool::from_bool(false), state))
    }

    /// Why a function has no program: the gap says it better than "missing".
    fn no_program(&self, instance: &str) -> String {
        let declared = self.symbols.package.declarations.iter().find(|d| d.instance == instance);
        let symbol = declared.map(|d| &d.symbol);
        let gap = self.symbols.package.gaps.iter().find(|g| match &g.instance {
            Some(of) => of == instance,
            None => Some(&g.symbol) == symbol,
        });
        match gap {
            Some(gap) => {
                format!("a call of {instance}, which has {}: {}", gap.reason, gap.explanation)
            }
            None => format!("a call of {instance}, which has no program"),
        }
    }
}

/// Whether a function, or one that it calls, has an atomic operation. Then other
/// tasks may change memory while it runs. What a contract that is assumed says
/// about that is taken on trust.
pub(crate) fn may_wait(package: &Package, contracts: &Contracts, instance: &str) -> bool {
    let mut seen = HashSet::new();
    let mut waiting = vec![instance];
    while let Some(name) = waiting.pop() {
        let assumed = contracts.get(name).is_some_and(|c| c.assumed.is_some());
        if assumed || !seen.insert(name) {
            continue;
        }
        let programs = package.programs.iter().filter(|p| p.instance == name);
        for s in programs.flat_map(|p| &p.blocks).flat_map(|b| &b.statements) {
            match &s.kind {
                StatementKind::Atomic(_) => return true,
                StatementKind::Call { callee: Callee::Direct(callee), .. } => waiting.push(callee),
                _ => {}
            }
        }
    }
    false
}

/// The pointers in a value.
pub(crate) fn pointers(term: &Term) -> Vec<Pointer> {
    match term {
        Term::Ptr(p) => vec![p.clone()],
        Term::Rec(_, fields) => fields.iter().flat_map(|(_, t)| pointers(t)).collect(),
        _ => vec![],
    }
}

/// If two paths only differ in which way the last branch went: what holds on
/// both, and when it is the first one.
fn parted(a: &Bool, b: &Bool) -> Option<(Bool, Bool)> {
    let parts = |b: &Bool| match &b.children()[..] {
        [x, y] if b.decl().kind() == DeclKind::And => Some((x.as_bool()?, y.as_bool()?)),
        _ => None,
    };
    // The first branch of all has no condition before it.
    if a.not() == *b || b.not() == *a {
        return Some((Bool::from_bool(true), a.clone()));
    }
    let ((x, c), (y, d)) = (parts(a)?, parts(b)?);
    (x == y && (c.not() == d || d.not() == c)).then_some((x, c))
}

/// Not this, and a constant if this is one.
fn opposite(b: &Bool) -> Bool {
    b.as_bool().map_or_else(|| b.not(), |b| Bool::from_bool(!b))
}

/// One or the other, without the branches whose two ways are both in there.
fn either(a: &Bool, b: &Bool) -> Bool {
    let parts = |b: &Bool| match b.is_app() && b.decl().kind() == DeclKind::Or {
        true => b.children().iter().filter_map(|c| c.as_bool()).collect(),
        false => vec![b.clone()],
    };
    let mut all = [parts(a), parts(b)].concat();
    let pair = |all: &[Bool]| {
        let mut pairs = (1..all.len()).flat_map(|j| (0..j).map(move |i| (i, j)));
        pairs.find_map(|(i, j)| Some((i, j, parted(&all[i], &all[j])?.0)))
    };
    while let Some((i, j, both)) = pair(&all) {
        all.remove(j);
        all[i] = both;
    }
    match &all[..] {
        [one] => one.clone(),
        all => Bool::or(all),
    }
}

/// Several ways as one. Where those of a branch meet again, it no longer matters
/// how it went. If that were still said, each branch would make the conditions of
/// all that comes after it longer.
fn meet<T>(
    mut all: Vec<T>,
    when: impl Fn(&T) -> &Bool,
    join: impl Fn(T, T, &Bool, Bool) -> T,
) -> Option<T> {
    let pair = |all: &[T]| {
        let mut pairs = (1..all.len()).flat_map(|j| (0..j).map(move |i| (i, j)));
        pairs.find_map(|(i, j)| Some((i, j, parted(when(&all[i]), when(&all[j]))?)))
    };
    while let Some((i, j, (both, first))) = pair(&all) {
        let (b, a) = (all.remove(j), all.remove(i));
        all.insert(i, join(a, b, &first, both));
    }
    all.into_iter().reduce(|a, b| {
        let first = when(&a).clone();
        let both = either(&first, when(&b));
        join(a, b, &first, both)
    })
}

pub(crate) fn merge(states: Vec<State>) -> State {
    meet(states, State::way, joined).expect("at least one path leads here")
}

/// Two states as one, given when it is the first one, and when any of them.
fn joined<'a>(mut a: State<'a>, b: State<'a>, first: &Bool, both: Bool) -> State<'a> {
    match (&a.gone, &b.gone) {
        (None, None) => {}
        (None, Some(_)) => return State { when: both, ..a },
        (Some(_), None) => return State { when: both, ..b },
        (Some(_), Some(_)) => return State { gone: Some(both), ..a },
    }
    for (name, there) in b.variables {
        match a.variables.get_mut(name) {
            Some(here) => *here = here.choose(first, &there),
            // Not assigned on every path, so it is not read from here on.
            None => {
                a.variables.insert(name, there);
            }
        }
    }
    a.lost.extend(b.lost);
    a.raised.extend(b.raised);
    a.memory = a.memory.choose(first, b.memory);
    a.when = both;
    a
}

pub(crate) fn eval(state: &State, e: &Expr, symbols: &Symbols) -> encode::Encoded<Term> {
    Ok(match e {
        Expr::Var(name) if state.lost.contains(name.as_str()) => {
            return Err("a pointer that changes in a loop".into());
        }
        Expr::Var(name) => state.variables[name.as_str()].clone(),
        Expr::Bool(b) => Term::Bool(Bool::from_bool(*b)),
        Expr::Bv { width, value } => symbols.bits(*width, value),
        Expr::Int(i) => Term::Int(i.to_string().parse::<Int>().expect("a decimal number")),
        Expr::Unit => Term::Unit,
        Expr::Record { name, fields } => {
            let fields = fields.iter().map(|(f, e)| Ok((f.clone(), eval(state, e, symbols)?)));
            Term::Rec(name.clone(), fields.collect::<encode::Encoded<_>>()?)
        }
        Expr::Field { record, field } => match eval(state, record, symbols)? {
            Term::Rec(_, fields) => {
                fields.into_iter().find(|(f, _)| f == field).expect("validated").1
            }
            _ => unreachable!("validated"),
        },
        Expr::With { record, field, value } => {
            let value = eval(state, value, symbols)?;
            let Term::Rec(name, mut fields) = eval(state, record, symbols)? else {
                unreachable!("validated")
            };
            fields.iter_mut().find(|(f, _)| f == field).expect("validated").1 = value;
            Term::Rec(name, fields)
        }
        Expr::RaisedIs(kind) => {
            let these = state.raised.iter().filter(|r| r.kind == *kind);
            Term::Bool(encode::any(&these.map(|r| r.when.clone()).collect::<Vec<_>>()))
        }
        Expr::RaisedValue(kind) => {
            let these = state.raised.iter().filter(|r| r.kind == *kind);
            these
                .map(|r| (r.when.clone(), r.payload.clone()))
                .reduce(|(a, x), (b, y)| (Bool::or(&[&a, &b]), x.choose(&a, &y)))
                .map(|(_, payload)| payload)
                .ok_or("the payload of an exit that never happens")?
        }
        Expr::Op { op, index, args } => {
            let args = args
                .iter()
                .map(|a| eval(state, a, symbols))
                .collect::<encode::Encoded<Vec<_>>>()?;
            let memory = &state.memory;
            match (op, &args[..]) {
                (Op::Live, [Term::Ptr(p)]) => Term::Bool(memory.live(p)),
                (Op::InBounds, [Term::Ptr(p), Term::Nat(n)]) => Term::Bool(memory.in_bounds(p, n)),
                (Op::Aligned, [Term::Ptr(p), Term::Nat(n)]) => {
                    Term::Bool(memory.aligned(p, n, symbols)?)
                }
                (Op::Initialized, [Term::Ptr(p), Term::Nat(n)]) => {
                    Term::Bool(memory.initialized(p, &n.value, symbols))
                }
                _ => encode::apply(*op, index, &args, symbols)
                    .ok_or_else(|| format!("operation {}", op.text()))?,
            }
        }
        Expr::NullPtr if symbols.whole => Term::Ptr(Pointer::to(Base::Null)),
        Expr::Global(name) if symbols.whole => Term::Ptr(symbols.global(name)?),
        Expr::NullPtr | Expr::Global(_) => return Err("a pointer".into()),
        Expr::NullRef => return Err("a reference to an object".into()),
        Expr::Seq { .. } => return Err("a sequence".into()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use stemma_solver::{Answer, Limits, Query};

    /// The conditions of the ways through the code get no longer where branches
    /// meet, and say the same.
    #[test]
    fn branches_meet_again() {
        let same = |x: &Bool, y: &Bool| {
            let differ = x.iff(y).not();
            matches!(Query::new([&differ]).ask(Limits::default()), Answer::Unsatisfiable)
        };
        let [path, a, b] = ["path", "a", "b"].map(Bool::new_const);
        let on = |c: &Bool| Bool::and(&[&path, c]);
        assert_eq!(either(&on(&a), &on(&a.not())), path);
        assert_eq!(either(&on(&a.not()), &on(&a)), path);
        // The first way leaves in the middle of the other ones.
        let inner = on(&a.not());
        let (c, d) = (Bool::and(&[&inner, &b]), Bool::and(&[&inner, &b.not()]));
        assert_eq!(either(&either(&on(&a), &c), &d), path);
        // These are not the two ways of one branch.
        for (x, y) in [(on(&a), on(&b)), (on(&a), Bool::and(&[&b, &a.not()])), (a.clone(), on(&b))]
        {
            assert!(parted(&x, &y).is_none(), "{x:?} {y:?}");
            assert!(same(&either(&x, &y), &Bool::or(&[&x, &y])));
        }
        let values =
            [(on(&a), 1), (Bool::and(&[&inner, &b]), 2), (Bool::and(&[&inner, &b.not()]), 3)];
        let met = meet(
            values.to_vec(),
            |(when, _)| when,
            |(_, x), (_, y), first, both| {
                assert!(same(first, if x == 1 { &a } else { &b }), "{first:?}");
                (both, x * 10 + y)
            },
        );
        assert_eq!(met, Some((path, 33)));
    }
}
