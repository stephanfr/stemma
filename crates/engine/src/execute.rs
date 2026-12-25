//! Runs a program on unknown values, following every path at once. Where paths
//! meet, their values are merged under the conditions that lead there. Loops
//! are in `loops.rs`.

use std::collections::{BTreeSet, HashMap};

use stemma_core::Op;
use stemma_core::ast::*;
use stemma_core::graph;
use stemma_solver::z3::ast::{Bool, Int};
use stemma_spec::checked::{Contract, Outcome};

use crate::check::Options;
use crate::contract::{Contracts, Scope};
use crate::encode::{self, Term};
use crate::interpret::{Site, payload, promise, statement_name};
use crate::loops::Learned;
use crate::memory::{Memory, Own};
use crate::pointer::{Base, Pointer};
use crate::symbols::Symbols;
use crate::whole::Nat;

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
}

/// What a value is that nothing determines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Free {
    Havoc,
    /// The result of a call, as far as the callee's contract leaves it open.
    Result(String),
    /// What the call raises.
    Raised(String),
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
    active: Vec<&'a str>,
    statements: usize,
    /// How many regions the program has made.
    made: usize,
}

/// To go back to an earlier point.
pub(crate) struct Mark([usize; 6]);

#[derive(Clone)]
pub(crate) struct State<'a> {
    pub when: Bool,
    pub variables: HashMap<&'a str, Term>,
    /// Variables that have a value, but not one that is known here.
    pub lost: BTreeSet<&'a str>,
    pub raised: Vec<Raised>,
    pub memory: Memory,
}

impl<'a> State<'a> {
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
            learned: HashMap::new(),
            path: vec![],
            active: vec![],
            statements: 0,
            made: 0,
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
        ])
    }

    /// Forgets what was found out since then. What the unknowns are is no
    /// matter of paths and stays.
    pub(crate) fn go_back(&mut self, mark: &Mark) {
        let Mark([facts, obligations, choices, assumptions, loose, made]) = *mark;
        self.facts.truncate(facts);
        self.obligations.truncate(obligations);
        self.choices.truncate(choices);
        self.assumptions.truncate(assumptions);
        self.loose.truncate(loose);
        self.made = made;
    }

    pub fn run(
        &mut self,
        program: &'a Program,
        args: Vec<Term>,
        when: Bool,
        memory: Memory,
    ) -> Run<Exits> {
        self.active.push(&program.instance);
        let names = program.params.iter().map(|p| p.name.as_str());
        let variables = names.zip(args).collect();
        let start = State { when, variables, lost: BTreeSet::new(), raised: vec![], memory };
        let ways = self.follow(&Shape::new(program), None, start)?;
        self.active.pop();

        let returned = ways.returned.into_iter().reduce(|(a, x, m), (b, y, n)| {
            let (value, memory) = (x.choose(&a, &y), m.choose(&a, n));
            (Bool::or(&[a, b]), value, memory)
        });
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
            let state = merge(states);
            let mut ways = match shape.bodies.contains_key(&b) && only != Some(b) {
                true => self.go_around(shape, b, state)?,
                false => self.block(shape, b, state)?,
            };
            leaving.ends(&mut ways);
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
            let symbols = self.symbols;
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
                StatementKind::Assert { condition, check } => {
                    let condition = eval(&state, condition)?.bool();
                    self.obligations.push(Obligation {
                        fails: Bool::and(&[&state.when, &condition.not()]),
                        facts: self.facts.len(),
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
                    let value = state.memory.load(pointer.pointer(), ty, symbols).map_err(at)?;
                    state.set(target, value);
                }
                StatementKind::Store { ty, pointer, value } => {
                    let (pointer, value) = (eval(&state, pointer)?, eval(&state, value)?);
                    let pointer = pointer.pointer();
                    state.memory.store(pointer, ty, &value, symbols).map_err(at)?;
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
                    let live = Bool::from_bool(true);
                    let own = Own { size, align: *align, live, cells: Default::default() };
                    state.memory.own.insert(self.made, own);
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
                    let copied = state.memory.copy(to.pointer(), from.pointer(), &count);
                    copied.map_err(at)?;
                }
                StatementKind::Free { pointer } => {
                    let pointer = eval(&state, pointer)?;
                    state.memory.free(pointer.pointer()).map_err(at)?;
                }
                StatementKind::Call { target, callee, args, raises_to } => {
                    let Callee::Direct(name) = callee else {
                        return Err(at("an indirect call".into()));
                    };
                    let args = args.iter().map(|a| eval(&state, a)).collect::<Run<_>>()?;
                    let safety = program.view != View::Contract;
                    self.path.push((block.name.clone(), i));
                    let memory = std::mem::take(&mut state.memory);
                    let (exits, returns) =
                        if let Some(&promised) = self.contracts.get(name.as_str()) {
                            let here = (program.instance.as_str(), source);
                            let exits = self.promised(promised, args, &state.when, memory, here);
                            (exits.map_err(at)?, &promised.returns)
                        } else {
                            let callee = self.programs.get(&(name.as_str(), safety)).copied();
                            let Some(callee) = callee else {
                                return Err(at(self.no_program(name)));
                            };
                            if self.active.contains(&name.as_str()) {
                                return Err(at(format!("a recursive call of {name}")));
                            }
                            if self.active.len() > self.options.depth {
                                return Err(at("calls nested too deeply".into()));
                            }
                            (self.run(callee, args, state.when.clone(), memory)?, &callee.returns)
                        };
                    self.path.pop();

                    if !exits.raised.is_empty() {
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
                            // The block is still read to its end.
                            state.when = Bool::from_bool(false);
                            if let Some(target) = target {
                                let term = Term::fresh(target, returns, symbols).map_err(at)?;
                                state.set(target, term);
                            }
                        }
                    }
                }
                StatementKind::Gap { gap } => {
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
            let mut next = state.clone();
            // Not simplified by Z3: it would use operations of its own, which
            // other solvers do not know.
            if condition.as_bool() != Some(true) {
                next.when = Bool::and(&[&state.when, condition]);
            }
            ways.left.push((shape.index[to], next));
        };
        match &block.ending.kind {
            EndingKind::Goto(next) => go(next, &Bool::from_bool(true)),
            EndingKind::If { condition, then, otherwise } => {
                let condition = eval(&state, condition)?.bool();
                go(then, &condition);
                go(otherwise, &condition.not());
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
                    what: What::Check(check.clone()),
                    instance: program.instance.clone(),
                    source,
                });
                self.facts.push(state.when.not());
            }
        }
        Ok(ways)
    }

    /// A call of a function with a contract. The code is not looked at, so a
    /// function may also call itself: if every call it makes keeps the contract,
    /// then so does it, whenever it returns.
    fn promised(
        &mut self,
        contract: &Contract,
        args: Vec<Term>,
        when: &Bool,
        memory: Memory,
        (instance, source): (&str, u32),
    ) -> encode::Encoded<Exits> {
        if args.iter().any(points_to_own) {
            let callee = &contract.function;
            return Err(format!("a pointer to a local variable, given to {callee}"));
        }
        let mut scope = Scope::new(self.symbols, &args);
        let callee = &contract.instance;
        self.relies_on.insert(callee.clone());
        for (condition, (_, t)) in contract.requires.iter().enumerate() {
            let met = scope.truth(t)?;
            self.obligations.push(Obligation {
                fails: Bool::and(&[when, &met.not()]),
                facts: self.facts.len(),
                what: What::Requires { callee: callee.clone(), condition },
                instance: instance.into(),
                source,
            });
            self.facts.push(when.implies(&met));
        }
        let result = Term::fresh("result", &contract.returns, self.symbols)?;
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
                    self.facts.push(applies.implies(result.equals(&scope.value(v)?)));
                    settled.push(applies);
                }
                Outcome::Raises(kind) => {
                    let ty = payload(self.symbols.package, callee, kind);
                    let payload = Term::fresh("raised", ty, self.symbols)?;
                    self.choices.push(Choice {
                        site: promise(&self.path, i + 1),
                        free: Free::Raised(callee.clone()),
                        value: payload.clone(),
                        when: applies.clone(),
                    });
                    settled.push(applies.clone());
                    let memory = memory.clone();
                    raised.push(Raised {
                        when: applies,
                        kind: kind.clone(),
                        payload,
                        memory,
                        source,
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
        Ok(Exits { returned: Some((returns, result, memory)), raised })
    }

    /// Why a function has no program: the gap says it better than "missing".
    fn no_program(&self, instance: &str) -> String {
        let declared = self.symbols.package.declarations.iter().find(|d| d.instance == instance);
        let symbol = declared.map(|d| &d.symbol);
        let gap = self
            .symbols
            .package
            .gaps
            .iter()
            .find(|g| g.instance.is_none() && Some(&g.symbol) == symbol);
        match gap {
            Some(gap) => {
                format!("a call of {instance}, which has {}: {}", gap.reason, gap.explanation)
            }
            None => format!("a call of {instance}, which has no program"),
        }
    }
}

fn points_to_own(term: &Term) -> bool {
    match term {
        Term::Ptr(p) => p.ways.iter().any(|way| matches!(way.base, Base::Own(_))),
        Term::Rec(_, fields) => fields.iter().any(|(_, t)| points_to_own(t)),
        _ => false,
    }
}

pub(crate) fn merge(states: Vec<State>) -> State {
    let mut states = states.into_iter();
    let first = states.next().expect("at least one path leads here");
    states.fold(first, |mut a, b| {
        for (name, there) in b.variables {
            match a.variables.get_mut(name) {
                Some(here) => *here = here.choose(&a.when, &there),
                // Not assigned on every path, so it is not read from here on.
                None => {
                    a.variables.insert(name, there);
                }
            }
        }
        a.lost.extend(b.lost);
        a.raised.extend(b.raised);
        a.memory = a.memory.choose(&a.when, b.memory);
        a.when = Bool::or(&[a.when, b.when]);
        a
    })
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
                (Op::Aligned, [Term::Ptr(p), Term::Nat(n)]) => Term::Bool(memory.aligned(p, n)?),
                (Op::Initialized, [Term::Ptr(p), Term::Nat(n)]) => {
                    Term::Bool(memory.initialized(p, n, symbols)?)
                }
                _ => encode::apply(*op, index, &args, symbols)
                    .ok_or_else(|| format!("operation {}", op.text()))?,
            }
        }
        Expr::NullPtr if symbols.whole => Term::Ptr(Pointer::to(Base::Null)),
        Expr::NullPtr | Expr::Global(_) => return Err("a pointer".into()),
        Expr::NullRef => return Err("a reference to an object".into()),
        Expr::Seq { .. } => return Err("a sequence".into()),
    })
}
