//! Runs a loop-free program on unknown values, following every path at once.
//! Where paths meet, their values are merged under the conditions that lead
//! there.

use std::collections::HashMap;

use stemma_core::ast::*;
use stemma_solver::z3::ast::{Bool, Int};

use crate::check::Options;
use crate::encode::{self, Term, bv};
use crate::interpret::{Site, statement_name};

/// Something the engine cannot handle, which makes the function unsupported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub reason: String,
    /// The program it is in, and the location there.
    pub instance: String,
    pub source: Option<u32>,
}

type Run<T> = Result<T, Unsupported>;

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
}

/// The ways a program can end, each with the condition for it.
pub struct Exits {
    pub returned: Option<(Bool, Term)>,
    pub raised: Vec<Raised>,
}

#[derive(Clone)]
pub struct Raised {
    pub when: Bool,
    pub kind: String,
    pub payload: Term,
    /// Where it left the outermost program.
    pub source: u32,
}

pub struct Execution<'a> {
    package: &'a Package,
    options: &'a Options,
    programs: HashMap<(&'a str, bool), &'a Program>,
    /// What is known: assertions already passed and assumptions, each only on
    /// the paths that reach it.
    pub facts: Vec<Bool>,
    pub obligations: Vec<Obligation>,
    pub choices: Vec<(Site, Term)>,
    /// The assumptions met, with their reasons and places.
    pub assumptions: Vec<(AssumeReason, String, u32)>,
    path: Vec<(String, usize)>,
    /// Instances being executed, outermost first.
    active: Vec<&'a str>,
    statements: usize,
}

#[derive(Clone)]
struct State<'a> {
    when: Bool,
    variables: HashMap<&'a str, Term>,
    raised: Vec<Raised>,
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
    pub fn new(package: &'a Package, options: &'a Options) -> Self {
        Execution {
            package,
            options,
            programs: programs_by_view(package),
            facts: vec![],
            obligations: vec![],
            choices: vec![],
            assumptions: vec![],
            path: vec![],
            active: vec![],
            statements: 0,
        }
    }

    pub fn run(&mut self, program: &'a Program, args: Vec<Term>, when: Bool) -> Run<Exits> {
        let at = |source, reason: String| Unsupported {
            reason,
            instance: program.instance.clone(),
            source,
        };
        if let Some(head) = program.blocks.iter().find(|b| b.loop_id.is_some()) {
            return Err(at(Some(head.ending.source), "a loop".into()));
        }
        self.active.push(&program.instance);
        let names = program.params.iter().map(|p| p.name.as_str());
        let start = State { when, variables: names.zip(args).collect(), raised: vec![] };
        let mut waiting: HashMap<&str, Vec<State>> = HashMap::new();
        waiting.insert(&program.blocks[0].name, vec![start]);
        let mut returned: Vec<(Bool, Term)> = vec![];
        let mut raised: Vec<Raised> = vec![];

        for block in in_order(program) {
            // Nothing leads to the handler of a call that never raises.
            let Some(states) = waiting.remove(block.name.as_str()) else { continue };
            let mut state = merge(states);
            for (i, statement) in block.statements.iter().enumerate() {
                self.statements += 1;
                let source = statement.source;
                if self.statements > self.options.statements {
                    return Err(at(Some(source), "it is too large after inlining".into()));
                }
                let eval = |s: &State<'a>, e| self::eval(s, e).map_err(|r| at(Some(source), r));
                match &statement.kind {
                    StatementKind::Assign { target, value } => {
                        let value = eval(&state, value)?;
                        state.variables.insert(target, value);
                    }
                    StatementKind::Havoc { target } => {
                        let local = program.locals.iter().find(|l| l.name == *target);
                        let ty = &local.expect("validated").ty;
                        let term = Term::fresh(target, ty, self.package);
                        let term = term.map_err(|r| at(Some(source), r))?;
                        let site = (self.path.clone(), block.name.clone(), i);
                        self.choices.push((site, term.clone()));
                        state.variables.insert(target, term);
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
                    StatementKind::Call { target, callee, args, raises_to } => {
                        let Callee::Direct(name) = callee else {
                            return Err(at(Some(source), "an indirect call".into()));
                        };
                        let args = args.iter().map(|a| eval(&state, a)).collect::<Run<_>>()?;
                        let safety = program.view != View::Contract;
                        let callee = self.programs.get(&(name.as_str(), safety)).copied();
                        let Some(callee) = callee else {
                            let reason = self.no_program(name);
                            return Err(at(Some(source), reason));
                        };
                        if self.active.contains(&name.as_str()) {
                            return Err(at(Some(source), format!("a recursive call of {name}")));
                        }
                        if self.active.len() > self.options.depth {
                            return Err(at(Some(source), "calls nested too deeply".into()));
                        }
                        self.path.push((block.name.clone(), i));
                        let exits = self.run(callee, args, state.when.clone())?;
                        self.path.pop();

                        if !exits.raised.is_empty() {
                            let here = exits.raised.into_iter().map(|r| Raised { source, ..r });
                            let here: Vec<Raised> = here.collect();
                            match raises_to {
                                Some(handler) => {
                                    let any: Vec<_> = here.iter().map(|r| r.when.clone()).collect();
                                    let mut caught = state.clone();
                                    caught.when = Bool::or(&any);
                                    caught.raised = here;
                                    waiting.entry(handler).or_default().push(caught);
                                }
                                None => raised.extend(here),
                            }
                        }
                        match exits.returned {
                            Some((when, value)) => {
                                state.when = when;
                                if let Some(target) = target {
                                    state.variables.insert(target, value);
                                }
                            }
                            None => {
                                // Nothing after this call ever runs, but the
                                // block is still read to its end.
                                state.when = Bool::from_bool(false);
                                if let Some(target) = target {
                                    let term = Term::fresh(target, &callee.returns, self.package);
                                    let term = term.map_err(|r| at(Some(source), r))?;
                                    state.variables.insert(target, term);
                                }
                            }
                        }
                    }
                    StatementKind::Gap { gap } => {
                        let gap = &self.package.gaps[*gap as usize - 1];
                        return Err(at(
                            Some(source),
                            format!("{}: {}", gap.reason, gap.explanation),
                        ));
                    }
                    other => return Err(at(Some(source), statement_name(other).into())),
                }
            }

            let source = block.ending.source;
            let eval = |s: &State<'a>, e| self::eval(s, e).map_err(|r| at(Some(source), r));
            let mut go = |to: &'a str, condition: &Bool| {
                let mut next = state.clone();
                // Not simplified by Z3: it would use operations of its own, which
                // other solvers do not know.
                if condition.as_bool() != Some(true) {
                    next.when = Bool::and(&[&state.when, condition]);
                }
                waiting.entry(to).or_default().push(next);
            };
            match &block.ending.kind {
                EndingKind::Goto(next) => go(next, &Bool::from_bool(true)),
                EndingKind::If { condition, then, otherwise } => {
                    let condition = eval(&state, condition)?.bool();
                    go(then, &condition);
                    go(otherwise, &condition.not());
                }
                EndingKind::Switch { value, cases, otherwise } => {
                    let Term::Bv(value) = eval(&state, value)? else { unreachable!("validated") };
                    let mut none = vec![];
                    for (case, block) in cases {
                        let hit = value.eq(bv(value.get_size(), case));
                        go(block, &hit);
                        none.push(hit.not());
                    }
                    go(otherwise, &Bool::and(&none));
                }
                EndingKind::Return(e) => returned.push((state.when.clone(), eval(&state, e)?)),
                EndingKind::Raise { kind, payload } => raised.push(Raised {
                    when: state.when.clone(),
                    kind: kind.clone(),
                    payload: eval(&state, payload)?,
                    source,
                }),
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
        }
        self.active.pop();

        let returned = returned.into_iter().reduce(|(a, x), (b, y)| {
            let value = x.choose(&a, &y);
            (Bool::or(&[a, b]), value)
        });
        Ok(Exits { returned, raised })
    }

    /// Why a function has no program: the gap says it better than "missing".
    fn no_program(&self, instance: &str) -> String {
        let declared = self.package.declarations.iter().find(|d| d.instance == instance);
        let symbol = declared.map(|d| &d.symbol);
        let gap =
            self.package.gaps.iter().find(|g| g.instance.is_none() && Some(&g.symbol) == symbol);
        match gap {
            Some(gap) => {
                format!("a call of {instance}, which has {}: {}", gap.reason, gap.explanation)
            }
            None => format!("a call of {instance}, which has no program"),
        }
    }
}

/// The blocks, each after all blocks that lead to it.
fn in_order(program: &Program) -> Vec<&Block> {
    let index: HashMap<&str, usize> =
        program.blocks.iter().enumerate().map(|(i, b)| (b.name.as_str(), i)).collect();
    let next = |i: usize| -> Vec<usize> {
        let block: &Block = &program.blocks[i];
        let calls = block.statements.iter().filter_map(|s| match &s.kind {
            StatementKind::Call { raises_to, .. } => raises_to.as_deref(),
            _ => None,
        });
        calls.chain(block.ending.kind.targets()).map(|name| index[name]).collect()
    };
    let mut order = vec![];
    let mut seen = vec![false; program.blocks.len()];
    seen[0] = true;
    // Depth first, without recursion, since there can be many blocks.
    let mut stack = vec![(0, next(0))];
    while let Some((block, rest)) = stack.last_mut() {
        match rest.pop() {
            Some(i) if !seen[i] => {
                seen[i] = true;
                stack.push((i, next(i)));
            }
            Some(_) => {}
            None => {
                order.push(&program.blocks[*block]);
                stack.pop();
            }
        }
    }
    order.reverse();
    order
}

fn merge(states: Vec<State>) -> State {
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
        a.raised.extend(b.raised);
        a.when = Bool::or(&[a.when, b.when]);
        a
    })
}

fn eval(state: &State, e: &Expr) -> encode::Encoded<Term> {
    Ok(match e {
        Expr::Var(name) => state.variables[name.as_str()].clone(),
        Expr::Bool(b) => Term::Bool(Bool::from_bool(*b)),
        Expr::Bv { width, value } => Term::Bv(bv(*width, value)),
        Expr::Int(i) => Term::Int(i.to_string().parse::<Int>().expect("a decimal number")),
        Expr::Unit => Term::Unit,
        Expr::Record { name, fields } => {
            let fields = fields.iter().map(|(f, e)| Ok((f.clone(), eval(state, e)?)));
            Term::Rec(name.clone(), fields.collect::<encode::Encoded<_>>()?)
        }
        Expr::Field { record, field } => match eval(state, record)? {
            Term::Rec(_, fields) => {
                fields.into_iter().find(|(f, _)| f == field).expect("validated").1
            }
            _ => unreachable!("validated"),
        },
        Expr::With { record, field, value } => {
            let value = eval(state, value)?;
            let Term::Rec(name, mut fields) = eval(state, record)? else {
                unreachable!("validated")
            };
            fields.iter_mut().find(|(f, _)| f == field).expect("validated").1 = value;
            Term::Rec(name, fields)
        }
        Expr::RaisedIs(kind) => {
            let these = state.raised.iter().filter(|r| r.kind == *kind);
            Term::Bool(Bool::or(&these.map(|r| r.when.clone()).collect::<Vec<_>>()))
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
            let args = args.iter().map(|a| eval(state, a)).collect::<encode::Encoded<Vec<_>>>()?;
            encode::apply(*op, index, &args).ok_or_else(|| format!("operation {}", op.text()))?
        }
        Expr::NullPtr | Expr::Global(_) => return Err("a pointer".into()),
        Expr::NullRef => return Err("a reference to an object".into()),
        Expr::Seq { .. } => return Err("a sequence".into()),
    })
}
