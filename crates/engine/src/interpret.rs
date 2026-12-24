//! Runs Core programs on concrete values. This is the second, independent
//! reading of what Core means: it shares no code with the query generator, so
//! that each can catch mistakes in the other.

use std::collections::{HashMap, HashSet};

use num_bigint::{BigInt, BigUint, Sign};
use stemma_core::Op;
use stemma_core::ast::*;
use stemma_spec::checked::Outcome;

use crate::contract::{Contracts, compute, holds};
use crate::value::{Value, signed};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    Returned(Value),
    Raised {
        kind: String,
        payload: Value,
    },
    /// An assertion was false, or control reached an `unreachable`.
    Failed {
        check: String,
        source: u32,
    },
    /// A call did not meet what the callee's contract requires.
    Unmet {
        callee: String,
        /// Counted from 0.
        condition: usize,
        source: u32,
    },
    /// An `assume` was false: this run cannot happen.
    Impossible,
    /// The program uses something the interpreter does not have.
    Unsupported(String),
}

/// Where a `havoc` or another free choice sits: the calls that lead to it, its
/// block and its statement.
pub type Site = (Vec<(String, usize)>, String, usize);

pub struct Interpreter<'a> {
    programs: HashMap<(&'a str, bool), &'a Program>,
    package: &'a Package,
    /// The values that `havoc` gives. Sites that are not listed get zeros.
    pub choices: HashMap<Site, Value>,
    /// The sites of the choices that runs needed.
    pub chosen: HashSet<Site>,
    /// Calls of these functions do what the contract says, whatever their code
    /// does. What it leaves open is a choice.
    pub contracts: Contracts<'a>,
    /// Statements left before a run is given up.
    pub steps: u64,
}

enum Stop {
    End(End),
    Raised(String, Value),
}

type Run<T> = Result<T, Stop>;

fn unsupported<T>(what: impl Into<String>) -> Run<T> {
    Err(Stop::End(End::Unsupported(what.into())))
}

struct Frame<'a> {
    variables: HashMap<&'a str, Value>,
    raised: Option<(String, Value)>,
}

impl<'a> Interpreter<'a> {
    pub fn new(package: &'a Package) -> Self {
        let mut programs = HashMap::new();
        for p in &package.programs {
            if p.view != View::Contract {
                programs.insert((p.instance.as_str(), true), p);
            }
            if p.view != View::Safety {
                programs.insert((p.instance.as_str(), false), p);
            }
        }
        Interpreter {
            programs,
            package,
            choices: HashMap::new(),
            chosen: HashSet::new(),
            contracts: Contracts::new(),
            steps: u64::MAX,
        }
    }

    pub fn run(&mut self, program: &'a Program, args: Vec<Value>) -> End {
        match self.call(program, args, &mut vec![]) {
            Ok(value) => End::Returned(value),
            Err(Stop::Raised(kind, payload)) => End::Raised { kind, payload },
            Err(Stop::End(end)) => end,
        }
    }

    fn call(
        &mut self,
        program: &'a Program,
        args: Vec<Value>,
        path: &mut Vec<(String, usize)>,
    ) -> Run<Value> {
        let names = program.params.iter().map(|p| p.name.as_str());
        let mut frame = Frame { variables: names.zip(args).collect(), raised: None };
        let mut block = &program.blocks[0];
        'blocks: loop {
            for (i, statement) in block.statements.iter().enumerate() {
                self.step()?;
                match &statement.kind {
                    StatementKind::Assign { target, value } => {
                        let value = self.eval(&frame, value)?;
                        frame.variables.insert(target, value);
                    }
                    StatementKind::Havoc { target } => {
                        let local = program.locals.iter().find(|l| l.name == *target);
                        let site = (path.clone(), block.name.clone(), i);
                        let value = self.choose(site, &local.expect("validated").ty)?;
                        frame.variables.insert(target, value);
                    }
                    StatementKind::Assert { condition, check } => {
                        if !self.truth(&frame, condition)? {
                            let (check, source) = (check.clone(), statement.source);
                            return Err(Stop::End(End::Failed { check, source }));
                        }
                    }
                    StatementKind::Assume { condition, .. } => {
                        if !self.truth(&frame, condition)? {
                            return Err(Stop::End(End::Impossible));
                        }
                    }
                    StatementKind::Call { target, callee, args, raises_to } => {
                        let Callee::Direct(name) = callee else {
                            return unsupported("indirect call");
                        };
                        let args = args.iter().map(|a| self.eval(&frame, a));
                        let args = args.collect::<Run<Vec<_>>>()?;
                        path.push((block.name.clone(), i));
                        let safety = program.view != View::Contract;
                        let result = if self.contracts.contains_key(name.as_str()) {
                            self.promised(name, &args, path, statement.source)
                        } else if let Some(&callee) = self.programs.get(&(name.as_str(), safety)) {
                            self.call(callee, args, path)
                        } else {
                            return unsupported(format!("{name} has no program"));
                        };
                        path.pop();
                        match (result, raises_to) {
                            (Ok(value), _) => {
                                if let Some(target) = target {
                                    frame.variables.insert(target, value);
                                }
                            }
                            (Err(Stop::Raised(kind, payload)), Some(handler)) => {
                                frame.raised = Some((kind, payload));
                                block = find(program, handler);
                                continue 'blocks;
                            }
                            (Err(stop), _) => return Err(stop),
                        }
                    }
                    other => return unsupported(statement_name(other)),
                }
            }
            self.step()?;
            let next =
                match &block.ending.kind {
                    EndingKind::Goto(next) => next,
                    EndingKind::If { condition, then, otherwise } => {
                        if self.truth(&frame, condition)? { then } else { otherwise }
                    }
                    EndingKind::Switch { value, cases, otherwise } => {
                        let Value::Bv(_, value) = self.eval(&frame, value)? else { unreachable!() };
                        cases.iter().find(|(v, _)| *v == value).map_or(otherwise, |(_, b)| b)
                    }
                    EndingKind::Return(e) => return self.eval(&frame, e),
                    EndingKind::Raise { kind, payload } => {
                        return Err(Stop::Raised(kind.clone(), self.eval(&frame, payload)?));
                    }
                    EndingKind::Unreachable { check } => {
                        let (check, source) = (check.clone(), block.ending.source);
                        return Err(Stop::End(End::Failed { check, source }));
                    }
                };
            block = find(program, next);
        }
    }

    fn choose(&mut self, site: Site, ty: &Type) -> Run<Value> {
        let value = match self.choices.get(&site) {
            Some(value) => value.clone(),
            None => self.zero(ty)?,
        };
        self.chosen.insert(site);
        Ok(value)
    }

    /// A call of a function with a contract. `path` leads to the call.
    fn promised(
        &mut self,
        callee: &str,
        args: &[Value],
        path: &[(String, usize)],
        source: u32,
    ) -> Run<Value> {
        let contract = self.contracts[callee];
        if let Some(condition) = contract.requires.iter().position(|(_, t)| !holds(t, args)) {
            return Err(Stop::End(End::Unmet { callee: callee.into(), condition, source }));
        }
        let case = contract.cases.iter().position(|case| holds(&case.when, args));
        match case.map(|i| (i, &contract.cases[i].outcome)) {
            Some((_, Outcome::Returns(v))) => Ok(compute(v, args)),
            Some((i, Outcome::Raises(kind))) => {
                let payload = payload(self.package, callee, kind);
                Err(Stop::Raised(kind.clone(), self.choose(promise(path, i + 1), payload)?))
            }
            Some((_, Outcome::Unspecified)) | None => {
                self.choose(promise(path, 0), &contract.returns)
            }
        }
    }

    fn step(&mut self) -> Run<()> {
        self.steps = match self.steps.checked_sub(1) {
            Some(left) => left,
            None => return unsupported("the run takes too many steps"),
        };
        Ok(())
    }

    fn zero(&self, ty: &Type) -> Run<Value> {
        Ok(match ty {
            Type::Unit => Value::Unit,
            Type::Bool => Value::Bool(false),
            Type::Bv(width) => Value::bv(*width, 0u8),
            Type::Int => Value::Int(0.into()),
            Type::Rec(name) => {
                let def = self.package.types.iter().find(|t| t.name == *name);
                let fields = def.expect("validated").fields.iter();
                let zeros = fields.map(|f| Ok((f.name.clone(), self.zero(&f.ty)?)));
                Value::Rec(name.clone(), zeros.collect::<Run<_>>()?)
            }
            _ => return unsupported("a type the interpreter does not have"),
        })
    }

    fn truth(&self, frame: &Frame, e: &Expr) -> Run<bool> {
        match self.eval(frame, e)? {
            Value::Bool(b) => Ok(b),
            _ => unreachable!("validated"),
        }
    }

    fn eval(&self, frame: &Frame, e: &Expr) -> Run<Value> {
        Ok(match e {
            Expr::Var(name) => frame.variables[name.as_str()].clone(),
            Expr::Bool(b) => Value::Bool(*b),
            Expr::Bv { width, value } => Value::Bv(*width, value.clone()),
            Expr::Int(i) => Value::Int(i.clone()),
            Expr::Unit => Value::Unit,
            Expr::Record { name, fields } => {
                let fields = fields.iter().map(|(f, e)| Ok((f.clone(), self.eval(frame, e)?)));
                Value::Rec(name.clone(), fields.collect::<Run<_>>()?)
            }
            Expr::Field { record, field } => match self.eval(frame, record)? {
                Value::Rec(_, fields) => {
                    fields.into_iter().find(|(f, _)| f == field).expect("validated").1
                }
                _ => unreachable!("validated"),
            },
            Expr::With { record, field, value } => {
                let value = self.eval(frame, value)?;
                let Value::Rec(name, mut fields) = self.eval(frame, record)? else {
                    unreachable!("validated")
                };
                fields.iter_mut().find(|(f, _)| f == field).expect("validated").1 = value;
                Value::Rec(name, fields)
            }
            Expr::RaisedIs(kind) => {
                Value::Bool(frame.raised.as_ref().is_some_and(|(k, _)| k == kind))
            }
            Expr::RaisedValue(kind) => match &frame.raised {
                Some((k, payload)) if k == kind => payload.clone(),
                // Any value would do, but none is right.
                _ => return unsupported("the payload of another kind of exit"),
            },
            // `&&`, `||`, `==>` and `ite` need no special order: expressions
            // have no effects, and every operation has a result.
            Expr::Op { op, index, args } => {
                let args = args.iter().map(|a| self.eval(frame, a)).collect::<Run<Vec<_>>>()?;
                match apply(*op, index, &args) {
                    Some(value) => value,
                    None => return unsupported(format!("operation {}", op.text())),
                }
            }
            Expr::NullPtr | Expr::NullRef | Expr::Global(_) | Expr::Seq { .. } => {
                return unsupported("a pointer or a sequence");
            }
        })
    }
}

/// Where a free value of a call with a contract sits: its result is number 0,
/// and what case `n` raises is number `n + 1`.
pub(crate) fn promise(path: &[(String, usize)], n: usize) -> Site {
    (path.to_vec(), String::new(), n)
}

/// The type of what a function raises.
pub(crate) fn payload<'a>(package: &'a Package, instance: &str, kind: &str) -> &'a Type {
    let programs = package.programs.iter().filter(|p| p.instance == instance);
    let declared = package.declarations.iter().filter(|d| d.instance == instance);
    let mut raises = programs.flat_map(|p| &p.raises).chain(declared.flat_map(|d| &d.raises));
    &raises.find(|r| r.kind == kind).expect("resolved").payload
}

fn find<'a>(program: &'a Program, name: &str) -> &'a Block {
    program.blocks.iter().find(|b| b.name == name).expect("validated")
}

pub(crate) fn statement_name(kind: &StatementKind) -> &'static str {
    match kind {
        StatementKind::Assign { .. } => "assignment",
        StatementKind::Havoc { .. } => "havoc",
        StatementKind::Assert { .. } => "assert",
        StatementKind::Assume { .. } => "assume",
        StatementKind::Call { .. } => "call",
        StatementKind::Gap { .. } => "a gap",
        StatementKind::Get { .. } | StatementKind::Set { .. } | StatementKind::New { .. } => {
            "objects"
        }
        _ => "byte memory",
    }
}

/// `None` for operations on pointers, memory and sequences, and for `div` and
/// `mod` by zero, which adapters assert not to happen.
pub(crate) fn apply(op: Op, index: &[u32], args: &[Value]) -> Option<Value> {
    use Value::{Bool, Bv, Int};
    Some(match (op, args) {
        (Op::Eq, [a, b]) => Bool(a == b),
        (Op::Ne, [a, b]) => Bool(a != b),
        (Op::Ite, [Bool(c), a, b]) => if *c { a } else { b }.clone(),
        (Op::Not, [Bool(a)]) => Bool(!a),
        (Op::And, [Bool(a), Bool(b)]) => Bool(*a && *b),
        (Op::Or, [Bool(a), Bool(b)]) => Bool(*a || *b),
        (Op::Implies, [Bool(a), Bool(b)]) => Bool(!a || *b),
        (_, [Int(a), Int(b)]) => integers(op, a, b)?,
        (Op::IntToBv, [Int(i)]) => wrap(index[0], i),
        (Op::Concat, [Bv(m, a), Bv(n, b)]) => Bv(m + n, (a << *n) | b),
        (_, [Bv(width, a), Bv(_, b)]) => pairs(op, *width, a, b)?,
        (_, [Bv(width, a)]) => match op {
            Op::Bvneg => wrap(*width, &-BigInt::from(a.clone())),
            Op::Bvnot => Bv(*width, (BigUint::from(1u8) << *width) - 1u8 - a),
            Op::Zext => Bv(index[0], a.clone()),
            Op::Sext => wrap(index[0], &signed(*width, a)),
            Op::Trunc => Value::bv(index[0], a.clone()),
            Op::Extract => Value::bv(index[0] - index[1] + 1, a >> index[1]),
            Op::Uint => Int(a.clone().into()),
            Op::Sint => Int(signed(*width, a)),
            _ => return None,
        },
        _ => return None,
    })
}

fn wrap(width: u32, value: &BigInt) -> Value {
    let size = BigInt::from(1) << width;
    let rest = ((value % &size) + &size) % size;
    Value::Bv(width, rest.to_biguint().expect("not negative"))
}

fn integers(op: Op, a: &BigInt, b: &BigInt) -> Option<Value> {
    use Value::{Bool, Int};
    Some(match op {
        Op::Add => Int(a + b),
        Op::Sub => Int(a - b),
        Op::Mul => Int(a * b),
        Op::Lt => Bool(a < b),
        Op::Le => Bool(a <= b),
        Op::Gt => Bool(a > b),
        Op::Ge => Bool(a >= b),
        Op::Div | Op::Mod if b.sign() == Sign::NoSign => return None,
        Op::Div | Op::Mod => {
            // Rounded so that the remainder is never negative.
            let (mut quotient, mut rest) = (a / b, a % b);
            if rest.sign() == Sign::Minus {
                quotient += if b.sign() == Sign::Minus { 1 } else { -1 };
                rest += BigInt::from(b.magnitude().clone());
            }
            Int(if op == Op::Div { quotient } else { rest })
        }
        _ => return None,
    })
}

fn pairs(op: Op, width: u32, a: &BigUint, b: &BigUint) -> Option<Value> {
    use Value::{Bool, Bv};
    let int = |x: &BigUint| BigInt::from(x.clone());
    let (sa, sb) = (signed(width, a), signed(width, b));
    let half = BigInt::from(1) << (width - 1);
    let signed_fits = |x: BigInt| x >= -&half && x < half;
    let unsigned_fits = |x: BigInt| x.sign() != Sign::Minus && x < (&half << 1);
    let zero = b.bits() == 0;
    Some(match op {
        Op::Bvadd => wrap(width, &(int(a) + int(b))),
        Op::Bvsub => wrap(width, &(int(a) - int(b))),
        Op::Bvmul => wrap(width, &(int(a) * int(b))),
        Op::Udiv if zero => wrap(width, &BigInt::from(-1)),
        Op::Udiv => Bv(width, a / b),
        Op::Urem if zero => Bv(width, a.clone()),
        Op::Urem => Bv(width, a % b),
        // By zero, SMT-LIB gives 1 for a negative dividend and -1 otherwise.
        Op::Sdiv if zero => wrap(width, &if sa.sign() == Sign::Minus { 1 } else { -1 }.into()),
        Op::Sdiv => wrap(width, &(sa / sb)),
        Op::Srem if zero => Bv(width, a.clone()),
        Op::Srem => wrap(width, &(sa % sb)),
        Op::Bvand => Bv(width, a & b),
        Op::Bvor => Bv(width, a | b),
        Op::Bvxor => Bv(width, a ^ b),
        Op::Shl | Op::Lshr | Op::Ashr => {
            let amount = u32::try_from(b).ok().filter(|n| *n < width);
            match (op, amount) {
                (Op::Shl, Some(n)) => wrap(width, &(int(a) << n)),
                (Op::Lshr, Some(n)) => Bv(width, a >> n),
                (Op::Ashr, n) => {
                    // Rounds down, as shifting in copies of the sign bit does.
                    wrap(width, &(sa >> n.unwrap_or(width)))
                }
                _ => Value::bv(width, 0u8),
            }
        }
        Op::Ult => Bool(a < b),
        Op::Ule => Bool(a <= b),
        Op::Slt => Bool(sa < sb),
        Op::Sle => Bool(sa <= sb),
        Op::UaddOverflows => Bool(!unsigned_fits(int(a) + int(b))),
        Op::UsubOverflows => Bool(!unsigned_fits(int(a) - int(b))),
        Op::UmulOverflows => Bool(!unsigned_fits(int(a) * int(b))),
        Op::SaddOverflows => Bool(!signed_fits(sa + sb)),
        Op::SsubOverflows => Bool(!signed_fits(sa - sb)),
        Op::SmulOverflows => Bool(!signed_fits(sa * sb)),
        Op::SdivOverflows => Bool(!zero && !signed_fits(sa / sb)),
        _ => return None,
    })
}
