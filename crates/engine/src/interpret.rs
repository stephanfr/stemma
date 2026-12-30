//! Runs Core programs on concrete values. This is the second, independent
//! reading of what Core means: it shares no code with the query generator, so
//! that each can catch mistakes in the other.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use num_bigint::{BigInt, BigUint, Sign};
use stemma_core::Op;
use stemma_core::ast::*;
use stemma_spec::checked::{self, Outcome};

use crate::contract::{Computed, Contracts, Given};
use crate::shared::{at_any_time, counts, inside, stays};
use crate::store::{Byte, Claim, Ghost, Own, Store};
use crate::value::{Base, Pointer, Value, signed};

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
    /// A call was not given a valid object for a reference.
    NoObject {
        callee: String,
        /// Counted from 0.
        param: usize,
        source: u32,
    },
    /// A call was given something that breaks a rule of its type.
    Ruleless {
        callee: String,
        /// Counted from 0, among those that the callee relies on.
        rule: usize,
        source: u32,
    },
    /// Something that is claimed about a loop did not hold when it started
    /// over.
    Broken {
        /// The loop's ID.
        id: String,
        /// Counted from 0.
        claim: usize,
        source: u32,
    },
    /// An atomic operation made a change that the type does not allow this task.
    Misstep {
        ty: String,
        source: u32,
    },
    /// After such a change, the object does not keep a rule of its type.
    Unkept {
        ty: String,
        /// Counted from 0.
        rule: usize,
        source: u32,
    },
    /// Another task may use the same bytes at the same time.
    Race {
        ty: String,
        source: u32,
    },
    /// An `assume` was false, or a function returned what its contract rules
    /// out: this run cannot happen.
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
    /// The values that `havoc` gives, one for each time that it is reached.
    /// After those come zeros.
    pub choices: HashMap<Site, VecDeque<Value>>,
    /// How often each choice was needed.
    pub chosen: HashMap<Site, usize>,
    /// Calls of these functions do what the contract says, whatever their code
    /// does. What it leaves open is a choice.
    pub contracts: Contracts<'a>,
    /// Statements left before a run is given up.
    pub steps: u64,
    /// What is known of the objects that other tasks use too, when a run
    /// starts. In a run, the others do nothing.
    pub(crate) ghosts: Vec<Ghost>,
    /// Functions with a contract whose code is run all the same.
    pub(crate) followed: BTreeSet<String>,
    /// Which of those calls also have to give what the contract asks for, by the
    /// path to each.
    pub(crate) summed: HashSet<Vec<(String, usize)>>,
    /// What its contract claims about wake-ups.
    pub(crate) claims: Vec<Claim>,
    /// What the function was given.
    args: Vec<Value>,
    /// The memory, also after a run.
    pub(crate) memory: Store,
    /// The memory as the run found it.
    pub(crate) start: Store,
}

enum Stop {
    End(End),
    Raised(String, Value),
}

type Run<T> = Result<T, Stop>;

/// What a contract says, if it says something about this run.
fn sure<T>(found: Computed<T>) -> Run<T> {
    found.or_else(unsupported)
}

fn unsupported<T>(what: impl Into<String>) -> Run<T> {
    Err(Stop::End(End::Unsupported(what.into())))
}

struct Frame<'a> {
    variables: HashMap<&'a str, Value>,
    raised: Option<(String, Value)>,
    /// The memory when it was called, if something is claimed about its loops.
    before: Option<Store>,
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
            chosen: HashMap::new(),
            contracts: Contracts::new(),
            steps: u64::MAX,
            ghosts: vec![],
            followed: BTreeSet::new(),
            summed: HashSet::new(),
            claims: vec![],
            args: vec![],
            memory: Store::new(package),
            start: Store::new(package),
        }
    }

    pub fn run(&mut self, program: &'a Program, args: Vec<Value>) -> End {
        self.memory = Store::new(self.package);
        let refers = program.params.iter().filter_map(|p| p.refers.as_ref());
        self.memory.make_places(self.package, refers);
        self.memory.ghosts = self.ghosts.clone();
        self.memory.claims = self.claims.clone();
        self.args = args.clone();
        self.start = self.memory.clone();
        match self.call(program, args, &mut vec![]) {
            Ok(value) => End::Returned(self.made(program).unwrap_or(value)),
            Err(Stop::Raised(kind, payload)) => End::Raised { kind, payload },
            Err(Stop::End(end)) => end,
        }
    }

    /// The bytes of the memory that a pointer was given with, as the last run
    /// left them. `None` where Core says nothing about a byte.
    pub fn left(&self, pointer: &Pointer) -> Vec<Option<u8>> {
        let start = Pointer { offset: 0, ..pointer.clone() };
        let size = self.memory.extent(&start).0;
        let bytes = self.memory.contents(&start, size).unwrap_or_default();
        let number = |b: &Byte| if let Byte::Number(n) = b { Some(*n) } else { None };
        bytes.iter().map(number).collect()
    }

    fn call(
        &mut self,
        program: &'a Program,
        args: Vec<Value>,
        path: &mut Vec<(String, usize)>,
    ) -> Run<Value> {
        let names = program.params.iter().map(|p| p.name.as_str());
        let claimed =
            self.contracts.loops.keys().any(|(instance, _)| *instance == program.instance);
        let before = claimed.then(|| self.memory.clone());
        let mut frame = Frame { variables: names.zip(args).collect(), raised: None, before };
        let mut block = &program.blocks[0];
        'blocks: loop {
            if let Some(id) = &block.loop_id {
                self.claims(program, id, &frame, block.ending.source)?;
            }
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
                    StatementKind::Load { target, ty, pointer } => {
                        let pointer = self.pointer(&frame, pointer)?;
                        let size = sure(self.memory.size_of(ty))?;
                        self.no_race(&pointer, size, false, statement.source)?;
                        let value = match sure(self.memory.load(&pointer, ty))? {
                            Some(value) => value,
                            // Anything could be there.
                            None => self.zero(ty)?,
                        };
                        frame.variables.insert(target, value);
                    }
                    StatementKind::Store { ty, pointer, value } => {
                        let pointer = self.pointer(&frame, pointer)?;
                        let value = self.eval(&frame, value)?;
                        let bytes = sure(self.memory.bytes(ty, &value))?;
                        self.no_race(&pointer, bytes.len() as u64, true, statement.source)?;
                        self.memory.write(&pointer, &bytes);
                    }
                    // No other task runs, which is one of the things that can
                    // happen.
                    StatementKind::Atomic(a) => {
                        let pointer = self.pointer(&frame, &a.pointer)?;
                        let args = a.args.iter().map(|e| self.eval(&frame, e));
                        let args = args.collect::<Run<Vec<_>>>()?;
                        let bytes = a.ty.size(self.package).unwrap_or(0);
                        if let Some(n) = self.shared_at(&pointer, bytes) {
                            self.look(n)?;
                        }
                        let old = match a.action {
                            Action::Store => None,
                            _ => Some(match sure(self.memory.load(&pointer, &a.ty))? {
                                Some(value) => value,
                                None => self.zero(&a.ty)?,
                            }),
                        };
                        let with = |op| {
                            let pair = [old.clone().expect("it was read"), args[0].clone()];
                            apply(op, &[], &pair).expect("validated")
                        };
                        let new = match a.action {
                            Action::Load => None,
                            Action::Store | Action::Exchange => Some(args[0].clone()),
                            Action::Add => Some(with(Op::Bvadd)),
                            Action::Or => Some(with(Op::Bvor)),
                            Action::CompareExchange => match with(Op::Eq) {
                                Value::Bool(true) => Some(args[1].clone()),
                                _ => None,
                            },
                        };
                        if let Some(new) = new {
                            let bytes = sure(self.memory.bytes(&a.ty, &new))?;
                            let before = self.memory.clone();
                            self.memory.write(&pointer, &bytes);
                            let size = bytes.len() as u64;
                            self.changed(&pointer, size, &before, statement.source)?;
                        }
                        if let (Some(target), Some(old)) = (&a.target, old) {
                            frame.variables.insert(target, old);
                        }
                    }
                    StatementKind::Alloc { target, size, align, .. } => {
                        let size = self.number(&frame, size)?;
                        if size > 1 << 24 {
                            return unsupported("so much memory");
                        }
                        let bytes = vec![Byte::Unwritten; size as usize];
                        let base = Base::Own(self.memory.own.len());
                        self.memory.own.push(Own { align: *align, live: true, bytes });
                        frame.variables.insert(target, Value::Ptr(Pointer { base, offset: 0 }));
                    }
                    StatementKind::Copy { destination, source, count } => {
                        let to = self.pointer(&frame, destination)?;
                        let from = self.pointer(&frame, source)?;
                        let count = self.number(&frame, count)?;
                        let Some(bytes) = self.memory.read(&from, count) else {
                            return unsupported("a copy from outside of memory");
                        };
                        self.no_race(&from, count, false, statement.source)?;
                        self.no_race(&to, count, true, statement.source)?;
                        self.memory.write(&to, &bytes);
                    }
                    StatementKind::Fill { destination, byte, count } => {
                        let to = self.pointer(&frame, destination)?;
                        let count = self.number(&frame, count)?;
                        let byte = self.number(&frame, byte)? as u8;
                        if count > 1 << 24 {
                            return unsupported("so much memory");
                        }
                        self.no_race(&to, count, true, statement.source)?;
                        self.memory.write(&to, &vec![Byte::Number(byte); count as usize]);
                    }
                    StatementKind::Free { pointer } => {
                        let Base::Own(n) = self.pointer(&frame, pointer)?.base else {
                            return unsupported("the end of memory that was given");
                        };
                        self.memory.own[n].live = false;
                    }
                    StatementKind::Call { target, callee, args, raises_to } => {
                        let Callee::Direct(name) = callee else {
                            return unsupported("indirect call");
                        };
                        let args = args.iter().map(|a| self.eval(&frame, a));
                        let args = args.collect::<Run<Vec<_>>>()?;
                        path.push((block.name.clone(), i));
                        let safety = program.view != View::Contract;
                        let result = if self.contracts.contains_key(name.as_str())
                            && !self.followed.contains(name)
                        {
                            self.promised(name, &args, path, statement.source)
                        } else if let Some(&callee) = self.programs.get(&(name.as_str(), safety)) {
                            let asked = match self.summed.contains(path) {
                                true => self.expected(name, &args, statement.source),
                                false => Ok(()),
                            };
                            asked.and_then(|()| self.call(callee, args, path))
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

    /// The object that a run has made in the place for its result, as far as
    /// it has values.
    fn made(&self, program: &Program) -> Option<Value> {
        let places = program.params.iter().filter_map(|p| p.refers.as_ref());
        let mut places = places.filter(|r| r.what != Referred::Object).enumerate();
        let (n, refers) = places.find(|(_, r)| r.what == Referred::Result)?;
        let pointer = Pointer { base: Base::Own(n), offset: 0 };
        self.memory.object(self.package, &pointer, &refers.ty)
    }

    fn choose(&mut self, site: Site, ty: &Type) -> Run<Value> {
        let value = match self.choices.get_mut(&site).and_then(VecDeque::pop_front) {
            Some(value) => value,
            None => self.zero(ty)?,
        };
        *self.chosen.entry(site).or_default() += 1;
        Ok(value)
    }

    /// Whether a call gives a function what its contract asks for.
    fn expected(&mut self, callee: &str, args: &[Value], source: u32) -> Run<()> {
        let contract = self.contracts[callee];
        for n in self.given_to(contract, args) {
            self.look(n)?;
        }
        let before = &self.memory;
        let by = self.acting(contract, args);
        let given = Given::new(args, before, before);
        for (param, (p, arg)) in contract.params.iter().zip(args).enumerate() {
            let (Some(refers), Value::Ptr(pointer)) = (&p.refers, arg) else { continue };
            let there = before.has_place(self.package, pointer, &refers.ty)
                && (refers.what != Referred::Object
                    || before.has_contents(self.package, pointer, &refers.ty));
            if !there {
                return Err(Stop::End(End::NoObject { callee: callee.into(), param, source }));
            }
        }
        for (rule, r) in contract.given.iter().enumerate() {
            if !counts(self.package, &self.contracts, contract, r, by) {
                continue;
            }
            if !sure(given.holds(&r.truth))? {
                return Err(Stop::End(End::Ruleless { callee: callee.into(), rule, source }));
            }
        }
        for (condition, (_, t)) in contract.requires.iter().enumerate() {
            if !sure(given.holds(t))? {
                return Err(Stop::End(End::Unmet { callee: callee.into(), condition, source }));
            }
        }
        Ok(())
    }

    /// A call of a function with a contract. `path` leads to the call.
    fn promised(
        &mut self,
        callee: &str,
        args: &[Value],
        path: &[(String, usize)],
        source: u32,
    ) -> Run<Value> {
        self.expected(callee, args, source)?;
        let contract = self.contracts[callee];
        let common = self.given_to(contract, args);
        let before = self.memory.clone();
        let by = self.acting(contract, args);
        let mut given = Given::new(args, &before, &before);
        let mut applies = None;
        for (i, case) in contract.cases.iter().enumerate() {
            if applies.is_none() && sure(given.holds(&case.when))? {
                applies = Some((i, &case.outcome));
            }
        }
        for (n, (pointer, ty)) in changed(contract).into_iter().enumerate() {
            let Value::Ptr(pointer) = sure(given.compute(&pointer))? else {
                unreachable!("resolved")
            };
            let size = ty.size(self.package).unwrap_or(0);
            let site = promise(path, 1 + contract.cases.len() + n);
            let bytes = match self.choose(site, &Type::Ptr)? {
                Value::Ptr(p) if p.base != Base::Null => self.memory.read(&p, size),
                _ => None,
            };
            let bytes = bytes.unwrap_or_else(|| vec![Byte::Number(0); size as usize]);
            self.memory.write(&pointer, &bytes);
        }
        // What it did to objects that others use too kept to their rules.
        for n in 0..self.memory.ghosts.len() {
            self.moved(n, &before)?;
            if self.memory.ghosts[n].counts != before.ghosts[n].counts && self.unkept(n)?.is_some()
            {
                return Err(Stop::End(End::Impossible));
            }
        }
        for n in common {
            self.has_done(n, None, &before)?;
        }
        let after = self.memory.clone();
        given.after = &after;
        // The rules of types hold for what it returns and changes.
        let counts = |r: &&checked::Rule| stays(self.package, &self.contracts, contract, r, by);
        let these: Vec<&checked::Rule> = contract.kept.iter().filter(counts).collect();
        let kept = |given: &Given| {
            let mut all = these.iter();
            all.try_fold(true, |all, r| Ok(all && given.holds(&r.truth)?))
        };
        match applies {
            Some((_, Outcome::Returns(v))) => {
                let result = sure(given.compute(v))?;
                given.result = Some(&result);
                match sure(kept(&given))? {
                    true => Ok(result),
                    false => Err(Stop::End(End::Impossible)),
                }
            }
            Some((i, Outcome::Raises(kind))) => {
                let payload = payload(self.package, callee, kind);
                Err(Stop::Raised(kind.clone(), self.choose(promise(path, i + 1), payload)?))
            }
            Some((_, Outcome::Such(t))) => {
                let result = self.choose(promise(path, 0), &contract.returns)?;
                given.result = Some(&result);
                if !sure(given.holds(t))? || !sure(kept(&given))? {
                    return Err(Stop::End(End::Impossible));
                }
                Ok(result)
            }
            Some((_, Outcome::Unspecified)) | None => {
                let result = self.choose(promise(path, 0), &contract.returns)?;
                given.result = Some(&result);
                if !sure(kept(&given))? {
                    return Err(Stop::End(End::Impossible));
                }
                Ok(result)
            }
        }
    }

    /// Such an object, as an argument for what its type says.
    fn shared(&self, n: usize) -> Value {
        Value::Ptr(self.memory.ghosts[n].pointer.clone())
    }

    /// Counts how far the positions of an object have moved.
    fn moved(&mut self, n: usize, before: &Store) -> Run<()> {
        let args = [self.shared(n)];
        let is = self.contracts.shared[&*self.memory.ghosts[n].ty];
        let (old, new) =
            (Given::new(&args, before, before), Given::new(&args, &self.memory, &self.memory));
        let mut counts = self.memory.ghosts[n].counts.clone();
        for (count, p) in counts.iter_mut().zip(&is.positions) {
            let mut far = sure(new.count(&p.rest))? - sure(old.count(&p.rest))?;
            if far.sign() == Sign::Minus {
                far += sure(old.count(&p.every))?;
            }
            *count += far;
        }
        self.memory.ghosts[n].counts = counts;
        Ok(())
    }

    /// Whether the flag of a claim is set in some state, and the condition holds.
    fn state_of(&self, claim: &Claim, store: &Store) -> Run<(bool, bool)> {
        let given = Given::new(&self.args, store, store);
        let flag = sure(given.compute(&checked::Value::Load(claim.is.flag.clone().into())))?;
        let set = !matches!(flag, Value::Bv(_, n) if n == BigUint::ZERO);
        Ok((set, sure(given.holds(&claim.is.condition))?))
    }

    /// The function looks at this object.
    fn look(&mut self, n: usize) -> Run<()> {
        for i in 0..self.memory.claims.len() {
            let claim = &self.memory.claims[i];
            let (set, holds) = self.state_of(claim, &self.memory)?;
            let about = claim.about.is_none_or(|about| about == n);
            let nobody = about && !holds || claim.flag == n && !set;
            let waits = about && claim.set && !holds;
            let claim = &mut self.memory.claims[i];
            claim.waits |= waits;
            claim.nobody |= nobody;
        }
        Ok(())
    }

    /// The function has changed this object, by an atomic operation at `at`.
    fn has_done(&mut self, n: usize, at: Option<&Pointer>, before: &Store) -> Run<()> {
        for i in 0..self.memory.claims.len() {
            let claim = &self.memory.claims[i];
            let ((_, old), (set, new)) =
                (self.state_of(claim, before)?, self.state_of(claim, &self.memory)?);
            let given = Given::new(&self.args, &self.memory, &self.memory);
            let mut place = sure(given.pointer(&claim.is.flag.pointer))?;
            place.offset = place.offset.wrapping_add(claim.is.flag.offset);
            let own = claim.about == Some(n);
            let claim = &mut self.memory.claims[i];
            claim.set |= set && at == Some(&place);
            claim.nobody &= !own || old || !new;
        }
        self.look(n)
    }

    /// The innermost object that several tasks use and that has these bytes.
    fn shared_at(&self, at: &Pointer, size: u64) -> Option<usize> {
        let whole = |ghost: &Ghost| Type::Rec(ghost.ty.clone()).size(self.package).unwrap_or(0);
        let around = |(_, ghost): &(usize, &Ghost)| {
            let far = at.offset.checked_sub(ghost.pointer.offset);
            ghost.pointer.base == at.base && far.is_some_and(|far| far + size <= whole(ghost))
        };
        let all = self.memory.ghosts.iter().enumerate().filter(around);
        all.min_by_key(|(_, ghost)| whole(ghost)).map(|(n, _)| n)
    }

    /// The objects that several tasks use among what a call is given.
    fn given_to(&self, contract: &checked::Contract, args: &[Value]) -> Vec<usize> {
        let mut all = vec![];
        for (p, arg) in contract.params.iter().zip(args) {
            let (Some(refers), Value::Ptr(pointer)) = (&p.refers, arg) else { continue };
            for place in inside(self.package, &refers.ty, &self.contracts, None) {
                let offset = pointer.offset.wrapping_add(place.offset);
                all.extend(self.memory.ghosts.iter().position(|ghost| {
                    ghost.pointer.base == pointer.base
                        && ghost.pointer.offset == offset
                        && ghost.ty == place.ty
                }));
            }
        }
        all
    }

    /// The task of a callee that the function is.
    fn acting(&self, contract: &'a checked::Contract, args: &[Value]) -> Option<&'a str> {
        let fits = |by: &&str| {
            contract.params.iter().zip(args).all(|(p, arg)| {
                let (Some(refers), Value::Ptr(pointer)) = (&p.refers, arg) else { return true };
                if refers.what != Referred::Object {
                    return true;
                }
                let places = inside(self.package, &refers.ty, &self.contracts, Some(by));
                places.iter().all(|place| {
                    let offset = pointer.offset.wrapping_add(place.offset);
                    let at = Pointer { base: pointer.base.clone(), offset };
                    let ghost = self.memory.ghost(&at, &place.ty);
                    ghost.is_none_or(|ghost| ghost.task == place.task)
                })
            })
        };
        contract.by.iter().map(String::as_str).find(fits)
    }

    /// The first rule that an object does not keep.
    fn unkept(&self, n: usize) -> Run<Option<usize>> {
        let args = [self.shared(n)];
        let given = Given::new(&args, &self.memory, &self.memory);
        let rules = self.contracts.objects.get(&*self.memory.ghosts[n].ty).copied();
        for (rule, r) in rules.unwrap_or_default().iter().enumerate() {
            // The others are only true between two calls.
            if !at_any_time(r, &self.memory.ghosts[n].ty) {
                continue;
            }
            if !sure(given.holds(&r.truth))? {
                return Ok(Some(rule));
            }
        }
        Ok(None)
    }

    /// Whether the last run took a byte of the stream from its place in the ring
    /// of such an object, though its place was not given up.
    pub(crate) fn loses(&self, ty: &str) -> bool {
        let one = |old: &Ghost| {
            let ring = self.contracts.shared[ty].ring.as_ref()?;
            let args = [Value::Ptr(old.pointer.clone())];
            let before = Given::new(&args, &self.start, &self.start);
            let after = Given::new(&args, &self.memory, &self.memory);
            let place = before.pointer(&ring.memory.pointer).ok()?;
            let size = before.count(&ring.memory.size).ok()?;
            let mut number = after.count(&ring.from).ok()?;
            let end = before.count(&ring.from).ok()? + &size;
            while number < end {
                let far = u64::try_from(&number % &size).ok()?;
                let here = Pointer { offset: place.offset + far, ..place.clone() };
                let own = old.stream.get(&number).map(|b| vec![Byte::Number(*b)]);
                let there = |store: &Store| own.is_some() && store.read(&here, 1) == own;
                if there(&self.start) && !there(&self.memory) {
                    return Some(());
                }
                number += 1;
            }
            None
        };
        let mut both = self.start.ghosts.iter().zip(&self.memory.ghosts);
        both.any(|(old, new)| new.adds && new.ty == ty && one(old).is_some())
    }

    /// An atomic operation has written so many bytes.
    fn changed(&mut self, at: &Pointer, size: u64, before: &Store, source: u32) -> Run<()> {
        // The innermost object says who may do that.
        if let Some(n) = self.shared_at(at, size) {
            let ghost = &self.memory.ghosts[n];
            let ty = ghost.ty.clone();
            let far = at.offset - ghost.pointer.offset;
            let args = [self.shared(n)];
            let is = self.contracts.shared[&*ty];
            let mine = |s: &&checked::Step| {
                let bytes = s.ty.size(self.package).unwrap_or(0);
                Some(s.task) == ghost.task && s.offset <= far && far + size <= s.offset + bytes
            };
            let same = before.read(at, size) == self.memory.read(at, size);
            let fine = match is.steps.iter().find(mine) {
                _ if same => true,
                None => false,
                Some(checked::Step { only: None, .. }) => true,
                Some(checked::Step { only: Some(only), .. }) => {
                    sure(Given::new(&args, before, &self.memory).holds(only))?
                }
            };
            if !fine {
                return Err(Stop::End(End::Misstep { ty, source }));
            }
            self.moved(n, before)?;
        }
        let around = |ghost: &Ghost| {
            let whole = Type::Rec(ghost.ty.clone()).size(self.package).unwrap_or(0);
            let far = at.offset.checked_sub(ghost.pointer.offset);
            ghost.pointer.base == at.base && far.is_some_and(|far| far + size <= whole)
        };
        for n in 0..self.memory.ghosts.len() {
            if around(&self.memory.ghosts[n])
                && let Some(rule) = self.unkept(n)?
            {
                let ty = self.memory.ghosts[n].ty.clone();
                return Err(Stop::End(End::Unkept { ty, rule, source }));
            }
        }
        match self.shared_at(at, size) {
            Some(n) => self.has_done(n, Some(at), before),
            None => Ok(()),
        }
    }

    /// Reads or writes bytes that no other task may use at the same time.
    fn no_race(&self, at: &Pointer, size: u64, writes: bool, source: u32) -> Run<()> {
        let end = at.offset.saturating_add(size);
        for (n, ghost) in self.memory.ghosts.iter().enumerate() {
            let is = self.contracts.shared[&*ghost.ty];
            let race = || Err(Stop::End(End::Race { ty: ghost.ty.clone(), source }));
            let other = |s: &&checked::Step| Some(s.task) != ghost.task;
            if ghost.pointer.base == at.base {
                let meets = |from: u64, bytes: u64| {
                    let from = ghost.pointer.offset + from;
                    from < end && at.offset < from + bytes
                };
                let whole = Type::Rec(ghost.ty.clone()).size(self.package).unwrap_or(0);
                let field =
                    |s: &checked::Step| meets(s.offset, s.ty.size(self.package).unwrap_or(0));
                let within = |from: u64, bytes: u64| {
                    let from = ghost.pointer.offset + from;
                    from <= at.offset && end <= from + bytes
                };
                let own = |o: &checked::Owned| Some(o.task) == ghost.task;
                // One inside of it says itself who uses it.
                let fine = is.owns.iter().any(|o| own(o) && within(o.offset, o.size))
                    || is.inner.iter().any(|i| {
                        within(i.offset, Type::Rec(i.ty.clone()).size(self.package).unwrap_or(0))
                    });
                if !fine
                    && (writes && meets(0, whole)
                        || is.steps.iter().filter(other).any(field)
                        || is.owns.iter().any(|o| !own(o) && meets(o.offset, o.size)))
                {
                    return race();
                }
            }
            let Some(ring) = &is.ring else { continue };
            let args = [self.shared(n)];
            let given = Given::new(&args, &self.memory, &self.memory);
            let first = sure(given.pointer(&ring.memory.pointer))?;
            let bytes = sure(given.count(&ring.memory.size))?;
            if first.base != at.base || bytes.sign() != Sign::Plus {
                continue;
            }
            let (from, to) = (sure(given.count(&ring.from))?, sure(given.count(&ring.to))?);
            for place in at.offset..end {
                let Some(q) = place.checked_sub(first.offset) else { continue };
                if BigInt::from(q) >= bytes {
                    break;
                }
                // The first byte of the stream from the start on that belongs
                // there.
                let mut far = (BigInt::from(q) - &from) % &bytes;
                if far.sign() == Sign::Minus {
                    far += &bytes;
                }
                let held = &from + far < to;
                let fine = match (ghost.adds, writes) {
                    (true, true) => !held,
                    (true, false) => true,
                    (false, true) => false,
                    (false, false) => held && ghost.takes,
                };
                if !fine {
                    return race();
                }
            }
        }
        Ok(())
    }

    /// Tests what is claimed about a loop that starts over.
    fn claims(&self, program: &Program, id: &str, frame: &Frame, source: u32) -> Run<()> {
        let Some(l) = self.contracts.loops.get(&(&*program.instance, id)) else { return Ok(()) };
        let params = program.params.iter();
        let args: Vec<Value> = params.map(|p| frame.variables[p.name.as_str()].clone()).collect();
        let variable = |name: &str| {
            let value = frame.variables.get(name).cloned();
            value.ok_or_else(|| "a variable that has no value yet".to_string())
        };
        let inside = |v: &checked::Value| match v {
            checked::Value::Local(name) => variable(name),
            checked::Value::Held(name, record) => {
                let Value::Ptr(pointer) = variable(name)? else { unreachable!("resolved") };
                self.held(&pointer, record)
            }
            _ => unreachable!("only these belong to loops"),
        };
        let before = frame.before.as_ref().expect("it has claims");
        let mut given = Given::new(&args, before, &self.memory);
        given.inside = Some(&inside);
        for (claim, (_, t)) in l.keeps.iter().enumerate() {
            if !sure(given.holds(t))? {
                return Err(Stop::End(End::Broken { id: id.into(), claim, source }));
            }
        }
        Ok(())
    }

    /// The object that a pointer points to.
    fn held(&self, pointer: &Pointer, record: &str) -> Computed<Value> {
        let def = self.package.types.iter().find(|t| t.name == record).expect("resolved");
        let mut fields = vec![];
        for f in &def.fields {
            let offset = pointer.offset.wrapping_add(f.offset.ok_or("a type without a layout")?);
            let place = Pointer { base: pointer.base.clone(), offset };
            let stored = if f.ty == Type::Bool { Type::Bv(8) } else { f.ty.clone() };
            let value = match self.memory.load(&place, &stored) {
                Ok(Some(value)) => value,
                _ => return Err("a field without a value".into()),
            };
            let value = match (value, &f.ty) {
                (Value::Bv(_, n), Type::Bool) => Value::Bool(n.bits() > 0),
                (value, _) => value,
            };
            fields.push((f.name.clone(), value));
        }
        Ok(Value::Rec(record.into(), fields))
    }

    // Memory

    fn pointer(&self, frame: &Frame, e: &Expr) -> Run<Pointer> {
        match self.eval(frame, e)? {
            Value::Ptr(p) => Ok(p),
            _ => unreachable!("validated"),
        }
    }

    fn number(&self, frame: &Frame, e: &Expr) -> Run<u64> {
        match self.eval(frame, e)? {
            Value::Bv(_, n) => u64::try_from(n).or_else(|_| unsupported("a size this large")),
            _ => unreachable!("validated"),
        }
    }

    /// `None` if the operation has nothing to do with memory.
    fn predicate(&self, op: Op, args: &[Value]) -> Run<Option<Value>> {
        let [Value::Ptr(p), rest @ ..] = args else { return Ok(None) };
        let n = match rest {
            [Value::Bv(_, n)] => n.clone(),
            _ => BigUint::ZERO,
        };
        let (size, live) = self.memory.extent(p);
        Ok(Some(match op {
            Op::Live => Value::Bool(live),
            Op::InBounds => Value::Bool(n + p.offset <= size.into()),
            Op::Aligned => {
                let by = match u64::try_from(n) {
                    Ok(n) if n > 0 => n,
                    _ => return unsupported("such an alignment"),
                };
                match self.memory.is_aligned(p, by) {
                    Some(aligned) => Value::Bool(aligned),
                    None => return unsupported("a local variable aligned by chance"),
                }
            }
            Op::Initialized => {
                let count = u64::try_from(n).ok();
                let bytes = count.and_then(|n| self.memory.contents(p, n));
                let written = bytes.is_some_and(|b| !b.contains(&Byte::Unwritten));
                Value::Bool(count == Some(0) || written)
            }
            Op::PtrAdd => {
                let by = u64::try_from(n).expect("64 bits");
                let offset = p.offset.wrapping_add(by);
                Value::Ptr(Pointer { base: p.base.clone(), offset })
            }
            Op::Offset => Value::bv(64, p.offset),
            Op::Region => Value::Int(match &p.base {
                Base::Null => 0.into(),
                Base::Given(block) => block.id.into(),
                Base::Own(n) => BigInt::from(-1) - *n,
            }),
            _ => return Ok(None),
        }))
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
            Type::Ptr => Value::Ptr(Pointer::NULL),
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
                let found = match self.predicate(*op, &args)? {
                    None => apply(*op, index, &args),
                    found => found,
                };
                match found {
                    Some(value) => value,
                    None => return unsupported(format!("operation {}", op.text())),
                }
            }
            Expr::NullPtr => Value::Ptr(Pointer::NULL),
            Expr::Global(name) => {
                let n = self.package.globals.iter().position(|g| g.name == *name);
                let n = n.expect("validated");
                let Some(bytes) = &self.package.globals[n].constant else {
                    return unsupported("a global that is not constant");
                };
                // Far from the numbers that anything else gets.
                Value::Ptr(Pointer::to_constant((1 << 40) + n as u64, bytes))
            }
            Expr::NullRef | Expr::Seq { .. } => {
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

/// The objects that a call may change: those that the contract names, and the
/// one that it makes.
pub(crate) fn changed(contract: &checked::Contract) -> Vec<(checked::Value, &Type)> {
    let named = contract.changes.iter().map(|(v, ty)| (v.clone(), ty));
    let params = contract.params.iter().enumerate();
    let made = params.filter_map(|(i, p)| match &p.refers {
        Some(Refers { ty, what: Referred::Result }) => Some((checked::Value::Param(i), ty)),
        _ => None,
    });
    named.chain(made).collect()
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
