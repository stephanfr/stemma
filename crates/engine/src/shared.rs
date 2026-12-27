//! Objects that several tasks use at the same time. What the type says about
//! them is relied on in one place and proved in the other: whatever the other
//! tasks do keeps to it, and so does each change that is made here.
//!
//! Positions and streams exist only in proofs. A position is a number in each
//! state of memory, and a stream is a function that never changes.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use num_bigint::{BigInt, BigUint};
use stemma_core::ast::{Package, Referred, Refers, Type};
use stemma_solver::z3::ast::{Bool, Int};
use stemma_solver::z3::{FuncDecl, Model, Sort};
use stemma_solver::{Answer, Query};
use stemma_spec::checked::{Contract, Number, Position, Shared, Step, Truth};

use crate::check::Options;
use crate::contract::{Contracts, Scope, extent, parts};
use crate::encode::{Encoded, Term, all};
use crate::execute::{Execution, What};
use crate::memory::{self, Cell, Cells, Content, Memory, Source, Whose};
use crate::pointer::{Base, Pointer};
use crate::store::Ghost;
use crate::symbols::{Carried, Known, Region, Symbols};
use crate::whole::{Nat, int};

/// Such an object, as far as proofs know it.
#[derive(Debug)]
pub(crate) struct Common {
    pub id: usize,
    pub base: Base,
    pub offset: Nat,
    /// The type's name in the package.
    pub ty: String,
    /// Its bytes, by their number.
    stream: FuncDecl,
    /// The positions at first.
    first: RefCell<HashMap<usize, Int>>,
}

impl Common {
    /// A byte of the stream.
    pub fn byte(&self, index: &Int, symbols: &Symbols) -> Int {
        let byte = self.peek(index);
        symbols.learn(Bool::and(&[byte.ge(0), byte.le(255)]));
        byte
    }

    /// The same for an example.
    pub fn peek(&self, index: &Int) -> Int {
        self.stream.apply(&[index]).as_int().expect("an integer")
    }

    pub fn first(&self, index: usize) -> Int {
        let mut first = self.first.borrow_mut();
        first.entry(index).or_insert_with(|| Int::fresh_const("position")).clone()
    }
}

/// Bytes of a stream that are in memory.
#[derive(Debug, Clone)]
pub(crate) struct Part {
    pub of: Rc<Common>,
    pub from: Int,
    pub to: Int,
    /// In a ring: where the first of them is.
    pub place: Option<Int>,
    /// The memory, if the program made it.
    pub local: Option<Rc<Region>>,
}

impl PartialEq for Part {
    fn eq(&self, other: &Part) -> bool {
        Rc::ptr_eq(&self.of, &other.of)
            && (&self.from, &self.to, &self.place) == (&other.from, &other.to, &other.place)
    }
}

impl Part {
    /// Which byte of the stream belongs so far from the start of the memory. In
    /// a ring, it is the only one of those that fit from the first one on.
    pub fn index(&self, at: &Int, size: &Int) -> Int {
        match &self.place {
            None => &self.from + at,
            Some(place) => {
                let around = at.lt(place).ite(size, &Int::from_i64(0));
                &self.from + at - place + around
            }
        }
    }

    /// Whether one of them belongs there.
    pub fn reaches(&self, at: &Int, size: &Int) -> Bool {
        match self.place {
            None => Bool::from_bool(true),
            Some(_) => self.index(at, size).lt(&self.to),
        }
    }
}

impl Symbols<'_> {
    /// The object at this place, which is a new one unless all are known.
    pub(crate) fn common(&self, pointer: &Pointer, ty: &str) -> Encoded<Rc<Common>> {
        let [way] = &pointer.ways[..] else {
            return Err("one of several objects that are in use by several tasks".into());
        };
        let same = |c: &&Rc<Common>| {
            c.ty == ty
                && c.base == way.base
                && c.offset.distance(&way.offset) == Some(BigUint::ZERO)
        };
        if let Some(known) = self.common.borrow().iter().find(same) {
            return Ok(known.clone());
        }
        if self.settled.get() && matches!(way.base, Base::Given(_)) {
            let reason = "an object that several tasks use and that is not given as a reference";
            return Err(reason.into());
        }
        let common = Rc::new(Common {
            id: self.common.borrow().len(),
            base: way.base.clone(),
            offset: way.offset.clone(),
            ty: ty.into(),
            stream: FuncDecl::new(self.name("stream"), &[&Sort::int()], &Sort::int()),
            first: RefCell::default(),
        });
        self.common.borrow_mut().push(common.clone());
        Ok(common)
    }
}

/// The objects of such types in an object, each by its offset and type.
pub(crate) fn inside(package: &Package, ty: &Type, contracts: &Contracts) -> Vec<(u64, String)> {
    let Type::Rec(name) = ty else { return vec![] };
    let own = contracts.shared.contains_key(name.as_str()).then(|| (0, name.clone()));
    let def = package.types.iter().find(|t| t.name == *name).expect("validated");
    let fields = def.sole_fields(package).into_iter();
    let fields = fields.filter_map(|f| Some((f.offset?, inside(package, &f.ty, contracts))));
    let fields = fields.flat_map(|(at, all)| all.into_iter().map(move |(n, ty)| (at + n, ty)));
    own.into_iter().chain(fields).collect()
}

/// An object that the function was given, and that others use too.
pub(crate) struct Tracked<'a> {
    pub common: Rc<Common>,
    pub region: Rc<Region>,
    pub pointer: Pointer,
    pub size: u64,
    pub is: &'a Shared,
    /// By the number of a change that a task may make, and of a position:
    /// whether it surely leaves the position where it is.
    keeps: Vec<Vec<bool>>,
    /// The positions at both ends of the ring, and the task that adds to it.
    ring: Option<(usize, usize, usize)>,
    /// The one that runs the function.
    pub task: Option<usize>,
    /// What the code keeps of each position at first.
    rests: Vec<Int>,
}

/// Who has done something since.
#[derive(Clone, Copy)]
pub(crate) enum Who<'w> {
    /// All tasks but the one that runs the function.
    Others,
    Anyone,
    /// The others, and here only these fields were changed.
    Around(&'w BTreeSet<u64>),
}

/// Stands for the bytes of a ring among the fields that were changed.
pub(crate) const RING: u64 = u64::MAX;

/// The object at the start of its own memory, with what changes in it.
fn apply(symbols: &Symbols, object: &Pointer, before: &Memory, step: &Step) -> Encoded<Memory> {
    let mut after = before.clone();
    for part in parts(symbols.package, &step.ty) {
        let place = object.add(&nat(step.offset + part.offset), symbols);
        let (ty, bytes) = (stored(&part.ty), part.size);
        let cell = Cell::value(&ty, bytes, Term::fresh("changed", &ty, symbols)?);
        after.put(&place, &[(0, cell)], bytes, symbols, &|_| true)?;
    }
    Ok(after)
}

fn nat(n: u64) -> Nat {
    Nat::constant(64, &n.into())
}

fn stored(ty: &Type) -> Type {
    if *ty == Type::Bool { Type::Bv(8) } else { ty.clone() }
}

/// What a type says about its objects, evaluated for one of them.
struct About<'s, 'a> {
    symbols: &'s Symbols<'a>,
    args: [Term; 1],
}

impl<'s, 'a> About<'s, 'a> {
    fn new(symbols: &'s Symbols<'a>, object: &Pointer) -> Self {
        About { symbols, args: [Term::Ptr(object.clone())] }
    }

    fn truth(&self, t: &Truth, before: &Memory, after: &Memory) -> Encoded<Bool> {
        Scope::new(self.symbols, &self.args).in_memory(before, after).truth(t)
    }

    fn number(&self, n: &Number, memory: &Memory) -> Encoded<Int> {
        Scope::new(self.symbols, &self.args).in_memory(memory, memory).integer(n)
    }

    /// What the code keeps of a position, and when that starts over.
    fn position(&self, p: &Position, memory: &Memory) -> Encoded<(Int, Int)> {
        Ok((self.number(&p.rest, memory)?, self.number(&p.every, memory)?))
    }
}

/// Finds out which changes leave which positions where they are. That what a
/// change keeps to is true of many changes as well is proved here too, since it
/// is relied on for all that others do between two moments.
fn keeps(package: &Package, ty: &str, is: &Shared, options: &Options) -> Encoded<Vec<Vec<bool>>> {
    let symbols = &Symbols::new(package, true);
    let ty = Type::Rec(ty.into());
    let (room, align) = extent(package, &ty)?;
    let filled = parts(package, &ty).iter().map(|p| (p.offset, p.size)).collect();
    let region = symbols.region_of("object", Known { room, align, filled, ..Known::default() });
    let mut object = Pointer::to(Base::Given(region.clone()));
    object.ways[0].offset = region.start.clone();
    let about = About::new(symbols, &object);
    let shown = |known: &[&Bool], b: &Bool| {
        let (facts, wrong) = (symbols.facts(), b.not());
        let query = Query::new(facts.iter().chain(known.iter().copied()).chain([&wrong]));
        let agrees = || matches!(query.ask_cvc5(options.limits), Ok(Some(false)));
        matches!(query.ask(options.limits), Answer::Unsatisfiable)
            && (!options.cross_check || agrees())
    };
    let first = Memory::default();
    let mut all = vec![];
    for step in &is.steps {
        let second = apply(symbols, &object, &first, step)?;
        let mut known = vec![];
        if let Some(only) = &step.only {
            let third = apply(symbols, &object, &second, step)?;
            let one = about.truth(only, &first, &second)?;
            let other = about.truth(only, &second, &third)?;
            let task = &is.tasks[step.task];
            if !shown(&[], &about.truth(only, &first, &first)?) {
                return Err(format!(
                    "what `{task}` keeps to is not true when it changes nothing, so nothing is \
                     known about what it does"
                ));
            }
            if !shown(&[&one, &other], &about.truth(only, &first, &third)?) {
                return Err(format!(
                    "what `{task}` keeps to is true of each change, but it is not proved to be \
                     true of two of them together"
                ));
            }
            known.push(one);
        }
        let known: Vec<&Bool> = known.iter().collect();
        let mut stay = vec![];
        for p in &is.positions {
            let (a, b) = (about.number(&p.rest, &first)?, about.number(&p.rest, &second)?);
            stay.push(a == b || shown(&known, &a.eq(&b)));
        }
        all.push(stay);
    }
    Ok(all)
}

/// The two numbers are apart by a multiple of `every`. Said with as few cases as
/// proofs need, since solvers are bad at multiples of something unknown.
fn multiple(apart: &Int, every: &Int, forward: bool) -> Bool {
    let twice = every * 2;
    let mut cases = vec![apart.eq(0), apart.eq(every), apart.ge(&twice)];
    if !forward {
        cases.extend([apart.eq(-every), apart.le(-twice)]);
    }
    Bool::or(&cases)
}

impl<'a> Tracked<'a> {
    pub fn new(
        symbols: &Symbols<'a>,
        contracts: &Contracts<'a>,
        (common, region): (Rc<Common>, Rc<Region>),
        by: Option<&str>,
        options: &Options,
    ) -> Encoded<Tracked<'a>> {
        let is = contracts.shared[common.ty.as_str()];
        let keeps = keeps(symbols.package, &common.ty, is, options)?;
        let ring = match &is.ring {
            None => None,
            Some(ring) => {
                let (Number::Position(from), Number::Position(to)) = (&ring.from, &ring.to) else {
                    return Err("a ring that does not go from one position to another".into());
                };
                let moves = |position: usize| {
                    let steps = is.steps.iter().zip(&keeps);
                    let moving = steps.filter(move |(_, keeps)| !keeps[position]);
                    moving.map(|(step, _)| step.task).collect::<BTreeSet<_>>()
                };
                let (starts, ends) = (moves(from.index), moves(to.index));
                let [writer] = ends.iter().copied().collect::<Vec<_>>()[..] else {
                    return Err("a ring that not exactly one task adds bytes to".into());
                };
                // Else what one of them reads could be overwritten.
                if starts.iter().any(|t| *t != writer) && starts.len() > 1 {
                    return Err("a ring that more than one task takes bytes from".into());
                }
                Some((from.index, to.index, writer))
            }
        };
        let size = extent(symbols.package, &Type::Rec(common.ty.clone()))?.0;
        let mut pointer = Pointer::to(common.base.clone());
        pointer.ways[0].offset = common.offset.clone();
        let task = by.and_then(|by| is.tasks.iter().position(|t| t == by));
        Ok(Tracked { common, region, pointer, size, is, keeps, ring, task, rests: vec![] })
    }

    /// Whether the task that runs the function may take bytes out of the ring,
    /// and nobody else.
    fn takes(&self) -> bool {
        let Some((first, ..)) = self.ring else { return false };
        let mut steps = self.is.steps.iter().zip(&self.keeps);
        self.task.is_some() && steps.all(|(s, keeps)| keeps[first] || Some(s.task) == self.task)
    }

    /// What a model says about it.
    pub fn ghost(&self, model: &Model) -> Option<Ghost> {
        /// Bytes of the stream before and after the positions.
        const NEAR: i64 = 256;
        let number = |i: &Int| model.eval(i, true)?.to_string().parse::<BigInt>().ok();
        let firsts = (0..self.is.positions.len()).map(|i| number(&self.common.first(i)));
        let counts = firsts.collect::<Option<Vec<_>>>()?;
        // Only how far they are apart was said, so all of them can be moved to
        // where the first one starts over when it should.
        let first = self.ring.map_or(0, |(first, _, _)| first);
        let extra = match self.rests.get(first) {
            Some(rest) => &counts[first] - number(rest)?,
            None => BigInt::from(0),
        };
        let mut stream = HashMap::new();
        if let (Some(low), Some(high)) = (counts.iter().min(), counts.iter().max())
            && high - low < BigInt::from(1 << 12)
        {
            let mut at = low.clone();
            while at < high + NEAR {
                let byte = self.common.peek(&int(&at));
                stream.insert(&at - &extra, number(&byte)?.try_into().unwrap_or(0));
                at += 1;
            }
        }
        Some(Ghost {
            pointer: self.pointer.value(model)?,
            ty: self.common.ty.clone(),
            counts: counts.iter().map(|c| c - &extra).collect(),
            stream: stream.into(),
            adds: self.ring.is_some_and(|(_, _, writer)| Some(writer) == self.task),
            takes: self.takes(),
        })
    }

    fn count(&self, index: usize, memory: &Memory) -> Int {
        let known = memory.counts.get(&(self.common.id, index)).cloned();
        known.unwrap_or_else(|| self.common.first(index))
    }

    /// Where a place is, from the start of the object, if it is inside.
    pub fn place(&self, pointer: &Pointer, bytes: u64) -> Option<u64> {
        let [way] = &pointer.ways[..] else { return None };
        let same = matches!(&way.base, Base::Given(r) if Rc::ptr_eq(r, &self.region));
        let far = same.then(|| self.common.offset.distance(&way.offset))??;
        (&far + bytes <= BigUint::from(self.size)).then(|| u64::try_from(far).expect("small"))
    }

    /// Whether other tasks may move this position.
    pub fn others_move(&self, index: usize) -> bool {
        let mut steps = self.is.steps.iter().zip(&self.keeps);
        steps.any(|(s, keeps)| Some(s.task) != self.task && !keeps[index])
    }

    /// Whether another task may change these bytes of the object at any time.
    fn others_change(&self, at: u64, bytes: u64, package: &Package) -> bool {
        let others = self.is.steps.iter().filter(|s| Some(s.task) != self.task);
        let mut places = others.map(|s| (s.offset, s.ty.size(package).unwrap_or(u64::MAX)));
        places.any(|(from, size)| from < at + bytes && at < from.saturating_add(size))
    }
}

/// What is asked about bytes that the function reads or writes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Use {
    Read,
    Write,
}

impl<'a> Execution<'a> {
    /// Finds the objects that others use too among what the function is given.
    pub(crate) fn track(
        &mut self,
        contract: Option<&'a Contract>,
        args: &[Term],
        memory: &mut Memory,
    ) -> Encoded<()> {
        let symbols = self.symbols;
        let Some(contract) = contract else { return Ok(()) };
        for (p, arg) in contract.params.iter().zip(args) {
            let Some(Refers { ty, what: Referred::Object }) = &p.refers else { continue };
            for (at, name) in inside(symbols.package, ty, self.contracts) {
                let pointer = arg.pointer().add(&nat(at), symbols);
                let Base::Given(region) = &pointer.ways[0].base else { continue };
                let common = symbols.common(&pointer, &name)?;
                let both = (common, region.clone());
                let by = self.contracts.task(contract);
                let mut one = Tracked::new(symbols, self.contracts, both, by, self.options)?;
                let about = About::new(symbols, &one.pointer);
                let rests = one.is.positions.iter().map(|p| Ok(about.position(p, memory)?.0));
                one.rests = rests.collect::<Encoded<_>>()?;
                for index in 0..one.is.positions.len() {
                    memory.counts.insert((one.common.id, index), one.common.first(index));
                }
                self.tracked.push(one.into());
            }
        }
        self.by = self.contracts.task(contract).map(String::from);
        symbols.settled.set(true);
        let always = Bool::from_bool(true);
        for t in self.tracked.clone() {
            let about = About::new(symbols, &t.pointer);
            for (index, p) in t.is.positions.iter().enumerate() {
                let (rest, _) = about.position(p, memory)?;
                self.facts.push(t.count(index, memory).ge(rest));
            }
            self.congruent(&t, &always, memory)?;
        }
        Ok(())
    }

    /// Two of them could not be told apart otherwise.
    pub(crate) fn are_apart(&self) -> Encoded<()> {
        for (i, a) in self.tracked.iter().enumerate() {
            for b in &self.tracked[..i] {
                if !Rc::ptr_eq(&a.region, &b.region) && !a.region.is_apart(&b.region) {
                    let reason = "two objects that several tasks use, and that may be the same \
                                  one unless the contract requires that they are `apart`";
                    return Err(reason.into());
                }
            }
        }
        Ok(())
    }

    /// How the positions of an object are related, whatever they are: each is
    /// what the code keeps plus a multiple of when that starts over.
    fn congruent(&mut self, t: &Tracked, when: &Bool, memory: &Memory) -> Encoded<()> {
        let about = About::new(self.symbols, &t.pointer);
        let each = t.is.positions.iter().enumerate();
        let each = each.map(|(i, p)| Ok((t.count(i, memory), about.position(p, memory)?)));
        let each = each.collect::<Encoded<Vec<_>>>()?;
        for (i, (p, (x, n))) in each.iter().enumerate() {
            for (q, (y, m)) in each[..i].iter().filter(|(_, (_, m))| m == n) {
                let apart = (p - x) - (q - y);
                let known = multiple(&apart, m, false);
                self.facts.push(when.implies(Bool::or(&[&n.le(0), &known])));
            }
        }
        Ok(())
    }

    /// What the type says about an object holds in this state too.
    fn rely(&mut self, t: &Tracked, when: &Bool, memory: &Memory) -> Encoded<()> {
        let about = About::new(self.symbols, &t.pointer);
        for r in self.contracts.objects.get(t.common.ty.as_str()).copied().unwrap_or_default() {
            let holds = about.truth(&r.truth, memory, memory)?;
            self.facts.push(when.implies(&holds));
        }
        Ok(())
    }

    /// Others may have done something with an object since.
    pub(crate) fn others(
        &mut self,
        t: &Tracked,
        who: Who,
        when: &Bool,
        memory: &mut Memory,
    ) -> Encoded<()> {
        let symbols = self.symbols;
        let own = |step: &Step| match who {
            Who::Others => false,
            Who::Anyone => true,
            Who::Around(fields) => fields.contains(&step.offset),
        };
        let acts = |step: &Step| Some(step.task) != t.task || own(step);
        let acting: Vec<usize> = (0..t.is.steps.len()).filter(|i| acts(&t.is.steps[*i])).collect();
        if acting.is_empty() {
            return Ok(());
        }
        symbols.shared.set(true);
        let before = memory.clone();
        let range = |s: &Step| (s.offset, s.offset + s.ty.size(symbols.package).unwrap_or(0));
        let overlap = |a: &Step, b: &Step| {
            let ((a, m), (b, n)) = (range(a), range(b));
            a < n && b < m
        };
        let steps: Vec<&Step> = acting.iter().map(|i| &t.is.steps[*i]).collect();
        let mut done: Vec<&Step> = vec![];
        for step in &steps {
            if done.iter().any(|s| (s.offset, &s.ty) == (step.offset, &step.ty)) {
                continue;
            }
            done.push(step);
            let offset = step.offset;
            // An example is a run in which the others do nothing.
            let quiet = !steps.iter().any(|s| Some(s.task) == t.task && overlap(s, step));
            for part in parts(symbols.package, &step.ty) {
                let ty = stored(&part.ty);
                if ty == Type::Ptr {
                    return Err("a pointer that other tasks change".into());
                }
                let place = t.pointer.add(&nat(offset + part.offset), symbols);
                let new = Term::fresh("shared", &ty, symbols)?;
                if quiet {
                    let old = before.load(&place, &ty, symbols)?.value;
                    symbols.learn(symbols.quiet.implies(new.equals(&old)));
                }
                if let (Type::Bool, Term::Nat(n)) = (&part.ty, &new) {
                    symbols.learn(n.value.le(1));
                }
                let whose = Whose { common: Some(t.common.id), foreign: quiet };
                let cell = Cell::value(&ty, part.size, new);
                let at = place.ways[0].offset.clone();
                memory.note_for(whose, Bool::from_bool(true), t.region.clone(), at, cell);
            }
        }
        // What each change keeps to is also true of all of them together, unless
        // some change does not keep to it.
        let about = About::new(symbols, &t.pointer);
        let mut promises: Vec<&Truth> = steps.iter().filter_map(|s| s.only.as_ref()).collect();
        promises.dedup();
        for only in promises {
            let clause = t.is.steps.iter().filter(|s| s.only.as_ref() == Some(only));
            let mixed = clause.flat_map(|s| steps.iter().filter(move |a| overlap(a, s)));
            if mixed.clone().all(|a| a.only.as_ref() == Some(only)) {
                let holds = about.truth(only, &before, memory)?;
                self.facts.push(when.implies(&holds));
            }
        }
        for (index, p) in t.is.positions.iter().enumerate() {
            if acting.iter().all(|i| t.keeps[*i][index]) {
                continue;
            }
            let (old, new) = (t.count(index, &before), Int::fresh_const("position"));
            memory.counts.insert((t.common.id, index), new.clone());
            let ((x, n), (y, _)) = (about.position(p, &before)?, about.position(p, memory)?);
            let forward = Bool::and(&[
                &new.ge(&old),
                &Bool::or(&[&n.le(0), &multiple(&((&new - y) - (&old - x)), &n, true)]),
            ]);
            self.facts.push(when.implies(&forward));
            let mine = |i: &&usize| Some(t.is.steps[**i].task) == t.task;
            if !acting.iter().filter(mine).any(|i| !t.keeps[*i][index]) {
                symbols.learn(symbols.quiet.implies(new.eq(&old)));
            }
        }
        if let Some((_, _, writer)) = t.ring
            && (t.task != Some(writer)
                || match who {
                    Who::Others => false,
                    Who::Anyone => true,
                    Who::Around(fields) => fields.contains(&RING),
                })
        {
            let foreign = t.task != Some(writer);
            let keeps = match foreign {
                // Nobody writes over a byte that only this task can take out.
                true if t.takes() => Some((self.still_held(t, &before, memory)?, true)),
                true => None,
                // Every function that adds bytes is proved to keep those that
                // are there already. In the middle of one, this need not be so.
                false if matches!(who, Who::Anyone) => {
                    Some((self.keeping(t, &before, memory)?, false))
                }
                false => None,
            };
            self.other_bytes(t, foreign, keeps, &before, memory)?;
        }
        self.congruent(t, when, memory)?;
        self.rely(t, when, memory)
    }

    /// The bytes in the ring can be others now.
    fn other_bytes(
        &self,
        t: &Tracked,
        foreign: bool,
        keeps: Option<(Part, bool)>,
        before: &Memory,
        memory: &mut Memory,
    ) -> Encoded<()> {
        let symbols = self.symbols;
        let ring = t.is.ring.as_ref().expect("it has one");
        let args = [Term::Ptr(t.pointer.clone())];
        let scope = Scope::new(symbols, &args).in_memory(before, before);
        let place = scope.value(&ring.memory.pointer)?;
        let size = scope.integer(&ring.memory.size)?;
        let one = |region: &Rc<Region>, offset: &Nat, log| {
            let source = Source { region: region.clone(), offset: offset.clone(), log };
            let written = Bool::from_bool(true);
            let cell = Cell { bytes: u64::MAX, content: Content::Kept(source), written };
            Rc::new(Cells::from([(0, cell)]))
        };
        for way in &place.pointer().ways {
            let region = match &way.base {
                Base::Null => continue,
                Base::Given(region) => region,
                Base::Own(_) => return Err("a ring in a local variable".into()),
            };
            let new = symbols.contents("shared", 0, vec![]);
            if let Some((part, all)) = keeps.clone() {
                let (region, offset) = (region.clone(), way.offset.clone());
                let old = Source { region, offset, log: before.log.clone() };
                let carried = Carried { old, size: size.clone(), part, all };
                assert!(new.carried.set(carried).is_ok(), "it is new");
            }
            let old = one(region, &way.offset, before.log.clone());
            let new = one(&new, &nat(0), None);
            let content = Content::Either(symbols.quiet.clone(), old, new, 0);
            let cell = Cell { bytes: u64::MAX, content, written: Bool::from_bool(true) };
            let whose = Whose { common: Some(t.common.id), foreign };
            let these = (region.clone(), way.offset.clone(), size.clone());
            let among = Some((way.offset.value.clone(), size.clone()));
            memory.note_some(whose, way.when.clone(), these, cell, among);
        }
        Ok(())
    }

    /// The object that an atomic operation is about, with the others' changes
    /// up to it. `None` if it is about nothing that a type says is shared.
    pub(crate) fn about_shared(
        &mut self,
        pointer: &Pointer,
        bytes: u64,
        when: &Bool,
        memory: &mut Memory,
    ) -> Encoded<Option<(Rc<Tracked<'a>>, u64)>> {
        if self.tracked.is_empty() || !pointer.is_given() {
            return Ok(None);
        }
        let found = self.tracked.iter().find_map(|t| Some((t.clone(), t.place(pointer, bytes)?)));
        let Some((t, at)) = found else {
            let reason = "an atomic operation on something else than the object that several \
                          tasks use";
            return Err(reason.into());
        };
        if t.task.is_none() {
            return Err(format!(
                "an atomic operation on a `{}`, for which the contract has to say which task \
                 calls the function: `by {}`",
                t.is.ty,
                t.is.tasks.join("` or `by ")
            ));
        }
        self.others(&t, Who::Others, when, memory)?;
        Ok(Some((t, at)))
    }

    /// An atomic operation has changed a field. This has to be one of the
    /// changes that the type allows the task, and all rules have to hold again.
    pub(crate) fn has_changed(
        &mut self,
        (t, at, bytes): (&Tracked, u64, u64),
        (old, new): (&Term, &Term),
        before: &Memory,
        when: &Bool,
        memory: &mut Memory,
        here: (&str, u32),
    ) -> Encoded<()> {
        let symbols = self.symbols;
        memory.mark(Whose { common: Some(t.common.id), foreign: false });
        let about = About::new(symbols, &t.pointer);
        let covers = |s: &&Step| {
            let size = s.ty.size(symbols.package).unwrap_or(0);
            Some(s.task) == t.task && s.offset <= at && at + bytes <= s.offset + size
        };
        let mut allowed = new.equals(old);
        if let Some(step) = t.is.steps.iter().find(covers) {
            allowed = match &step.only {
                None => Bool::from_bool(true),
                Some(only) => Bool::or(&[&allowed, &about.truth(only, before, memory)?]),
            };
        }
        let ty = t.common.ty.clone();
        self.oblige(when, &allowed, What::Step(ty.clone()), here);
        for (index, p) in t.is.positions.iter().enumerate() {
            let ((x, n), (y, _)) = (about.position(p, before)?, about.position(p, memory)?);
            if x == y {
                continue;
            }
            let far = &y - &x;
            let moved = y.ge(&x).ite(&far, &(&far + n));
            let new = t.count(index, before) + moved;
            memory.counts.insert((t.common.id, index), new);
        }
        self.congruent(t, when, memory)?;
        let rules = self.contracts.objects.get(ty.as_str()).copied().unwrap_or_default();
        for (rule, r) in rules.iter().enumerate() {
            let holds = about.truth(&r.truth, memory, memory)?;
            self.oblige(when, &holds, What::Stays { ty: ty.clone(), rule }, here);
        }
        Ok(())
    }

    /// Reads and writes that are not atomic must not meet with what others do at
    /// the same time. `known` are objects for which this was proved elsewhere.
    pub(crate) fn no_race(
        &mut self,
        (pointer, count): (&Pointer, &Int),
        how: Use,
        when: &Bool,
        memory: &Memory,
        here: (&str, u32),
        known: &[usize],
    ) -> Encoded<()> {
        if count.as_u64() == Some(0) || !pointer.is_given() {
            return Ok(());
        }
        let package = self.symbols.package;
        for t in self.tracked.clone() {
            if known.contains(&t.common.id) {
                continue;
            }
            let mut each = vec![];
            for way in &pointer.ways {
                let Base::Given(region) = &way.base else { continue };
                // Nobody changes a constant.
                if how == Use::Read && region.is_constant() {
                    continue;
                }
                let bytes = count.as_u64();
                let in_object = bytes.is_some_and(|n| region.is_in_object(&way.offset, n));
                let same = Rc::ptr_eq(region, &t.region);
                if let (true, true, Some(bytes)) = (same, in_object, bytes) {
                    // The rule about the ring says that it is elsewhere.
                    let far = way.offset.distance(&t.common.offset);
                    let near = t.common.offset.distance(&way.offset);
                    let apart = far.is_some_and(|n| n >= bytes.into())
                        && near.is_some_and(|n| n >= t.size.into());
                    let mut only = pointer.clone();
                    only.ways = vec![way.clone()];
                    let fine = match t.place(&only, bytes) {
                        _ if apart => true,
                        Some(at) => how == Use::Read && !t.others_change(at, bytes, package),
                        None => false,
                    };
                    if !fine {
                        each.push(way.when.not());
                    }
                    continue;
                }
                if !(in_object && region.is_apart(&t.region)) {
                    let (from, start) = (&way.offset.value, &t.common.offset.value);
                    let end = start + Int::from_u64(t.size);
                    each.push(Bool::or(&[
                        &way.when.not(),
                        &count.le(0),
                        &region.id.eq(&t.region.id).not(),
                        &end.le(from),
                        &(from + count).le(start),
                    ]));
                }
                if let Some(fine) =
                    self.beside_ring(&t, (region, &way.offset, count), how, memory)?
                {
                    each.push(Bool::or(&[&way.when.not(), &fine]));
                }
            }
            self.oblige(when, &all(&each), What::Race(t.common.ty.clone()), here);
        }
        Ok(())
    }

    /// That no byte is one in the ring that others use now. This is said of any
    /// one of them.
    fn beside_ring(
        &self,
        t: &Tracked,
        (region, offset, count): (&Rc<Region>, &Nat, &Int),
        how: Use,
        memory: &Memory,
    ) -> Encoded<Option<Bool>> {
        let (Some(ring), Some((_, _, writer))) = (&t.is.ring, t.ring) else { return Ok(None) };
        let writes = t.task == Some(writer);
        if writes && how == Use::Read {
            return Ok(None);
        }
        let part = self.ring(t, memory)?;
        let args = [Term::Ptr(t.pointer.clone())];
        let scope = Scope::new(self.symbols, &args).in_memory(memory, memory);
        let place = scope.value(&ring.memory.pointer)?;
        let size = scope.integer(&ring.memory.size)?;
        // What this task may still take out stays as it is until it does so.
        let takes = t.takes();
        let any = Int::fresh_const("used");
        let mut fine = vec![any.lt(0), any.ge(count)];
        let mut others = vec![];
        for way in &place.pointer().ways {
            let Base::Given(memory) = &way.base else { continue };
            let bytes = count.as_u64();
            if bytes.is_some_and(|n| region.is_in_object(offset, n))
                && memory.is_outside(&way.offset.value, &size, region)
            {
                continue;
            }
            let at = &offset.value + &any - &way.offset.value;
            let index = part.index(&at, &size);
            let allowed = match how {
                Use::Write if writes => index.ge(&part.to),
                Use::Read if takes => index.lt(&part.to),
                _ => Bool::from_bool(false),
            };
            let same = match Rc::ptr_eq(region, memory) {
                true => Bool::from_bool(false),
                false => region.id.eq(&memory.id).not(),
            };
            let all = [&way.when.not(), &same, &at.lt(0), &at.ge(&size), &allowed];
            others.push(Bool::or(&all));
        }
        if others.is_empty() {
            return Ok(None);
        }
        fine.push(all(&others));
        Ok(Some(Bool::or(&fine)))
    }

    /// The bytes of the stream that nothing between two states may have taken
    /// from their places in the ring: their places were not given up, and the
    /// ring was large enough for them at the beginning.
    fn keeping(&self, t: &Tracked, before: &Memory, after: &Memory) -> Encoded<Part> {
        let ring = t.is.ring.as_ref().expect("it has one");
        let args = [Term::Ptr(t.pointer.clone())];
        let scope = Scope::new(self.symbols, &args).in_memory(before, before);
        let to = scope.integer(&ring.from)? + scope.integer(&ring.memory.size)?;
        Ok(Part { to, ..self.ring(t, after)? })
    }

    /// The bytes that the ring held before, without those taken out since.
    fn still_held(&self, t: &Tracked, before: &Memory, after: &Memory) -> Encoded<Part> {
        let to = self.ring(t, before)?.to;
        Ok(Part { to, ..self.ring(t, after)? })
    }

    /// When a function has lost a byte that was at its place in the ring. This
    /// is said of any one of them. `None` if it adds none, or changes none.
    pub(crate) fn loses(
        &self,
        t: &Tracked,
        before: &Memory,
        after: &Memory,
    ) -> Encoded<Option<Bool>> {
        let Some((_, _, writer)) = t.ring else { return Ok(None) };
        let mut next = &after.log;
        let mut changed = false;
        while let Some(write) = next {
            next = &write.earlier;
            let in_object = || {
                let far = t.common.offset.distance(&write.offset);
                Rc::ptr_eq(&write.region, &t.region)
                    && far.zip(write.bytes()).is_some_and(|(far, n)| far + n <= t.size.into())
            };
            changed |= !write.whose.foreign && !in_object();
        }
        if t.task != Some(writer) || !changed {
            return Ok(None);
        }
        let symbols = self.symbols;
        let part = self.keeping(t, before, after)?;
        let (place, size) = self.ring_of(t, before)?.expect("it has one");
        let any = Int::fresh_const("held");
        let own = part.of.byte(&part.index(&any, &size), symbols);
        let mut lost = vec![];
        for way in &place.pointer().ways {
            let Base::Given(region) = &way.base else { continue };
            let at = &way.offset.value + &any;
            let held = |log| {
                let byte = memory::byte_at(region, &at, log, symbols)?;
                let written = memory::written_at(region, &at, log, symbols);
                Ok::<_, String>(Bool::and(&[&written, &byte.eq(&own)]))
            };
            lost.push(all(&[way.when.clone(), held(&before.log)?, held(&after.log)?.not()]));
        }
        let these = [any.ge(0), any.lt(&size), part.reaches(&any, &size), Bool::or(&lost)];
        Ok(Some(all(&these)))
    }

    /// The bytes that the ring of an object holds in some state.
    fn ring(&self, t: &Tracked, memory: &Memory) -> Encoded<Part> {
        let ring = t.is.ring.as_ref().expect("it has one");
        let args = [Term::Ptr(t.pointer.clone())];
        let scope = Scope::new(self.symbols, &args).in_memory(memory, memory);
        let size = scope.integer(&ring.memory.size)?;
        let (from, to) = (scope.integer(&ring.from)?, scope.integer(&ring.to)?);
        let place = scope.place_in_ring(&ring.from, &size)?;
        Ok(Part { of: t.common.clone(), from, to, place: Some(place), local: None })
    }

    /// Where the bytes in the ring of an object are, and how many.
    pub(crate) fn ring_of(&self, t: &Tracked, memory: &Memory) -> Encoded<Option<(Term, Int)>> {
        let Some(ring) = &t.is.ring else { return Ok(None) };
        let args = [Term::Ptr(t.pointer.clone())];
        let scope = Scope::new(self.symbols, &args).in_memory(memory, memory);
        Ok(Some((scope.value(&ring.memory.pointer)?, scope.integer(&ring.memory.size)?)))
    }

    /// Those that are inside of so many bytes, the first one first.
    pub(crate) fn within(
        &self,
        pointer: &Pointer,
        size: u64,
    ) -> Encoded<Vec<(Rc<Tracked<'a>>, u64)>> {
        let mut found = vec![];
        for t in &self.tracked {
            for way in &pointer.ways {
                if !matches!(&way.base, Base::Given(r) if Rc::ptr_eq(r, &t.region)) {
                    continue;
                }
                let far = way.offset.distance(&t.common.offset);
                let back = t.common.offset.distance(&way.offset);
                let (Some(far), Some(back), 1) = (far, back, pointer.ways.len()) else {
                    return Err(
                        "a change of something near an object that several tasks use".into()
                    );
                };
                if &far + t.size <= size.into() {
                    found.push((t.clone(), u64::try_from(far).expect("small")));
                } else if far < size.into() || back < t.size.into() {
                    return Err(
                        "a change of only a part of an object that several tasks use".into()
                    );
                }
            }
        }
        found.sort_by_key(|(_, at)| *at);
        // One inside of another is covered by it.
        let mut end = 0;
        for (t, at) in &found {
            if *at < end {
                return Err("an object that several tasks use inside of another one".into());
            }
            end = at + t.size;
        }
        Ok(found)
    }

    /// What a call left in the fields of an object, for examples.
    pub(crate) fn same_fields(
        &self,
        t: &Tracked,
        at: u64,
        contents: &Rc<Region>,
        after: &Memory,
    ) -> Encoded<()> {
        let symbols = self.symbols;
        let mut there = Pointer::to(Base::Given(contents.clone()));
        there.ways[0].offset = contents.start.clone();
        for part in parts(symbols.package, &Type::Rec(t.common.ty.clone())) {
            let ty = stored(&part.ty);
            if ty == Type::Ptr {
                continue;
            }
            let here = t.pointer.add(&nat(part.offset), symbols);
            let there = there.add(&nat(at + part.offset), symbols);
            let new = after.load(&here, &ty, symbols)?.value;
            let known = Memory::default().load(&there, &ty, symbols)?.value;
            symbols.learn(known.equals(&new));
        }
        Ok(())
    }

    /// The objects that others use too among what a call is given.
    pub(crate) fn given_to(&self, contract: &Contract, args: &[Term]) -> Encoded<Vec<usize>> {
        let mut found = vec![];
        for (p, arg) in contract.params.iter().zip(args) {
            let Some(Refers { ty, what: Referred::Object }) = &p.refers else { continue };
            for (at, name) in inside(self.symbols.package, ty, self.contracts) {
                let place = arg.pointer().add(&nat(at), self.symbols);
                if !matches!(&place.ways[..], [way] if matches!(way.base, Base::Given(_))) {
                    let reason = "a call with an object that several tasks use, but that is not \
                                  what the function was given";
                    return Err(reason.into());
                }
                found.push(self.symbols.common(&place, &name)?.id);
            }
        }
        Ok(found)
    }
}
