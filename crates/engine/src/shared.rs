//! Objects that several tasks use at the same time. What the type says about
//! them is relied on in one place and proved in the other: whatever the other
//! tasks do keeps to it, and so does each change that is made here.
//!
//! Positions and streams exist only in proofs. A position is a number in each
//! state of memory, and a stream is a function that never changes.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::{BigInt, BigUint};
use stemma_core::ast::{Package, Referred, Refers, Type};
use stemma_solver::z3::ast::{Bool, Int};
use stemma_solver::z3::{FuncDecl, Model, Sort};
use stemma_solver::{Answer, Query};
use stemma_spec::checked::{
    Contract, Number, Outcome, Position, Rule, Shared, Step, Truth, Value, Waits, Within,
};

use crate::check::Options;
use crate::contract::{Contracts, Part as Expr, Scope, extent, parts, visit};
use crate::encode::{self, Encoded, Term, all};
use crate::execute::{Execution, Loops, What};
use crate::interpret::changed;
use crate::memory::{self, Cell, Cells, Content, Log, Memory, Source, Whose, about};
use crate::pointer::{Base, Pointer};
use crate::store::{Claim, Ghost};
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

/// An object of such a type in another one, or that one itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Place {
    pub offset: u64,
    pub ty: String,
    /// The one of its tasks that the function belongs to.
    pub task: Option<usize>,
}

/// All of them, for a function that belongs to the task with this name.
pub(crate) fn inside(
    package: &Package,
    ty: &Type,
    contracts: &Contracts,
    by: Option<&str>,
) -> Vec<Place> {
    let Type::Rec(name) = ty else { return vec![] };
    if let Some(is) = contracts.shared.get(name.as_str()) {
        let task = by.and_then(|by| is.tasks.iter().position(|t| t == by));
        let inner = is.inner.iter().map(|i| Place {
            offset: i.offset,
            ty: i.ty.clone(),
            task: task.and_then(|task| i.roles[task]),
        });
        return [Place { offset: 0, ty: name.clone(), task }].into_iter().chain(inner).collect();
    }
    let def = package.types.iter().find(|t| t.name == *name).expect("validated");
    let fields = def.sole_fields(package).into_iter();
    let fields = fields.filter_map(|f| Some((f.offset?, inside(package, &f.ty, contracts, by))));
    let moved = |(at, all): (u64, Vec<Place>)| {
        all.into_iter().map(move |p| Place { offset: at + p.offset, ..p })
    };
    fields.flat_map(moved).collect()
}

/// Whether a rule counts for a function that belongs to this task. One about
/// what a task owns is only relied on and kept by its own functions.
pub(crate) fn counts(
    package: &Package,
    contracts: &Contracts,
    contract: &Contract,
    rule: &Rule,
    by: Option<&str>,
) -> bool {
    let Some(Within { param, offset, ty, owner: Some(owner) }) = &rule.within else { return true };
    let p = contract.params[*param].refers.as_ref().expect("the rule is about an object");
    let mut places = inside(package, &p.ty, contracts, by).into_iter();
    let place = places.find(|p| (p.offset, &p.ty) == (*offset, ty));
    place.is_some_and(|p| p.task == Some(*owner))
}

/// The same for what a function leaves behind. A function that belongs to no
/// task makes an object that is not in use yet, so all rules have to hold.
pub(crate) fn stays(
    package: &Package,
    contracts: &Contracts,
    contract: &Contract,
    rule: &Rule,
    by: Option<&str>,
) -> bool {
    by.is_none() || counts(package, contracts, contract, rule, by)
}

/// The fields of a type, down to those that are no objects, with all arrays.
fn leaves(package: &Package, ty: &Type, at: u64, all: &mut Vec<(u64, u64)>) {
    let Type::Rec(name) = ty else {
        all.push((at, ty.size(package).unwrap_or(0)));
        return;
    };
    let def = package.types.iter().find(|t| t.name == *name).expect("validated");
    for f in &def.fields {
        match f.offset {
            Some(offset) => leaves(package, &f.ty, at + offset, all),
            None => all.push((at, ty.size(package).unwrap_or(0))),
        }
    }
}

/// Whether a condition about the object `Param(0)` looks at these bytes of it.
fn touches(t: &Truth, from: u64, to: u64, package: &Package) -> bool {
    let mut found = false;
    let mut see = |at: u64, size: u64| found |= at < to && from < at.saturating_add(size);
    visit(Expr::Truth(t), &mut |part| match part {
        Expr::Value(Value::Load(l)) if l.pointer == Value::Param(0) => {
            see(l.offset, l.ty.size(package).unwrap_or(1));
        }
        Expr::Number(Number::Position(c)) if c.of.pointer == Value::Param(0) => {
            see(c.of.offset, 1);
        }
        Expr::Truth(Truth::Holds(h)) if h.of.pointer == Value::Param(0) => see(h.of.offset, 1),
        _ => {}
    });
    found
}

/// What a contract claims about wake-ups.
pub(crate) fn claims(contract: &Contract) -> Vec<Arc<Waits>> {
    let mut all: Vec<Arc<Waits>> = vec![];
    for case in &contract.cases {
        let Outcome::Such(t) = &case.outcome else { continue };
        visit(Expr::Truth(t), &mut |part| {
            if let Expr::Truth(Truth::Waits(w)) = part
                && !all.contains(w)
            {
                all.push(w.clone());
            }
        });
    }
    all
}

/// Whether a call may be followed into the code though there is a contract.
pub(crate) fn may_be_followed(package: &Package, contracts: &Contracts, c: &Contract) -> bool {
    let ruled = |ty: &str| {
        let about = |(outer, is): (&&str, &&Shared)| {
            let rules = contracts.objects.get(outer).copied().unwrap_or_default();
            let mut inner = is.inner.iter().filter(|i| i.ty == ty);
            inner.any(|i| {
                let to = i.offset + Type::Rec(ty.into()).size(package).unwrap_or(0);
                rules
                    .iter()
                    .any(|r| at_any_time(r, outer) && touches(&r.truth, i.offset, to, package))
            })
        };
        contracts.shared.iter().any(about)
    };
    let refers = c.params.iter().filter_map(|p| p.refers.as_ref());
    let mut places = refers.flat_map(|r| inside(package, &r.ty, contracts, None));
    !claims(c).is_empty() || places.any(|p| ruled(&p.ty))
}

/// Whether a rule of a type is about its objects themselves, and holds at every
/// moment.
pub(crate) fn at_any_time(r: &Rule, ty: &str) -> bool {
    r.within.as_ref().is_some_and(|w| w.offset == 0 && w.ty == ty && w.owner.is_none())
}

/// Where a claim about wake-ups is noted among the positions.
const CLAIMS: usize = usize::MAX;
/// The function has set the flag.
const SET: usize = 0;
/// After that, the condition was false.
const WAITS: usize = 1;
/// The flag was not set or the condition was false, and the function has not
/// made it true since.
const NOBODY: usize = 2;

/// What is noted while a function runs, for a claim that its contract makes.
pub(crate) struct Watch {
    is: Arc<Waits>,
    /// The object that the flag is in, and the one that the condition is about.
    flag: usize,
    about: Option<usize>,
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
    /// The bytes that only this task uses, from the start of the object.
    pub own: Vec<(u64, u64)>,
}

/// Who has done something since.
#[derive(Clone, Copy)]
pub(crate) enum Who<'w> {
    /// All tasks but the one that runs the function.
    Others,
    Anyone,
    /// Only this one.
    Just(usize),
    /// The others, and here only these fields were changed.
    Around(&'w BTreeSet<u64>),
    /// The same for a loop that loses no byte that is at its place in the ring.
    Keeping(&'w BTreeSet<u64>),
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
        task: Option<usize>,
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
        let own = Self::owned(is, task, &Type::Rec(common.ty.clone()), symbols.package);
        Ok(Tracked { common, region, pointer, size, is, keeps, ring, task, rests: vec![], own })
    }

    /// Bytes between two such fields that belong to no field count too.
    fn owned(is: &Shared, task: Option<usize>, ty: &Type, package: &Package) -> Vec<(u64, u64)> {
        let mut own: Vec<(u64, u64)> = vec![];
        let mine = is.owns.iter().filter(|o| Some(o.task) == task);
        let mut mine: Vec<(u64, u64)> = mine.map(|o| (o.offset, o.size)).collect();
        if mine.is_empty() {
            return own;
        }
        mine.sort_unstable();
        let mut fields = vec![];
        leaves(package, ty, 0, &mut fields);
        for (at, size) in mine {
            if let Some((from, n)) = own.last_mut()
                && !fields.iter().any(|(a, m)| *a < at && *from + *n < a + m)
            {
                *n = at + size - *from;
                continue;
            }
            own.push((at, size));
        }
        own
    }

    /// Whether only this task uses these bytes of the object.
    fn is_own(&self, at: u64, bytes: u64) -> bool {
        self.own.iter().any(|(from, n)| *from <= at && at + bytes <= from + n)
    }

    /// Whether these bytes of the object belong to one inside of it, which says
    /// itself who uses them.
    fn is_inner(&self, at: u64, bytes: u64, package: &Package) -> bool {
        self.inner(package).any(|(from, size)| from <= at && at + bytes <= from + size)
    }

    /// From where to where a use is no concern of this object: the bytes that
    /// only this task uses, and the objects inside. What lies side by side is one
    /// range, since each of its bytes is one or the other.
    fn safe(&self, package: &Package) -> Vec<(u64, u64)> {
        let mut all: Vec<_> = self.own.iter().copied().chain(self.inner(package)).collect();
        all.sort_unstable();
        let mut joined: Vec<(u64, u64)> = vec![];
        for (from, size) in all {
            match joined.last_mut() {
                Some((_, end)) if from <= *end => *end = (*end).max(from + size),
                _ => joined.push((from, from + size)),
            }
        }
        joined
    }

    /// Where the shared objects inside of this one are, and their sizes.
    fn inner(&self, package: &Package) -> impl Iterator<Item = (u64, u64)> {
        let size = |ty: &String| Type::Rec(ty.clone()).size(package).unwrap_or(0);
        self.is.inner.iter().map(move |i| (i.offset, size(&i.ty)))
    }

    /// Whether another one is inside of this object.
    fn contains(&self, other: &Tracked) -> bool {
        let far = self.common.offset.distance(&other.common.offset);
        !Rc::ptr_eq(&self.common, &other.common)
            && Rc::ptr_eq(&self.region, &other.region)
            && other.size <= self.size
            && far.is_some_and(|far| far + other.size <= self.size.into())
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
            task: self.task,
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
        let owns = self.is.owns.iter().filter(|o| Some(o.task) != self.task);
        let mut places = others
            .map(|s| (s.offset, s.ty.size(package).unwrap_or(u64::MAX)))
            .chain(owns.map(|o| (o.offset, o.size)));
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
        let by = self.contracts.task(contract);
        for (p, arg) in contract.params.iter().zip(args) {
            let Some(Refers { ty, what: Referred::Object }) = &p.refers else { continue };
            for place in inside(symbols.package, ty, self.contracts, by) {
                let pointer = arg.pointer().add(&nat(place.offset), symbols);
                let Base::Given(region) = &pointer.ways[0].base else { continue };
                let common = symbols.common(&pointer, &place.ty)?;
                let both = (common, region.clone());
                let mut one =
                    Tracked::new(symbols, self.contracts, both, place.task, self.options)?;
                let about = About::new(symbols, &one.pointer);
                let rests = one.is.positions.iter().map(|p| Ok(about.position(p, memory)?.0));
                one.rests = rests.collect::<Encoded<_>>()?;
                for index in 0..one.is.positions.len() {
                    memory.counts.insert((one.common.id, index), one.common.first(index));
                }
                self.tracked.push(one.into());
            }
        }
        self.by = by.map(String::from);
        self.watch(contract, args, memory)?;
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
        let ty = t.common.ty.as_str();
        for r in self.contracts.objects.get(ty).copied().unwrap_or_default() {
            if !at_any_time(r, ty) {
                continue;
            }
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
            Who::Others | Who::Just(_) => false,
            Who::Anyone => true,
            Who::Around(fields) | Who::Keeping(fields) => fields.contains(&step.offset),
        };
        let acts = |step: &Step| match who {
            Who::Just(task) => step.task == task,
            _ => Some(step.task) != t.task || own(step),
        };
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
            && !matches!(who, Who::Just(_))
            && (t.task != Some(writer)
                || match who {
                    Who::Others | Who::Just(_) => false,
                    Who::Anyone => true,
                    Who::Around(fields) | Who::Keeping(fields) => fields.contains(&RING),
                })
        {
            let foreign = t.task != Some(writer);
            let keeps = match foreign {
                // Nobody writes over a byte that only this task can take out.
                true if t.takes() => Some((self.still_held(t, &before, memory)?, true)),
                true => None,
                // Every function that adds bytes is proved to keep those that
                // are there already. In the middle of one, this need not be so,
                // unless it was found out.
                false if matches!(who, Who::Anyone | Who::Keeping(_)) => {
                    Some((self.keeping(t, &before, memory)?, false))
                }
                false => None,
            };
            self.other_bytes(t, foreign, keeps, &before, memory)?;
        }
        self.congruent(t, when, memory)?;
        self.rely(t, when, memory)?;
        // What is said about it by the objects around it holds all the time too.
        for outer in self.tracked.clone().iter().filter(|o| o.contains(t)) {
            self.rely(outer, when, memory)?;
        }
        Ok(())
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
                // Writes to other objects would be looked through for each byte.
                let log = about(&region, &(offset.value.clone(), size.clone()), &before.log);
                let old = Source { region, offset, log };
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
        let found = self.tracked.iter().filter_map(|t| Some((t.clone(), t.place(pointer, bytes)?)));
        // The innermost one.
        let found = found.min_by_key(|(t, _)| t.size);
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
        self.look(&t, memory)?;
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
        for outer in self.tracked.clone().iter() {
            if outer.common.id != t.common.id && !outer.contains(t) {
                continue;
            }
            let about = About::new(symbols, &outer.pointer);
            let ty = outer.common.ty.clone();
            let rules = self.contracts.objects.get(ty.as_str()).copied().unwrap_or_default();
            for (rule, r) in rules.iter().enumerate().filter(|(_, r)| at_any_time(r, &ty)) {
                let from = outer.common.offset.distance(&t.common.offset).expect("inside of it");
                let from = u64::try_from(from).expect("small");
                if !touches(&r.truth, from, from + t.size, symbols.package)
                    && outer.common.id != t.common.id
                {
                    continue;
                }
                let holds = about.truth(&r.truth, memory, memory)?;
                self.oblige(when, &holds, What::Stays { ty: ty.clone(), rule }, here);
            }
        }
        self.has_done((t, at, bytes), before, memory)?;
        self.look(t, memory)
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
                        Some(at) if t.is_own(at, bytes) || t.is_inner(at, bytes, package) => true,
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
                    let mut fine = vec![
                        way.when.not(),
                        count.le(0),
                        region.id.eq(&t.region.id).not(),
                        end.le(from),
                        (from + count).le(start),
                    ];
                    // An element of an array that only this task uses, or a part of
                    // an object inside, which says itself who uses it.
                    fine.extend(t.safe(package).into_iter().map(|(at, end)| {
                        let (first, end) = (start + Int::from_u64(at), start + Int::from_u64(end));
                        Bool::and(&[first.le(from), (from + count).le(&end)])
                    }));
                    each.push(Bool::or(&fine));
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
    /// is said of any one of them. `None` if it adds none, or if all that changed
    /// some is known to have lost none.
    pub(crate) fn loses(
        &self,
        t: &Tracked,
        before: &Memory,
        after: &Memory,
    ) -> Encoded<Option<Bool>> {
        let Some((_, _, writer)) = t.ring else { return Ok(None) };
        if t.task != Some(writer) {
            return Ok(None);
        }
        let (place, size) = self.ring_of(t, before)?.expect("it has one");
        let mut next = &after.log;
        let mut changed = false;
        while let Some(write) = next {
            next = &write.earlier;
            // The memory of a ring is no part of the objects around it either.
            let inside = |o: &Rc<Tracked>| {
                let far = o.common.offset.distance(&write.offset);
                (o.common.id == t.common.id || o.contains(t))
                    && Rc::ptr_eq(&write.region, &o.region)
                    && far.zip(write.bytes()).is_some_and(|(far, n)| far + n <= o.size.into())
            };
            let in_object = || self.tracked.iter().any(inside);
            // A step that loses nothing itself needs no question. A byte belongs
            // to one place for good, and what a step may not lose is only given up
            // when the ring starts later. So several of them lose nothing either.
            let keeps = || write.keeps_ring(&t.common);
            let beside = || {
                place.pointer().ways.iter().all(|way| match &way.base {
                    Base::Given(region) => {
                        write.is_clear_of(region, &(way.offset.value.clone(), size.clone()))
                    }
                    _ => true,
                })
            };
            changed |= !write.whose.foreign && !in_object() && !keeps() && !beside();
        }
        if !changed {
            return Ok(None);
        }
        let symbols = self.symbols;
        let part = self.keeping(t, before, after)?;
        let any = Int::fresh_const("held");
        let own = part.of.byte(&part.index(&any, &size), symbols);
        let mut lost = vec![];
        for way in &place.pointer().ways {
            let Base::Given(region) = &way.base else { continue };
            let at = &way.offset.value + &any;
            // One of the bytes in the ring, so writes to other objects do not matter.
            let these = (way.offset.value.clone(), size.clone());
            let held = |log: &Log| {
                let log = &about(region, &these, log);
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

    /// Those that are inside of so many bytes, or around them, each with where it
    /// starts, counted from there.
    pub(crate) fn within(
        &self,
        pointer: &Pointer,
        size: u64,
    ) -> Encoded<Vec<(Rc<Tracked<'a>>, i64)>> {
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
                if far < size.into() {
                    found.push((t.clone(), i64::try_from(far).expect("small")));
                } else if back < t.size.into() {
                    found.push((t.clone(), -i64::try_from(back).expect("small")));
                }
            }
        }
        found.sort_by_key(|(_, at)| *at);
        Ok(found)
    }

    /// Which of so many bytes change like any other memory when the function
    /// changes them: those outside of such objects, and those that its task owns.
    pub(crate) fn ordinary(&self, found: &[(Rc<Tracked<'a>>, i64)], size: u64) -> Vec<(u64, u64)> {
        let size = i64::try_from(size).expect("small");
        let mut all = vec![];
        let mut done = 0;
        for (t, at) in found {
            let end = at + i64::try_from(t.size).expect("small");
            if *at > done {
                all.push((done, at - done));
            }
            done = done.max(end);
            for (from, n) in &t.own {
                let from = at + i64::try_from(*from).expect("small");
                let end = from + i64::try_from(*n).expect("small");
                let (from, end) = (from.max(0), end.min(size));
                if from < end {
                    all.push((from, end - from));
                }
            }
        }
        if done < size {
            all.push((done, size - done));
        }
        all.sort_unstable();
        all.into_iter().map(|(at, n)| (at as u64, n as u64)).collect()
    }

    /// The fields of an object that several tasks change and that are among so
    /// many bytes, from where they start in the object.
    pub(crate) fn steps_in(&self, t: &Tracked, at: i64, size: u64) -> BTreeSet<u64> {
        let inside = |s: &&Step| {
            let from = at + i64::try_from(s.offset).expect("small");
            let bytes = s.ty.size(self.symbols.package).unwrap_or(0);
            from >= 0 && from as u64 + bytes <= size
        };
        t.is.steps.iter().filter(inside).map(|s| s.offset).collect()
    }

    /// What a call left in the fields of an object, for examples.
    pub(crate) fn same_fields(
        &self,
        t: &Tracked,
        (at, size): (i64, u64),
        contents: &Rc<Region>,
        after: &Memory,
    ) -> Encoded<()> {
        let symbols = self.symbols;
        let mut there = Pointer::to(Base::Given(contents.clone()));
        there.ways[0].offset = contents.start.clone();
        for part in parts(symbols.package, &Type::Rec(t.common.ty.clone())) {
            let ty = stored(&part.ty);
            let from = at + i64::try_from(part.offset).expect("small");
            if ty == Type::Ptr
                || from < 0
                || from as u64 + part.size > size
                || t.is_own(part.offset, part.size)
                || t.is_inner(part.offset, part.size, symbols.package)
            {
                continue;
            }
            let here = t.pointer.add(&nat(part.offset), symbols);
            let there = there.add(&nat(from as u64), symbols);
            let new = after.load(&here, &ty, symbols)?.value;
            let known = Memory::default().load(&there, &ty, symbols)?.value;
            symbols.learn(known.equals(&new));
        }
        Ok(())
    }

    /// The objects that others use too among what a call is given, and the task
    /// of the callee that this function is.
    pub(crate) fn given_to(
        &self,
        contract: &'a Contract,
        args: &[Term],
    ) -> Encoded<(Vec<usize>, Option<&'a str>)> {
        let (found, fits) = self.fitting(contract, args)?;
        if fits.is_empty() && !contract.by.is_empty() {
            let (tasks, by) = match &contract.by[..] {
                [one] => ("task", format!("`{one}`")),
                all => ("tasks", format!("`{}`", all.join("` and `"))),
            };
            return Err(format!(
                "a call of {}, which only the {tasks} {by} may call",
                contract.function
            ));
        }
        Ok((found, fits.first().copied()))
    }

    /// Whether this function is a task that a contract is for.
    pub(crate) fn may_act(&self, contract: &'a Contract, args: &[Term]) -> Encoded<bool> {
        Ok(contract.by.is_empty() || !self.fitting(contract, args)?.1.is_empty())
    }

    /// The same objects, and every task of the callee that this function can be.
    fn fitting(
        &self,
        contract: &'a Contract,
        args: &[Term],
    ) -> Encoded<(Vec<usize>, Vec<&'a str>)> {
        let mut found = vec![];
        let mut fits: Vec<&'a str> = contract.by.iter().map(String::as_str).collect();
        for (p, arg) in contract.params.iter().zip(args) {
            let Some(Refers { ty, what: Referred::Object }) = &p.refers else { continue };
            for place in inside(self.symbols.package, ty, self.contracts, None) {
                let at = arg.pointer().add(&nat(place.offset), self.symbols);
                if !matches!(&at.ways[..], [way] if matches!(way.base, Base::Given(_))) {
                    let reason = "a call with an object that several tasks use, but that is not \
                                  what the function was given";
                    return Err(reason.into());
                }
                let id = self.symbols.common(&at, &place.ty)?.id;
                let own = self.tracked.iter().find(|t| t.common.id == id).and_then(|t| t.task);
                fits.retain(|by| {
                    let places = inside(self.symbols.package, ty, self.contracts, Some(by));
                    let same = |p: &&Place| (p.offset, &p.ty) == (place.offset, &place.ty);
                    places.iter().find(same).is_some_and(|p| p.task == own)
                });
                found.push(id);
            }
        }
        Ok((found, fits))
    }

    /// Whether a call has to be followed into the code though there is a
    /// contract: what is promised about wake-ups is about moments that only the
    /// code shows, and so are rules of the objects around one that is changed,
    /// unless nothing that the task may do there can break them.
    pub(crate) fn follows(&self, contract: &'a Contract, args: &[Term]) -> Encoded<bool> {
        if contract.assumed.is_some() || self.tracked.is_empty() {
            return Ok(false);
        }
        if !claims(contract).is_empty() {
            return Ok(true);
        }
        let (given, fits) = self.fitting(contract, args)?;
        // A function that changes nothing may be of use to another task as well,
        // if an object around knows more than the contract does.
        if fits.is_empty() && !contract.by.is_empty() && contract.changes.is_empty() {
            let mut these = self.tracked.iter().filter(|t| given.contains(&t.common.id));
            return Ok(these.any(|t| {
                let mut around = self.tracked.iter().filter(|o| o.contains(t));
                around.any(|outer| !self.rules_about(outer, t).is_empty())
            }));
        }
        let scope = Scope::new(self.symbols, args);
        for (place, ty) in changed(contract) {
            let size = ty.size(self.symbols.package).ok_or("a change without a size")?;
            let place = scope.value(&place)?;
            for (t, at) in self.within(place.pointer(), size)? {
                if self.steps_in(&t, at, size).is_empty() {
                    continue;
                }
                let around = self.tracked.iter().filter(|o| o.contains(&t));
                for outer in around.filter(|o| !given.contains(&o.common.id)) {
                    if self.may_break(outer, &t)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// What the type of an object says at every moment about another one in it.
    fn rules_about(&self, outer: &Tracked, t: &Tracked) -> Vec<&'a Rule> {
        let package = self.symbols.package;
        let far = outer.common.offset.distance(&t.common.offset).expect("it is inside");
        let far = u64::try_from(far).expect("small");
        let ty = outer.common.ty.as_str();
        let rules = self.contracts.objects.get(ty).copied().unwrap_or_default();
        let about = |r: &&Rule| at_any_time(r, ty) && touches(&r.truth, far, far + t.size, package);
        rules.iter().filter(about).collect()
    }

    /// Whether the task that runs the function could break a rule of the object
    /// around another one by what it is allowed to do there.
    fn may_break(&self, outer: &Tracked<'a>, t: &Tracked<'a>) -> Encoded<bool> {
        let package = self.symbols.package;
        let far = outer.common.offset.distance(&t.common.offset).expect("it is inside");
        let far = u64::try_from(far).expect("small");
        let ty = outer.common.ty.as_str();
        let rules = self.rules_about(outer, t);
        let (Some(task), false) = (t.task, rules.is_empty()) else { return Ok(!rules.is_empty()) };
        let key = (ty.to_string(), far, task);
        if let Some(known) = self.breaks.borrow().get(&key) {
            return Ok(*known);
        }
        let symbols = &Symbols::new(package, true);
        let whole = Type::Rec(ty.into());
        let (room, align) = extent(package, &whole)?;
        let filled = parts(package, &whole).iter().map(|p| (p.offset, p.size)).collect();
        let known = Known { room, align, filled, ..Known::default() };
        let region = symbols.region_of("object", known);
        let mut object = Pointer::to(Base::Given(region.clone()));
        object.ways[0].offset = region.start.clone();
        let mut run = Execution::new(symbols, self.contracts, self.options, Loops::Cut);
        let mut memory = Memory::default();
        let common = symbols.common(&object.add(&nat(far), symbols), &t.common.ty)?;
        let both = (common, region);
        let inner = Tracked::new(symbols, self.contracts, both, Some(task), self.options)?;
        for index in 0..inner.is.positions.len() {
            memory.counts.insert((inner.common.id, index), inner.common.first(index));
        }
        let always = Bool::from_bool(true);
        run.congruent(&inner, &always, &memory)?;
        run.rely(&inner, &always, &memory)?;
        let about = About::new(symbols, &object);
        for r in &rules {
            run.facts.push(about.truth(&r.truth, &memory, &memory)?);
        }
        run.others(&inner, Who::Just(task), &always, &mut memory)?;
        let stay = rules.iter().map(|r| about.truth(&r.truth, &memory, &memory));
        let wrong = all(&stay.collect::<Encoded<Vec<_>>>()?).not();
        let facts = symbols.facts();
        let query = Query::new(facts.iter().chain(&run.facts).chain([&wrong]));
        let breaks = !matches!(query.ask(self.options.limits), Answer::Unsatisfiable);
        self.breaks.borrow_mut().insert(key, breaks);
        Ok(breaks)
    }

    /// The same for a run.
    pub(crate) fn not_yet(&self) -> Vec<Claim> {
        let place = |id| self.tracked.iter().position(|t| t.common.id == id).expect("tracked");
        let claim = |w: &Watch| Claim {
            is: w.is.clone(),
            flag: place(w.flag),
            about: w.about.map(place),
            set: false,
            waits: false,
            nobody: false,
        };
        self.watched.iter().map(claim).collect()
    }

    /// Prepares what the contract claims about wake-ups.
    fn watch(&mut self, contract: &Contract, args: &[Term], memory: &mut Memory) -> Encoded<()> {
        let symbols = self.symbols;
        for is in claims(contract) {
            let mut objects = BTreeSet::new();
            let mut bad = None;
            let scope = Scope::new(symbols, args).in_memory(memory, memory);
            let mut see = |pointer: &Value, offset: u64, size: u64| {
                let Ok(at) = scope.value(pointer) else {
                    bad = Some("a condition about something behind a pointer");
                    return;
                };
                let at = at.pointer().add(&nat(offset), symbols);
                let found = self.tracked.iter().filter_map(|t| Some((t, t.place(&at, size)?)));
                match found.min_by_key(|(t, _)| t.size) {
                    None => bad = Some("a condition about an object that not several tasks use"),
                    Some((t, at))
                        if t.is
                            .owns
                            .iter()
                            .any(|o| o.offset < at + size && at < o.offset + o.size) =>
                    {
                        bad = Some("a condition about what only one task uses");
                    }
                    Some((t, at)) => {
                        let steps = t.is.steps.iter();
                        let mut places =
                            steps.map(|s| (s.offset, s.ty.size(symbols.package).unwrap_or(0)));
                        if places.any(|(from, n)| from < at + size && at < from + n) {
                            objects.insert(t.common.id);
                        }
                    }
                }
            };
            let size = |ty: &Type| ty.size(symbols.package).unwrap_or(1);
            visit(Expr::Truth(&is.condition), &mut |part| match part {
                Expr::Value(Value::Load(l)) => see(&l.pointer, l.offset, size(&l.ty)),
                Expr::Number(Number::Position(c)) => {
                    // The code keeps it in what the object shares.
                    let of = (c.of.pointer.clone(), c.of.offset);
                    visit(Expr::Number(&c.is.rest), &mut |part| {
                        if let Expr::Value(Value::Load(l)) = part {
                            see(&of.0, of.1 + l.offset, size(&l.ty));
                        }
                    });
                }
                _ => {}
            });
            if let Some(reason) = bad {
                return Err(reason.into());
            }
            if objects.len() > 1 {
                return Err("a condition about more than one object that several tasks use".into());
            }
            let at = scope.value(&is.flag.pointer)?;
            let at = at.pointer().add(&nat(is.flag.offset), symbols);
            let bytes = size(&is.flag.ty);
            let found = self.tracked.iter().filter(|t| t.place(&at, bytes).is_some());
            let Some(flag) = found.min_by_key(|t| t.size) else {
                return Err("a flag that is not in an object that several tasks use".into());
            };
            let watch = Watch { is, flag: flag.common.id, about: objects.first().copied() };
            let n = CLAIMS - self.watched.len();
            for what in [SET, WAITS, NOBODY] {
                memory.counts.insert((n, what), Int::from_i64(0));
            }
            symbols.claimed.borrow_mut().push(watch.is.clone());
            self.watched.push(watch);
        }
        self.args = args.to_vec();
        Ok(())
    }

    /// Whether the flag is set in this state, and the condition holds.
    fn state_of(&self, w: &Watch, memory: &Memory) -> Encoded<(Bool, Bool)> {
        let scope = Scope::new(self.symbols, &self.args).in_memory(memory, memory);
        let flag = match scope.value(&Value::Load(w.is.flag.clone().into()))? {
            Term::Nat(n) => n.value.eq(0).not(),
            _ => return Err("a flag that is no whole number".into()),
        };
        Ok((flag, scope.truth(&w.is.condition)?))
    }

    /// Notes what is true at a moment at which this object is known as it is.
    fn look(&self, t: &Tracked, memory: &mut Memory) -> Encoded<()> {
        for (n, w) in self.watched.iter().enumerate() {
            let (flag, condition) = self.state_of(w, memory)?;
            let mut false_now = vec![];
            if w.about.is_none_or(|id| id == t.common.id) {
                let set = noted(memory, n, SET);
                note(memory, n, WAITS, |old| any(&[old.clone(), both(set, condition.not())]));
                false_now.push(condition.not());
            }
            if w.flag == t.common.id {
                false_now.push(flag.not());
            }
            note(memory, n, NOBODY, |old| {
                false_now.push(old.clone());
                any(&false_now)
            });
        }
        Ok(())
    }

    /// Notes what an operation of the function has changed.
    fn has_done(
        &self,
        (t, at, bytes): (&Tracked, u64, u64),
        before: &Memory,
        memory: &mut Memory,
    ) -> Encoded<()> {
        for (n, w) in self.watched.iter().enumerate() {
            let (_, old) = self.state_of(w, before)?;
            let (flag, new) = self.state_of(w, memory)?;
            if w.flag == t.common.id {
                let scope = Scope::new(self.symbols, &self.args).in_memory(memory, memory);
                let place = scope.value(&w.is.flag.pointer)?;
                let place = place.pointer().add(&nat(w.is.flag.offset), self.symbols);
                let size = w.is.flag.ty.size(self.symbols.package).unwrap_or(0);
                if t.place(&place, size) == Some(at) && size == bytes {
                    note(memory, n, SET, |old| any(&[old.clone(), flag]));
                }
            }
            if w.about == Some(t.common.id) {
                let made = Bool::and(&[&old.not(), &new]);
                note(memory, n, NOBODY, |old| both(old.clone(), made.not()));
            }
        }
        Ok(())
    }

    /// Before a call that is not followed: what the others did up to it.
    pub(crate) fn before_call(
        &mut self,
        common: &[usize],
        when: &Bool,
        memory: &mut Memory,
    ) -> Encoded<()> {
        let watched = |t: &Tracked| {
            common.contains(&t.common.id)
                && self
                    .watched
                    .iter()
                    .any(|w| w.about == Some(t.common.id) || w.flag == t.common.id)
        };
        let these: Vec<_> = self.tracked.iter().filter(|t| watched(t)).cloned().collect();
        for t in these {
            self.others(&t, Who::Others, when, memory)?;
            self.look(&t, memory)?;
        }
        Ok(())
    }

    /// After a call that is not followed. If it has changed the object, it may
    /// have made the condition true at any moment.
    pub(crate) fn after_call(
        &self,
        t: &Tracked,
        touched: bool,
        memory: &mut Memory,
    ) -> Encoded<()> {
        for (n, w) in self.watched.iter().enumerate() {
            if touched && w.about == Some(t.common.id) {
                memory.counts.insert((CLAIMS - n, NOBODY), Int::from_i64(0));
            }
        }
        self.look(t, memory)
    }

    /// Where a loop starts over: it may have made any condition true.
    pub(crate) fn starts_over(&self, memory: &mut Memory) {
        for n in 0..self.watched.len() {
            memory.counts.insert((CLAIMS - n, NOBODY), Int::from_i64(0));
        }
    }
}

fn noted(memory: &Memory, n: usize, what: usize) -> Bool {
    let known = memory.counts.get(&(CLAIMS - n, what));
    known.map_or(Bool::from_bool(false), |n| match n.as_i64() {
        Some(n) => Bool::from_bool(n == 1),
        None => n.eq(1),
    })
}

fn note(memory: &mut Memory, n: usize, what: usize, new: impl FnOnce(&Bool) -> Bool) {
    let new = new(&noted(memory, n, what));
    let (one, zero) = (Int::from_i64(1), Int::from_i64(0));
    let new = match new.as_bool() {
        Some(true) => one,
        Some(false) => zero,
        None => new.ite(&one, &zero),
    };
    memory.counts.insert((CLAIMS - n, what), new);
}

/// Without what is known already.
fn any(these: &[Bool]) -> Bool {
    let open: Vec<Bool> = these.iter().filter(|b| !memory::never(b)).cloned().collect();
    match open.iter().any(memory::certain) {
        true => Bool::from_bool(true),
        false => encode::any(&open),
    }
}

fn both(a: Bool, b: Bool) -> Bool {
    match (a.as_bool(), b.as_bool()) {
        (Some(false), _) | (_, Some(false)) => Bool::from_bool(false),
        (Some(true), _) => b,
        (_, Some(true)) => a,
        _ => Bool::and(&[a, b]),
    }
}

impl Scope<'_> {
    /// Whether a function did what is claimed about a wake-up. What is not known
    /// is left open.
    pub(crate) fn has_noted(&self, w: &Waits) -> Bool {
        let claimed = self.symbols.claimed.borrow();
        match claimed.iter().position(|c| **c == *w) {
            Some(n) if self.after.counts.contains_key(&(CLAIMS - n, SET)) => {
                noted(self.after, n, if w.nobody { NOBODY } else { WAITS })
            }
            _ => Bool::fresh_const("wake"),
        }
    }
}
