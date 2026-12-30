//! Memory: what the program makes itself, such as local variables whose address
//! is used, and what it was given.
//!
//! The first is at known places, so what is in it is kept piece by piece. The
//! second may be anywhere, and two pointers may lead to the same place, so all
//! writes to it are kept in a log, and a load looks through it for the last one
//! that hits.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use num_bigint::BigUint;
use stemma_core::ast::{ByteOrder, Type};
use stemma_solver::z3::ast::{Ast, Bool, Int};

use crate::encode::{Encoded, Term, all};
use crate::pointer::{Base, Pointer, Way, aligned, within};
use crate::shared::{Common, Part};
use crate::symbols::{Region, Symbols};
use crate::whole::{Nat, int};

#[derive(Debug, Clone, Default)]
pub struct Memory {
    /// By number.
    pub own: BTreeMap<usize, Own>,
    pub log: Log,
    /// The positions of objects that several tasks use, by the number of the
    /// object and of the position.
    pub counts: BTreeMap<(usize, usize), Int>,
}

#[derive(Debug, Clone)]
pub struct Own {
    pub size: u64,
    pub align: u64,
    pub live: Bool,
    pub cells: Cells,
}

/// By offset. They do not overlap. Nothing was written between them.
pub type Cells = BTreeMap<u64, Cell>;

#[derive(Debug, Clone, PartialEq)]
pub struct Cell {
    pub bytes: u64,
    pub content: Content,
    /// If not, then whatever the content says, there is nothing there.
    pub written: Bool,
}

#[derive(Debug, Clone)]
pub enum Content {
    Value(Type, Term),
    /// The same byte everywhere.
    Filled(Nat),
    /// What was at another place at some time.
    Kept(Source),
    /// One or the other, starting so many bytes after their start.
    Either(Bool, Rc<Cells>, Rc<Cells>, u64),
}

impl Content {
    fn zeros() -> Content {
        Content::Filled(Nat::constant(8, &BigUint::ZERO))
    }
}

#[derive(Debug, Clone)]
pub struct Source {
    pub region: Rc<Region>,
    pub offset: Nat,
    pub log: Log,
}

/// The writes to memory that the function was given, the last one first.
pub type Log = Option<Rc<Write>>;

#[derive(Debug)]
pub struct Write {
    pub earlier: Log,
    /// Otherwise nothing was written.
    pub when: Bool,
    pub region: Rc<Region>,
    pub offset: Nat,
    pub cell: Cell,
    /// If this is no write, but a moment when other tasks may have run.
    others: Option<Rc<Others>>,
    /// How many bytes there are, if that is not constant. The cell then has no
    /// end.
    count: Option<Int>,
    /// Bytes that these are all among: from where, and how many.
    among: Option<(Int, Int)>,
    pub whose: Whose,
    /// One way of what it writes is what was there already.
    as_before: bool,
    /// How many there are, with this one.
    length: usize,
    /// The same one for the same write after others.
    origin: Rc<()>,
}

/// What a write has to do with objects that several tasks use.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Whose {
    /// It is to this one, or its ring, and follows its rules.
    pub common: Option<usize>,
    /// The function did not do it.
    pub foreign: bool,
}

impl Write {
    /// The same write after others.
    fn after(&self, earlier: Log, when: Bool) -> Log {
        let length = 1 + earlier.as_ref().map_or(0, |w| w.length);
        Some(Rc::new(Write {
            earlier,
            when,
            region: self.region.clone(),
            offset: self.offset.clone(),
            cell: self.cell.clone(),
            others: self.others.clone(),
            count: self.count.clone(),
            among: self.among.clone(),
            whose: self.whose,
            as_before: self.as_before,
            length,
            origin: self.origin.clone(),
        }))
    }

    /// How many bytes are written.
    pub fn size(&self) -> Int {
        self.count.clone().unwrap_or_else(|| Int::from_u64(self.cell.bytes))
    }

    /// The same if it is constant.
    pub fn bytes(&self) -> Option<u64> {
        self.count.is_none().then_some(self.cell.bytes)
    }

    /// Whether it has surely nothing to do with these bytes of a region.
    pub(crate) fn is_clear_of(&self, region: &Region, bytes: &(Int, Int)) -> bool {
        let object = self.count.is_none()
            && self.region.is_in_object(&self.offset, self.cell.bytes)
            && region.is_outside(&bytes.0, &bytes.1, &self.region);
        let range = |among| region.is_parted(bytes, &self.region, among);
        object || self.among.as_ref().is_some_and(range)
    }

    /// When it is to none of so many bytes from a place, if that only depends on
    /// how many there are.
    fn when_beside(&self, region: &Region, (from, count): (&Int, &Int)) -> Option<Bool> {
        let constant = |n: Int| n.simplify().as_i64();
        if std::ptr::eq(&*self.region, region) {
            let bytes = i64::try_from(self.bytes()?).ok()?;
            let far = constant(&self.offset.value - from)?;
            return match far {
                0.. => Some(count.le(Int::from_i64(far))),
                _ => (far.checked_add(bytes)? <= 0).then(yes),
            };
        }
        // Another object, so what is inside of this one is no part of it.
        let at = constant(from - &region.start.value).and_then(|at| u64::try_from(at).ok())?;
        let left = region.room.checked_sub(at)?;
        let object = self.count.is_none()
            && region.is_apart(&self.region)
            && self.region.is_in_object(&self.offset, self.cell.bytes);
        let range = |(from, size): &(Int, Int)| self.region.is_outside(from, size, region);
        let apart = object || self.among.as_ref().is_some_and(range);
        apart.then(|| count.le(Int::from_u64(left)))
    }

    /// If what it writes is what was there already under a condition: that, and
    /// what it writes otherwise. The log before it is then only gone through
    /// once. With each such write in it, it would else be twice as often.
    ///
    /// This stays so when the log is written anew without the writes that some
    /// bytes have nothing to do with, or together with another one, since those
    /// are not there when this one is.
    fn or_as_before(&self) -> Option<(&Bool, &Cell)> {
        match &self.cell.content {
            Content::Either(same, _, new, 0) if self.as_before => Some((same, new.get(&0)?)),
            _ => None,
        }
    }

    /// Whether this stands for new bytes in the ring of an object, and those that
    /// were at their places before are known to be there still.
    pub fn keeps_ring(&self, of: &Rc<Common>) -> bool {
        let Content::Either(_, _, new, 0) = &self.cell.content else { return false };
        let Some(Content::Kept(new)) = new.get(&0).map(|c| &c.content) else { return false };
        new.region.carried.get().is_some_and(|c| Rc::ptr_eq(&c.part.of, of))
    }

    /// Whether this stands for whatever other tasks did. They can have changed
    /// all memory that the function was given, but they end no object's life,
    /// and what had a value still has one.
    pub fn is_by_others(&self) -> bool {
        self.others.is_some()
    }
}

/// What is in the regions after other tasks have run.
#[derive(Debug, Default)]
struct Others(RefCell<Vec<(Rc<Region>, Rc<Region>)>>);

impl Others {
    /// What stands for the new contents of a region.
    fn contents(&self, region: &Rc<Region>, symbols: &Symbols) -> Rc<Region> {
        let mut known = self.0.borrow_mut();
        if let Some((_, new)) = known.iter().find(|(old, _)| Rc::ptr_eq(old, region)) {
            return new.clone();
        }
        let new = symbols.contents("shared", 0, vec![]);
        known.push((region.clone(), new.clone()));
        new
    }
}

/// Whether these are the same writes under the same conditions. Some may have
/// been left out of both, each time anew.
pub fn same_log(a: &Log, b: &Log) -> bool {
    let (mut a, mut b) = (a, b);
    loop {
        match (a, b) {
            (None, None) => return true,
            (Some(x), Some(y)) if Rc::ptr_eq(x, y) => return true,
            (Some(x), Some(y))
                if x.length == y.length && Rc::ptr_eq(&x.origin, &y.origin) && x.when == y.when =>
            {
                (a, b) = (&x.earlier, &y.earlier);
            }
            _ => return false,
        }
    }
}

/// When both amount to the same writes to these bytes in the same order: all of
/// this has to hold. Where branches have met, each write only happened on one of
/// them, and many are to something else. `None` if this is never so, or not easy
/// to say.
pub(crate) fn when_same(
    region: &Region,
    bytes: (&Int, &Int),
    (a, b): (&Log, &Log),
) -> Option<Vec<Bool>> {
    let has = |log: Option<&Rc<Write>>, write: &Write| {
        let mut all = std::iter::successors(log, |w| w.earlier.as_ref());
        all.any(|w| Rc::ptr_eq(&w.origin, &write.origin))
    };
    let mut needs = vec![];
    let mut only_one = |write: &Write| {
        let never = (!certain(&write.when)).then(|| write.when.not());
        let ways: Vec<Bool> = never.into_iter().chain(write.when_beside(region, bytes)).collect();
        if !ways.iter().any(certain) {
            needs.push(Bool::or(&ways));
        }
        !ways.is_empty()
    };
    let mut alike = vec![];
    let (mut a, mut b) = (a.as_ref(), b.as_ref());
    loop {
        let from_a = match (a, b) {
            (None, None) => break,
            (Some(x), Some(y)) if Rc::ptr_eq(x, y) => break,
            (Some(x), Some(y)) if Rc::ptr_eq(&x.origin, &y.origin) => {
                if x.when != y.when {
                    alike.push(x.when.eq(&y.when));
                }
                (a, b) = (x.earlier.as_ref(), y.earlier.as_ref());
                continue;
            }
            // If both have both in another order, this asks for more than it has
            // to, which only makes it say less.
            (Some(x), _) => b.is_none() || !has(b, x),
            (None, Some(_)) => false,
        };
        let one = if from_a { &mut a } else { &mut b };
        let write = one.expect("one of them is left");
        if !only_one(write) {
            return None;
        }
        *one = write.earlier.as_ref();
    }
    needs.extend(alike);
    Some(needs)
}

impl PartialEq for Source {
    fn eq(&self, other: &Source) -> bool {
        Rc::ptr_eq(&self.region, &other.region)
            && self.offset == other.offset
            && same_log(&self.log, &other.log)
    }
}

impl PartialEq for Content {
    fn eq(&self, other: &Content) -> bool {
        match (self, other) {
            (Content::Value(s, a), Content::Value(t, b)) => s == t && a == b,
            (Content::Filled(a), Content::Filled(b)) => a == b,
            (Content::Kept(a), Content::Kept(b)) => a == b,
            (Content::Either(c, a, b, m), Content::Either(d, x, y, n)) => {
                c == d && m == n && a == x && b == y
            }
            _ => false,
        }
    }
}

/// What a load finds.
#[derive(Clone)]
pub struct Found {
    pub value: Term,
    pub written: Bool,
    /// The value is arbitrary wherever nothing was written.
    pub open: bool,
    /// When the value does not say what is really there, because it was stored
    /// as something else. A number is arbitrary then.
    pub strange: Bool,
}

/// The bytes that a value takes.
pub fn size_of(ty: &Type, symbols: &Symbols) -> Encoded<u64> {
    match ty {
        Type::Bv(_) | Type::Ptr => {
            Ok(ty.size(symbols.package).ok_or("a value of part of a byte")?)
        }
        _ => Err(format!("a value of type {ty} in memory")),
    }
}

fn known(n: &Nat, what: &str) -> Encoded<u64> {
    let known = n.known.as_ref().and_then(|n| u64::try_from(n).ok());
    known.ok_or_else(|| format!("{what} that is not constant"))
}

fn place(way: &Way) -> Encoded<u64> {
    known(&way.offset, "a place in a local variable")
}

pub fn certain(b: &Bool) -> bool {
    b.as_bool() == Some(true)
}

pub fn never(b: &Bool) -> bool {
    b.as_bool() == Some(false)
}

fn yes() -> Bool {
    Bool::from_bool(true)
}

fn no() -> Bool {
    Bool::from_bool(false)
}

fn both(a: &Bool, b: &Bool) -> Bool {
    match () {
        _ if certain(a) || never(b) => b.clone(),
        _ if certain(b) || never(a) || a == b => a.clone(),
        _ => Bool::and(&[a, b]),
    }
}

fn pick(condition: &Bool, x: &Bool, y: &Bool) -> Bool {
    match () {
        _ if x == y || certain(condition) => x.clone(),
        _ if never(condition) => y.clone(),
        _ if never(y) => both(condition, x),
        _ => condition.ite(x, y),
    }
}

/// What a byte counts that has so many lower ones.
fn weight(lower: u64) -> Int {
    int(&(BigUint::from(1u8) << (8 * lower)).into())
}

impl Found {
    /// This where the condition holds, and `other` elsewhere.
    fn choose(self, condition: &Bool, other: Found) -> Found {
        if certain(condition) {
            return self;
        }
        Found {
            value: self.value.choose(condition, &other.value),
            written: pick(condition, &self.written, &other.written),
            open: self.open && other.open,
            strange: pick(condition, &self.strange, &other.strange),
        }
    }

    /// Where nothing was written. The value is always the same one, so that sums
    /// over it are too, and must not be used.
    fn nothing(ty: &Type) -> Encoded<Found> {
        let value = match ty {
            Type::Ptr => Term::Ptr(Pointer::to(Base::Null)),
            Type::Bv(width) => Term::Nat(Nat::constant(*width, &BigUint::ZERO)),
            _ => return Err(format!("a value of type {ty} in memory")),
        };
        Ok(Found { value, written: no(), open: false, strange: no() })
    }

    fn odd(ty: &Type, symbols: &Symbols) -> Encoded<Found> {
        symbols.approximate.set(true);
        let written = Bool::fresh_const("written");
        let value = Term::fresh("anything", ty, symbols)?;
        Ok(Found { value, written, open: true, strange: yes() })
    }
}

/// Up to so many bytes are looked at one by one.
const SMALL: u64 = 16;

/// How far into something a place is.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Skip {
    Constant(u64),
    Some(Int),
}

impl Skip {
    fn add(&self, n: u64) -> Skip {
        match self {
            _ if n == 0 => self.clone(),
            Skip::Constant(m) => Skip::Constant(m + n),
            Skip::Some(m) => Skip::Some(m + Int::from_u64(n)),
        }
    }

    fn value(&self) -> Int {
        match self {
            Skip::Constant(n) => Int::from_u64(*n),
            Skip::Some(n) => n.clone(),
        }
    }

    fn after(&self, offset: &Nat) -> Nat {
        match self {
            Skip::Constant(n) => offset.plus(&BigUint::from(*n)),
            // Written in the same way each time, so that nothing is asked twice.
            Skip::Some(n) => Nat::new(64, (&offset.value + n).simplify()),
        }
    }
}

pub(crate) fn overlapping(cells: &Cells, start: u64, bytes: u64) -> Vec<(u64, &Cell)> {
    let near = cells.range(..start.saturating_add(bytes));
    near.filter(|(at, cell)| *at + cell.bytes > start).map(|(at, cell)| (*at, cell)).collect()
}

impl Cell {
    pub fn value(ty: &Type, bytes: u64, value: Term) -> Cell {
        Cell { bytes, content: Content::Value(ty.clone(), value), written: yes() }
    }

    pub fn kept(bytes: u64, region: Rc<Region>, offset: Nat, log: Log) -> Cell {
        let content = Content::Kept(Source { region, offset, log });
        Cell { bytes, content, written: yes() }
    }

    /// Only these bytes of it. `None` if it is one value.
    fn part(&self, skip: u64, bytes: u64) -> Option<Cell> {
        if (skip, bytes) == (0, self.bytes) {
            return Some(self.clone());
        }
        let content = match &self.content {
            Content::Value(..) => return None,
            Content::Filled(b) => Content::Filled(b.clone()),
            Content::Kept(s) => {
                let offset = s.offset.plus(&BigUint::from(skip));
                Content::Kept(Source { offset, ..s.clone() })
            }
            Content::Either(c, a, b, n) => {
                Content::Either(c.clone(), a.clone(), b.clone(), n + skip)
            }
        };
        Some(Cell { bytes, content, written: self.written.clone() })
    }

    /// The value of this type so many bytes after its start.
    fn load(&self, skip: &Skip, ty: &Type, symbols: &Symbols) -> Encoded<Found> {
        let bytes = size_of(ty, symbols)?;
        let found = match (&self.content, skip) {
            (Content::Value(t, value), Skip::Constant(0)) if t == ty => {
                Found { value: value.clone(), written: yes(), open: false, strange: no() }
            }
            (Content::Value(Type::Bv(_), Term::Nat(n)), _) if bytes == 1 => {
                let mut byte = Int::from_i64(0);
                for i in (0..self.bytes).rev() {
                    let lower = match symbols.package.header.byte_order {
                        ByteOrder::Little => i,
                        ByteOrder::Big => self.bytes - 1 - i,
                    };
                    let this = (&n.value / weight(lower)).modulo(weight(1));
                    byte = match skip {
                        Skip::Constant(at) if *at == i => this,
                        Skip::Constant(_) => byte,
                        Skip::Some(at) => at.eq(Int::from_u64(i)).ite(&this, &byte),
                    };
                }
                let value = Term::Nat(Nat::new(8, byte));
                Found { value, written: yes(), open: false, strange: no() }
            }
            (Content::Value(..), _) => Found::odd(ty, symbols)?,
            (Content::Filled(byte), _) => match ty {
                Type::Bv(_) if bytes == 1 => {
                    let value = Term::Nat(byte.clone());
                    Found { value, written: yes(), open: false, strange: no() }
                }
                Type::Bv(width) => {
                    let value = match &byte.known {
                        Some(n) => {
                            let ones = (0..bytes).map(|i| BigUint::from(1u8) << (8 * i));
                            Nat::constant(*width, &(n * ones.sum::<BigUint>()))
                        }
                        None => {
                            let each = (0..bytes).map(|i| &byte.value * weight(i));
                            Nat::new(*width, each.reduce(|a, b| a + b).expect("one byte"))
                        }
                    };
                    Found { value: Term::Nat(value), written: yes(), open: false, strange: no() }
                }
                // As languages have it: no other bytes are known to be a pointer.
                _ if byte.known == Some(BigUint::ZERO) => {
                    let value = Term::Ptr(Pointer::to(Base::Null));
                    Found { value, written: yes(), open: false, strange: no() }
                }
                _ => Found::odd(ty, symbols)?,
            },
            (Content::Kept(s), _) => given(&s.region, &skip.after(&s.offset), ty, &s.log, symbols)?,
            (Content::Either(c, a, b, n), _) => {
                let skip = skip.add(*n);
                let look = || {
                    let (a, b) = (search(a, &skip, ty, symbols)?, search(b, &skip, ty, symbols)?);
                    Ok(a.choose(c, b))
                };
                let what = Asked::Value(if let Type::Bv(width) = ty { *width } else { 0 });
                symbols.seen.loads.once((c, a, b), &skip, what, symbols, look)?
            }
        };
        let open = found.open && certain(&self.written);
        Ok(Found { written: both(&self.written, &found.written), open, ..found })
    }

    /// Whether so many bytes, that many after its start, have been written.
    fn written(&self, skip: &Skip, count: &Int, symbols: &Symbols) -> Bool {
        if let (Skip::Some(at), Some(1)) = (skip, count.as_u64())
            && self.bytes <= SMALL
            && matches!(self.content, Content::Kept(_) | Content::Either(..))
        {
            // One by one, so that this only ever asks about the same few places.
            let each = |i| (i, self.written(&Skip::Constant(i), count, symbols));
            let each: Vec<(u64, Bool)> = (0..self.bytes).map(each).collect();
            if each.iter().all(|(_, b)| b == &each[0].1) {
                return each[0].1.clone();
            }
            let here = |(i, b): &(u64, Bool)| both(&at.eq(Int::from_u64(*i)), b);
            return Bool::or(&each.iter().map(here).collect::<Vec<_>>());
        }
        let there = match &self.content {
            Content::Value(..) | Content::Filled(_) => yes(),
            Content::Kept(s) => written(&s.region, &skip.after(&s.offset), count, &s.log, symbols),
            Content::Either(c, a, b, n) => {
                let skip = skip.add(*n);
                let written = |cells| cells_written(cells, &skip, count, symbols);
                let look = || Ok(pick(c, &written(a), &written(b)));
                let what = Asked::Written(count.clone());
                let found = symbols.seen.written.once((c, a, b), &skip, what, symbols, look);
                found.expect("always known")
            }
        };
        both(&self.written, &there)
    }
}

/// What was found in contents that are one thing or the other. After a few
/// branches the same ones are part of many others, and to look through them each
/// time would take twice as long after every branch.
#[derive(Default)]
pub(crate) struct Seen {
    loads: Known<Found>,
    written: Known<Bool>,
}

struct Known<T>(RefCell<HashMap<Key, Kept<T>>>);

/// Both sides, what was found in them, and what was learned then.
type Kept<T> = (Rc<Cells>, Rc<Cells>, T, usize);

/// The condition, both sides, what was asked about which place, and for which
/// place's sake, since what is learned on the way may only count there. The sides
/// are kept, so that nothing else is ever at their addresses.
type Key = (Bool, *const Cells, *const Cells, Skip, Asked, Option<Int>);

#[derive(PartialEq, Eq, Hash)]
enum Asked {
    /// A number so wide, or a pointer if that is 0.
    Value(u32),
    /// Whether so many bytes have been written.
    Written(Int),
}

impl<T> Default for Known<T> {
    fn default() -> Self {
        Known(RefCell::default())
    }
}

impl<T: Clone> Known<T> {
    fn once(
        &self,
        (when, a, b): (&Bool, &Rc<Cells>, &Rc<Cells>),
        skip: &Skip,
        what: Asked,
        symbols: &Symbols,
        look: impl FnOnce() -> Encoded<T>,
    ) -> Encoded<T> {
        let key = (when.clone(), Rc::as_ptr(a), Rc::as_ptr(b), skip.clone(), what, symbols.doubt());
        if let Some((.., found, matter)) = self.0.borrow().get(&key) {
            symbols.learn_again(*matter);
            return Ok(found.clone());
        }
        symbols.learn_about(|matter| {
            let found = look()?;
            self.0.borrow_mut().insert(key, (a.clone(), b.clone(), found.clone(), matter));
            Ok(found)
        })
    }
}

/// A value among cells.
fn search(cells: &Cells, at: &Skip, ty: &Type, symbols: &Symbols) -> Encoded<Found> {
    let bytes = size_of(ty, symbols)?;
    let size = Int::from_u64(bytes);
    match at {
        Skip::Constant(at) => match overlapping(cells, *at, bytes)[..] {
            [] => Found::nothing(ty),
            [(start, cell)] if start <= *at && at + bytes <= start + cell.bytes => {
                cell.load(&Skip::Constant(at - start), ty, symbols)
            }
            // Some of these bytes were never written.
            _ if never(&cells_written(cells, &Skip::Constant(*at), &size, symbols)) => {
                Found::nothing(ty)
            }
            _ => Found::odd(ty, symbols),
        },
        Skip::Some(at) if bytes == 1 && cells.len() <= 64 => {
            let mut found = Found::nothing(ty)?;
            for (start, cell) in cells {
                let skip = at - Int::from_u64(*start);
                let here = Bool::and(&[skip.ge(0), skip.lt(Int::from_u64(cell.bytes))]);
                found = cell.load(&Skip::Some(skip), ty, symbols)?.choose(&here, found);
            }
            Ok(found)
        }
        Skip::Some(_) => Found::odd(ty, symbols),
    }
}

/// Whether bytes among cells have been written.
fn cells_written(cells: &Cells, from: &Skip, count: &Int, symbols: &Symbols) -> Bool {
    if let (Skip::Constant(at), Some(count)) = (from, count.as_u64()) {
        let found = overlapping(cells, *at, count);
        let end = at.saturating_add(count);
        let part = |(start, c): &(u64, &Cell)| (*start.max(at), (start + c.bytes).min(end));
        let covered: u64 = found.iter().map(part).map(|(a, b)| b - a).sum();
        if covered < count {
            return no();
        }
        let each = found.iter().map(|(start, c)| {
            let (first, last) = part(&(*start, c));
            c.written(&Skip::Constant(first - start), &Int::from_u64(last - first), symbols)
        });
        let each: Vec<Bool> = each.filter(|b| !certain(b)).collect();
        return if each.iter().any(never) { no() } else { all(&each) };
    }
    if let (Skip::Some(at), Some(1)) = (from, count.as_u64()) {
        let each = cells.iter().map(|(start, cell)| {
            let far = (at - Int::from_u64(*start)).simplify();
            let here = Bool::and(&[far.ge(0), far.lt(Int::from_u64(cell.bytes))]);
            both(&here, &cell.written(&Skip::Some(far), count, symbols))
        });
        let each: Vec<Bool> = each.filter(|b| !never(b)).collect();
        return Bool::or(&each);
    }
    // Every byte is either not one of these, or in a cell and written there.
    let (from, end) = (from.value(), from.value() + count);
    let mut each = vec![];
    let mut done = Int::from_i64(0);
    for (start, cell) in cells {
        let (first, last) = (Int::from_u64(*start), Int::from_u64(start + cell.bytes));
        each.push(between(&done, &first, &from, &end).not());
        let (a, b) = (largest(&first, &from), smallest(&last, &end));
        let these = cell.written(&Skip::Some(&a - &first), &(&b - &a), symbols);
        if !certain(&these) {
            each.push(Bool::or(&[&a.ge(&b), &these]));
        }
        done = last;
    }
    each.push(end.le(&done));
    each.push(from.ge(0));
    Bool::or(&[&count.le(0), &all(&each)])
}

/// Whether two ranges have a place in common.
fn between(a: &Int, b: &Int, c: &Int, d: &Int) -> Bool {
    largest(a, c).lt(smallest(b, d))
}

fn largest(a: &Int, b: &Int) -> Int {
    a.ge(b).ite(a, b)
}

fn smallest(a: &Int, b: &Int) -> Int {
    a.le(b).ite(a, b)
}

/// How a place in given memory is related to a write.
enum Relation {
    /// It is all inside of it, if it is the same region.
    Inside(u64),
    /// No byte is.
    Apart,
    Open,
}

fn relation(write: &Write, region: &Region, offset: &Nat, count: u64) -> Relation {
    if region.is_apart(&write.region)
        && region.is_in_object(offset, count)
        && write.region.is_in_object(&write.offset, write.cell.bytes)
    {
        return Relation::Apart;
    }
    if write.count.is_some() {
        let apart = write.among.as_ref().is_some_and(|(from, size)| {
            region.is_in_object(offset, count) && write.region.is_outside(from, size, region)
        });
        return if apart { Relation::Apart } else { Relation::Open };
    }
    // They are both inside of their regions, so nothing wraps around.
    let Some(far) = write.offset.distance(offset) else { return Relation::Open };
    let around = (BigUint::from(1u8) << 64) - &far;
    if &far + count <= BigUint::from(write.cell.bytes) {
        Relation::Inside(u64::try_from(far).expect("less than the write"))
    } else if far >= BigUint::from(write.cell.bytes) && around >= BigUint::from(count) {
        Relation::Apart
    } else {
        Relation::Open
    }
}

/// When a write is to the region.
fn hits(write: &Write, region: &Region) -> Bool {
    // Constants stay, whatever other tasks do.
    if region.is_constant() && write.whose.foreign {
        return no();
    }
    match std::ptr::eq(&*write.region, region) {
        true => write.when.clone(),
        false => both(&write.when, &region.id.eq(&write.region.id)),
    }
}

/// What of a log matters for these bytes. What is copied keeps its log, so with
/// all of it the logs inside of logs would double with every copy.
fn touching(region: &Region, offset: &Nat, count: u64, log: &Log) -> Log {
    let mut writes = vec![];
    // The log from the last write on that is left out.
    let mut kept = log;
    let mut from = 0;
    let mut next = log;
    while let Some(write) = next {
        next = &write.earlier;
        if write.is_by_others() {
            writes.push(write);
            continue;
        }
        let hit = hits(write, region);
        match relation(write, region, offset, count) {
            Relation::Apart => (kept, from) = (next, writes.len()),
            _ if never(&hit) => (kept, from) = (next, writes.len()),
            Relation::Inside(_) if certain(&hit) => {
                // Nothing that was there before is left.
                writes.push(write);
                (kept, from) = (&None, writes.len());
                break;
            }
            _ => writes.push(write),
        }
    }
    // Whatever nothing is missing from stays the same log.
    writes[..from]
        .iter()
        .rev()
        .fold(kept.clone(), |earlier, write| write.after(earlier, write.when.clone()))
}

/// The writes in a log that may have to do with these bytes.
fn relevant(region: &Region, bytes: &(Int, Int), log: &Log) -> Vec<(*const (), Bool)> {
    let all = std::iter::successors(log.as_ref(), |w| w.earlier.as_ref());
    let these = all.filter(|w| !w.is_clear_of(region, bytes));
    these.map(|w| (Rc::as_ptr(&w.origin), w.when.clone())).collect()
}

/// The same for bytes whose number is not constant, going by what is known to
/// be separate from them.
pub(crate) fn about(region: &Region, bytes: &(Int, Int), log: &Log) -> Log {
    let mut writes = vec![];
    let mut kept = log;
    let mut from = 0;
    let mut next = log;
    while let Some(write) = next {
        next = &write.earlier;
        if write.is_clear_of(region, bytes) {
            (kept, from) = (next, writes.len());
        } else {
            writes.push(write);
        }
    }
    writes[..from]
        .iter()
        .rev()
        .fold(kept.clone(), |earlier, write| write.after(earlier, write.when.clone()))
}

/// A value in memory that the function was given.
fn given(
    region: &Rc<Region>,
    offset: &Nat,
    ty: &Type,
    log: &Log,
    symbols: &Symbols,
) -> Encoded<Found> {
    let count = size_of(ty, symbols)?;
    let bytes = Int::from_u64(count);
    let mut later: Vec<(Bool, Found)> = vec![];
    let mut next = log;
    let mut found = loop {
        let Some(write) = next else { break original(region, offset, ty, symbols)? };
        next = &write.earlier;
        if let Some(others) = &write.others {
            if region.is_constant() {
                continue;
            }
            symbols.shared.set(true);
            let new = others.contents(region, symbols);
            let written = written(region, offset, &bytes, &write.earlier, symbols);
            let there = Found { written, ..original(&new, offset, ty, symbols)? };
            if certain(&write.when) {
                let before = given(region, offset, ty, &write.earlier, symbols)?;
                if let (Term::Nat(old), Term::Nat(new)) = (&before.value, &there.value) {
                    symbols.learn(symbols.quiet.implies(old.value.eq(&new.value)));
                }
                break there;
            }
            later.push((write.when.clone(), there));
            continue;
        }
        let hit = hits(write, region);
        match relation(write, region, offset, count) {
            _ if never(&hit) => {}
            Relation::Apart => {}
            Relation::Inside(skip) => {
                let value = write.cell.load(&Skip::Constant(skip), ty, symbols)?;
                if certain(&hit) {
                    break value;
                }
                later.push((hit, value));
            }
            Relation::Open => {
                let far = &offset.value - &write.offset.value;
                let size = write.size();
                if count == 1
                    && let Some((unless, new)) = write.or_as_before()
                {
                    let value = new.load(&Skip::Some(far.clone()), ty, symbols)?;
                    let inside = Bool::and(&[&unless.not(), &far.ge(0), &far.lt(&size)]);
                    later.push((both(&hit, &inside), value));
                    continue;
                }
                let whole = matches!(&write.cell.content, Content::Value(t, _) if t == ty);
                let (inside, skip) = match whole {
                    true => (far.eq(Int::from_i64(0)), Skip::Constant(0)),
                    false => {
                        let inside = [far.ge(0), (&far + &bytes).le(&size)];
                        (Bool::and(&inside), Skip::Some(far.clone()))
                    }
                };
                let value = write.cell.load(&skip, ty, symbols)?;
                later.push((both(&hit, &inside), value));
                if count > 1 {
                    let touches = [far.lt(&size), (&far + &bytes).gt(0), inside.not()];
                    later.push((both(&hit, &Bool::and(&touches)), Found::odd(ty, symbols)?));
                }
            }
        }
    };
    for (hit, value) in later.into_iter().rev() {
        found = value.choose(&hit, found);
    }
    Ok(found)
}

/// A value in given memory that nothing was written to.
fn original(region: &Region, offset: &Nat, ty: &Type, symbols: &Symbols) -> Encoded<Found> {
    let count = size_of(ty, symbols)?;
    let written = written(region, offset, &Int::from_u64(count), &None, symbols);
    let value = match ty {
        Type::Ptr => Term::Ptr(symbols.pointer(region, &offset.value)),
        Type::Bv(width) if let Some(bytes) = symbols.constant(region, offset, count) => {
            let value = match symbols.package.header.byte_order {
                ByteOrder::Little => BigUint::from_bytes_le(bytes),
                ByteOrder::Big => BigUint::from_bytes_be(bytes),
            };
            Term::Nat(Nat::constant(*width, &value))
        }
        Type::Bv(width) => {
            let each = (0..count).map(|i| {
                let lower = match symbols.package.header.byte_order {
                    ByteOrder::Little => i,
                    ByteOrder::Big => count - 1 - i,
                };
                let byte = symbols.byte(region, &offset.further(i));
                if lower == 0 { byte } else { byte * weight(lower) }
            });
            let value = each.reduce(|a, b| a + b).expect("at least one byte");
            Term::Nat(Nat::new(*width, symbols.named(region, value, *width)))
        }
        _ => unreachable!("it has a size"),
    };
    Ok(Found { value, written, open: true, strange: no() })
}

/// Whether bytes of given memory have been written.
fn written(region: &Region, from: &Nat, count: &Int, log: &Log, symbols: &Symbols) -> Bool {
    let known = count.as_u64();
    if known == Some(0) {
        return yes();
    }
    // Writes that these bytes have nothing to do with are left out.
    let mut log = log;
    while let Some(write) = log {
        if write.is_by_others() {
            log = &write.earlier;
            continue;
        }
        if write.count.is_none()
            && region.is_outside(&from.value, count, &write.region)
            && write.region.is_in_object(&write.offset, write.cell.bytes)
        {
            log = &write.earlier;
            continue;
        }
        let Some(most) = symbols.most(count) else { break };
        let hit = hits(write, region);
        match relation(write, region, from, most) {
            Relation::Apart => {}
            Relation::Inside(skip)
                if certain(&hit)
                    && let Some(count) = known =>
            {
                let skip = Skip::Constant(skip);
                return write.cell.written(&skip, &Int::from_u64(count), symbols);
            }
            _ if never(&hit) => {}
            _ => break,
        }
        log = &write.earlier;
    }
    // What was copied there as a whole is as written as what it was copied from.
    if known.is_none()
        && let Some(write) = log
        && write.cell.bytes > SMALL
        && matches!(write.cell.content, Content::Kept(_))
        && let Relation::Inside(skip) = relation(write, region, from, 1)
    {
        let hit = hits(write, region);
        let inside = count.le(Int::from_u64(write.cell.bytes - skip));
        let copied = write.cell.written(&Skip::Constant(skip), count, symbols);
        // Of more bytes than were copied, nothing is said.
        symbols.approximate.set(true);
        let copied = inside.ite(&copied, &Bool::fresh_const("written"));
        return match certain(&hit) {
            true => copied,
            false => pick(&hit, &copied, &written(region, from, count, &write.earlier, symbols)),
        };
    }
    if let Some(claimed) = symbols.claimed(region, &from.value, count, log) {
        return claimed;
    }
    // At an unknown place in an object, writes to all other memory would have to
    // be looked through too.
    let few = |count| count <= 16 || count <= 64 && region.is_in_object(from, count);
    match known {
        Some(count) if log.is_none() && region.is_filled(from, count) => yes(),
        Some(count) if few(count) => {
            let each = (0..count).map(|i| byte_written(region, from, i, log, symbols));
            let each: Vec<Bool> = each.filter(|b| !certain(b)).collect();
            all(&each)
        }
        _ => {
            // With fewer writes in it, more claims are the same one.
            let bytes = (from.value.clone(), count.clone());
            let log = about(region, &bytes, log);
            let log = match symbols.most(count) {
                Some(most) => touching(region, from, most, &log),
                None => log,
            };
            symbols.all_written(region, &from.value, count, &log)
        }
    }
}

/// The same for the byte that is so much further.
fn byte_written(region: &Region, from: &Nat, by: u64, log: &Log, symbols: &Symbols) -> Bool {
    let place = from.plus(&by.into());
    let at = from.further(by);
    let mut later = vec![];
    let mut next = log;
    let first = loop {
        let Some(write) = next else {
            break if region.is_filled(&place, 1) { yes() } else { symbols.written(region, &at) };
        };
        next = &write.earlier;
        if write.is_by_others() {
            continue;
        }
        let hit = hits(write, region);
        let one = Int::from_i64(1);
        match relation(write, region, &place, 1) {
            _ if never(&hit) => {}
            Relation::Apart => {}
            Relation::Inside(skip) => {
                let written = write.cell.written(&Skip::Constant(skip), &one, symbols);
                if certain(&hit) {
                    break written;
                }
                later.push((hit, written));
            }
            Relation::Open => {
                let far = &at - &write.offset.value;
                let inside = Bool::and(&[&far.ge(0), &far.lt(write.size())]);
                later.push((
                    both(&hit, &inside),
                    write.cell.written(&Skip::Some(far), &one, symbols),
                ));
            }
        }
    };
    later.into_iter().rev().fold(first, |rest, (hit, written)| pick(&hit, &written, &rest))
}

/// The same for one byte anywhere.
pub fn written_at(region: &Region, at: &Int, log: &Log, symbols: &Symbols) -> Bool {
    let chosen = |rest: Bool, (hit, written): (Bool, Bool)| pick(&hit, &written, &rest);
    let mut later: Vec<(Bool, Bool)> = vec![];
    let mut next = log;
    while let Some(write) = next {
        next = &write.earlier;
        if write.is_by_others() {
            continue;
        }
        let hit = hits(write, region);
        if never(&hit) {
            continue;
        }
        let one = Int::from_i64(1);
        // Mostly a constant, and then there is no need to ask where it is.
        let far = (at - &write.offset.value).simplify();
        if let (Some(far), None) = (far.as_i64(), &write.count) {
            let Some(far) = u64::try_from(far).ok().filter(|far| *far < write.cell.bytes) else {
                continue;
            };
            let written = write.cell.written(&Skip::Constant(far), &one, symbols);
            if certain(&hit) {
                return later.into_iter().rev().fold(written, chosen);
            }
            later.push((hit, written));
            continue;
        }
        let inside = Bool::and(&[&far.ge(0), &far.lt(write.size())]);
        let written = write.cell.written(&Skip::Some(far), &one, symbols);
        later.push((both(&hit, &inside), written));
    }
    let first = symbols.written(region, at);
    later.into_iter().rev().fold(first, chosen)
}

impl Own {
    pub fn new(size: u64, align: u64) -> Own {
        Own { size, align, live: yes(), cells: Cells::new() }
    }

    /// The same bytes in the way that given memory is kept: as what was there at
    /// first, which is nothing, and what was written to it. Only so can one read
    /// and write at a place that is not constant, such as an element of an array.
    pub(crate) fn as_given(&self, owns: Vec<usize>, symbols: &Symbols) -> Source {
        if let Some(Cell { bytes, content: Content::Kept(source), written }) = self.cells.get(&0)
            && *bytes == self.size
            && certain(written)
        {
            return source.clone();
        }
        let region = symbols.nothing(self.size, owns);
        let mut memory = Memory::default();
        for (at, cell) in &self.cells {
            memory.note(yes(), region.clone(), Nat::constant(64, &(*at).into()), cell.clone());
        }
        Source { offset: region.start.clone(), region, log: memory.log }
    }

    /// Writes to a place that is not constant.
    fn put_somewhere(
        &mut self,
        way: &Way,
        cells: &[(u64, Cell)],
        bytes: u64,
        owns: Vec<usize>,
        symbols: &Symbols,
    ) {
        let Source { region, offset: start, log } = self.as_given(owns, symbols);
        let mut memory = Memory { log, ..Memory::default() };
        let count = Int::from_u64(bytes);
        let inside = within(&way.offset, &count, &Int::from_u64(self.size));
        let when = both(&way.when, &inside);
        for (more, cell) in cells {
            let offset = sum(&start, &way.offset.plus(&(*more).into()));
            memory.note(when.clone(), region.clone(), offset, cell.clone());
        }
        self.cells = Cells::from([(0, Cell::kept(self.size, region, start, memory.log))]);
    }

    /// Puts something into it, if the condition holds.
    fn put(&mut self, at: u64, cell: Cell, when: &Bool) -> Encoded<()> {
        let there: Vec<(u64, Cell)> = overlapping(&self.cells, at, cell.bytes)
            .into_iter()
            .map(|(start, c)| (start, c.clone()))
            .collect();
        let end = at + cell.bytes;
        let mut replaced = Cells::new();
        for (start, old) in there {
            let (first, last) = (start.max(at), (start + old.bytes).min(end));
            let part = |from: u64, to: u64| {
                let part = old.part(from - start, to - from);
                part.ok_or("a write to a part of a value")
            };
            replaced.insert(first - at, part(first, last)?);
            let before = (start < first).then(|| part(start, first)).transpose()?;
            let after = (last < start + old.bytes).then(|| part(last, start + old.bytes));
            let after = after.transpose()?;
            self.cells.remove(&start);
            before.into_iter().for_each(|c| drop(self.cells.insert(start, c)));
            after.into_iter().for_each(|c| drop(self.cells.insert(last, c)));
        }
        let new = if certain(when) { cell } else { either(when, cell, replaced) };
        self.cells.insert(at, new);
        Ok(())
    }
}

/// A place in an object that starts somewhere in its region.
pub(crate) fn sum(start: &Nat, offset: &Nat) -> Nat {
    match &start.known {
        Some(n) => offset.plus(n),
        None => Nat::new(64, &start.value + &offset.value),
    }
}

/// A cell where the condition holds, and what else is at its place elsewhere.
fn either(condition: &Bool, new: Cell, old: Cells) -> Cell {
    if old.is_empty() {
        return Cell { written: both(condition, &new.written), ..new };
    }
    if let (Content::Value(s, a), Some(Cell { bytes, content: Content::Value(t, b), written })) =
        (&new.content, old.get(&0))
        && s == t
        && *bytes == new.bytes
    {
        let content = Content::Value(s.clone(), a.choose(condition, b));
        return Cell { bytes: *bytes, content, written: pick(condition, &new.written, written) };
    }
    let bytes = new.bytes;
    let new = Rc::new(Cells::from([(0, new)]));
    Cell { bytes, content: Content::Either(condition.clone(), new, old.into(), 0), written: yes() }
}

/// Bytes of a region that what is meant is among: where they start, and how many
/// there are.
pub type Within = (Rc<Region>, (Int, Int));

impl Memory {
    pub fn load(&self, pointer: &Pointer, ty: &Type, symbols: &Symbols) -> Encoded<Found> {
        self.load_after(pointer, &Skip::Constant(0), ty, symbols)
    }

    /// The byte that is so many after the first.
    pub fn byte(&self, pointer: &Pointer, place: &Int, symbols: &Symbols) -> Encoded<Int> {
        let skip = match place.as_u64() {
            Some(n) => Skip::Constant(n),
            None => Skip::Some(place.clone()),
        };
        match self.load_after(pointer, &skip, &Type::Bv(8), symbols)?.value {
            Term::Nat(n) => Ok(n.value),
            _ => unreachable!("a byte"),
        }
    }

    fn load_after(
        &self,
        pointer: &Pointer,
        skip: &Skip,
        ty: &Type,
        symbols: &Symbols,
    ) -> Encoded<Found> {
        let one = |way: &Way| match &way.base {
            Base::Null => Found::nothing(ty),
            Base::Given(region) => given(region, &skip.after(&way.offset), ty, &self.log, symbols),
            Base::Own(n) => {
                let own = &self.own[n];
                let at = match (place(way), skip) {
                    (Ok(at), skip) => skip.add(at),
                    (Err(_), _) => Skip::Some(&way.offset.value + skip.value()),
                };
                let found = match &at {
                    Skip::Some(at) if size_of(ty, symbols)? > 1 => {
                        let owns = self.own.keys().copied().collect();
                        let Source { region, offset, log } = own.as_given(owns, symbols);
                        let offset = sum(&offset, &Nat::new(64, at.clone()));
                        given(&region, &offset, ty, &log, symbols)?
                    }
                    _ => search(&own.cells, &at, ty, symbols)?,
                };
                let open = found.open && certain(&own.live);
                Ok(Found { written: both(&own.live, &found.written), open, ..found })
            }
        };
        let pointer = pointer.spread();
        let (last, others) = pointer.ways.split_last().expect("at least one");
        others.iter().try_fold(one(last)?, |rest, way| Ok(one(way)?.choose(&way.when, rest)))
    }

    /// `surely` tells of a condition that it is known to hold here.
    pub fn store(
        &mut self,
        pointer: &Pointer,
        ty: &Type,
        value: &Term,
        symbols: &Symbols,
        surely: &dyn Fn(&Bool) -> bool,
    ) -> Encoded<()> {
        let bytes = size_of(ty, symbols)?;
        let cell = Cell::value(ty, bytes, value.clone());
        self.put(pointer, &[(0, cell)], bytes, symbols, surely)
    }

    /// Writes one after the other, all inside of so many bytes.
    pub fn put(
        &mut self,
        pointer: &Pointer,
        cells: &[(u64, Cell)],
        bytes: u64,
        symbols: &Symbols,
        surely: &dyn Fn(&Bool) -> bool,
    ) -> Encoded<()> {
        if bytes == 0 {
            return Ok(());
        }
        let count = Nat::constant(64, &bytes.into());
        let there = [self.live(pointer), self.in_bounds(pointer, &count)];
        let sure = there.iter().all(|b| certain(b) || surely(b));
        let pointer = pointer.spread();
        for way in &pointer.ways {
            match &way.base {
                // Nothing is stored there.
                Base::Null => {}
                Base::Given(region) => {
                    let inside = within(&way.offset, &count.value, &region.size.value);
                    let when = match sure {
                        true => way.when.clone(),
                        false => both(&way.when, &both(&region.live, &inside)),
                    };
                    for (at, cell) in cells {
                        let offset = way.offset.plus(&(*at).into());
                        self.note(when.clone(), region.clone(), offset, cell.clone());
                    }
                }
                Base::Own(n) => {
                    let owns = self.own.keys().copied().collect();
                    let own = self.own.get_mut(n).expect("made before");
                    let Ok(at) = place(way) else {
                        own.put_somewhere(way, cells, bytes, owns, symbols);
                        continue;
                    };
                    if at.checked_add(bytes).is_none_or(|end| end > own.size) {
                        continue;
                    }
                    for (more, cell) in cells {
                        own.put(at + more, cell.clone(), &way.when)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn note(&mut self, when: Bool, region: Rc<Region>, offset: Nat, cell: Cell) {
        self.note_for(Whose::default(), when, region, offset, cell);
    }

    /// Notes a write to an object that several tasks use.
    pub fn note_for(
        &mut self,
        whose: Whose,
        when: Bool,
        region: Rc<Region>,
        offset: Nat,
        cell: Cell,
    ) {
        let earlier = self.log.take();
        let length = 1 + earlier.as_ref().map_or(0, |w| w.length);
        let (others, count, among) = (None, None, None);
        self.log = Some(Rc::new(Write {
            earlier,
            when,
            region,
            offset,
            cell,
            others,
            count,
            among,
            whose,
            as_before: false,
            length,
            origin: Rc::new(()),
        }));
    }

    /// Notes a write of so many bytes, a number that need not be constant. They
    /// are what the cell starts with, and all among those that are given last.
    pub fn note_some(
        &mut self,
        whose: Whose,
        when: Bool,
        (region, offset, count): (Rc<Region>, Nat, Int),
        cell: Cell,
        among: Option<(Int, Int)>,
    ) {
        let earlier = self.log.take();
        let length = 1 + earlier.as_ref().map_or(0, |w| w.length);
        let (others, count) = (None, Some(count));
        let old = match &cell.content {
            Content::Either(_, old, _, 0) if certain(&cell.written) => old.get(&0),
            _ => None,
        };
        let as_before = matches!(old.map(|c| &c.content), Some(Content::Kept(old))
        if Rc::ptr_eq(&old.region, &region)
            && old.offset.value == offset.value
            && (same_log(&old.log, &earlier)
                || among.as_ref().is_some_and(|bytes| {
                    relevant(&region, bytes, &old.log) == relevant(&region, bytes, &earlier)
                })));
        self.log = Some(Rc::new(Write {
            earlier,
            when,
            region,
            offset,
            cell,
            others,
            count,
            among,
            whose,
            as_before,
            length,
            origin: Rc::new(()),
        }));
    }

    /// Other tasks may have run. Nobody but the program knows its own memory.
    pub fn others_run(&mut self, symbols: &Symbols) {
        let earlier = self.log.take();
        let length = 1 + earlier.as_ref().map_or(0, |w| w.length);
        self.log = Some(Rc::new(Write {
            earlier,
            when: yes(),
            region: symbols.nothing(0, vec![]),
            offset: Nat::constant(64, &BigUint::ZERO),
            cell: Cell {
                bytes: 0,
                content: Content::Filled(Nat::constant(8, &BigUint::ZERO)),
                written: yes(),
            },
            others: Some(Rc::default()),
            count: None,
            among: None,
            whose: Whose { common: None, foreign: true },
            as_before: false,
            length,
            origin: Rc::new(()),
        }));
    }

    /// What is in so many bytes, as cells that cover all of them.
    fn pieces(&self, from: &Pointer, count: u64, symbols: &Symbols) -> Encoded<Vec<(u64, Cell)>> {
        let from = from.spread();
        let (last, others) = from.ways.split_last().expect("at least one");
        if others.is_empty() {
            return self.pieces_of(last, count, symbols);
        }
        // There is nothing at null, which is checked where a pointer is used.
        let nothing = Cell { bytes: count, content: Content::zeros(), written: no() };
        let of = |way: &Way| match &way.base {
            Base::Null => Ok(vec![(0, nothing.clone())]),
            _ => self.pieces_of(way, count, symbols),
        };
        others.iter().try_fold(of(last)?, |rest, way| {
            let these = of(way)?;
            let alike = these.len() == rest.len()
                && these.iter().zip(&rest).all(|(a, b)| (a.0, a.1.bytes) == (b.0, b.1.bytes));
            if alike {
                let each = these.into_iter().zip(rest);
                let each =
                    each.map(|((at, a), (_, b))| (at, either(&way.when, a, Cells::from([(0, b)]))));
                return Ok(each.collect());
            }
            let (a, b) = (Rc::new(Cells::from_iter(these)), Rc::new(Cells::from_iter(rest)));
            let content = Content::Either(way.when.clone(), a, b, 0);
            Ok(vec![(0, Cell { bytes: count, content, written: yes() })])
        })
    }

    fn pieces_of(&self, way: &Way, count: u64, symbols: &Symbols) -> Encoded<Vec<(u64, Cell)>> {
        match &way.base {
            Base::Null => Err("a copy from a null pointer".into()),
            Base::Given(region) => {
                let log = touching(region, &way.offset, count, &self.log);
                let cell = Cell::kept(count, region.clone(), way.offset.clone(), log);
                Ok(vec![(0, cell)])
            }
            Base::Own(n) => {
                let own = &self.own[n];
                let Ok(at) = place(way) else {
                    let owns = self.own.keys().copied().collect();
                    let Source { region, offset, log } = own.as_given(owns, symbols);
                    let offset = sum(&offset, &way.offset);
                    let log = touching(&region, &offset, count, &log);
                    return Ok(vec![(0, Cell::kept(count, region, offset, log))]);
                };
                if at.checked_add(count).is_none_or(|end| end > own.size) {
                    return Err("a copy past the end of a local variable".into());
                }
                let mut pieces = vec![];
                let mut done = at;
                let nothing = |bytes| Cell { bytes, content: Content::zeros(), written: no() };
                for (start, cell) in overlapping(&own.cells, at, count) {
                    let (first, last) = (start.max(at), (start + cell.bytes).min(at + count));
                    if done < first {
                        pieces.push((done - at, nothing(first - done)));
                    }
                    let part = cell.part(first - start, last - first);
                    pieces.push((first - at, part.ok_or("a copy of a part of a value")?));
                    done = last;
                }
                if done < at + count {
                    pieces.push((done - at, nothing(at + count - done)));
                }
                Ok(pieces)
            }
        }
    }

    pub fn copy(
        &mut self,
        to: &Pointer,
        from: &Pointer,
        count: &Nat,
        symbols: &Symbols,
        surely: &dyn Fn(&Bool) -> bool,
    ) -> Encoded<()> {
        if count.known.is_none() {
            return self.copy_some(to, (from, &[]), &count.value, symbols, surely);
        }
        let count = known(count, "a number of bytes to copy")?;
        if count == 0 {
            return Ok(());
        }
        let pieces = self.pieces(from, count, symbols)?;
        self.put(to, &pieces, count, symbols, surely)
    }

    /// The same for a number of bytes that is not constant. Those in the given
    /// regions are all among the ranges that come with them.
    pub fn copy_some(
        &mut self,
        to: &Pointer,
        (from, among): (&Pointer, &[Within]),
        count: &Int,
        symbols: &Symbols,
        surely: &dyn Fn(&Bool) -> bool,
    ) -> Encoded<()> {
        const ENDLESS: u64 = u64::MAX;
        let mut found: Option<Cell> = None;
        for way in &from.ways {
            let source = match &way.base {
                // There is nothing to copy then.
                Base::Null => continue,
                Base::Given(region) => {
                    let known = among.iter().find(|(r, _)| Rc::ptr_eq(r, region));
                    let log = known.map(|(_, bytes)| about(region, bytes, &self.log));
                    let log = log.unwrap_or_else(|| self.log.clone());
                    Source { region: region.clone(), offset: way.offset.clone(), log }
                }
                Base::Own(n) => {
                    let owns = self.own.keys().copied().collect();
                    let source = self.own[n].as_given(owns, symbols);
                    Source { offset: sum(&source.offset, &way.offset), ..source }
                }
            };
            let written = way.when.clone();
            let cell = Cell { bytes: ENDLESS, content: Content::Kept(source), written };
            found = Some(match found {
                None => cell,
                Some(other) => {
                    let one = |cell| Rc::new(Cells::from([(0, cell)]));
                    let content = Content::Either(way.when.clone(), one(cell), one(other), 0);
                    Cell { bytes: ENDLESS, content, written: yes() }
                }
            });
        }
        let nothing = Cell { bytes: ENDLESS, content: Content::zeros(), written: no() };
        let cell = found.unwrap_or(nothing);
        let size = Nat::new(64, count.clone());
        let there = [self.live(to), self.in_bounds(to, &size)];
        let sure = there.iter().all(|b| certain(b) || surely(b));
        for way in &to.ways {
            let region = match &way.base {
                Base::Null => continue,
                Base::Given(region) => region,
                Base::Own(_) => {
                    return Err("a number of bytes to copy that is not constant".into());
                }
            };
            let inside = within(&way.offset, count, &region.size.value);
            let when = match sure {
                true => way.when.clone(),
                false => both(&way.when, &both(&region.live, &inside)),
            };
            let place = (region.clone(), way.offset.clone(), count.clone());
            self.note_some(Whose::default(), when, place, cell.clone(), None);
        }
        Ok(())
    }

    /// Says whose the last write is.
    pub fn mark(&mut self, whose: Whose) {
        if let Some(last) = self.log.as_mut().and_then(Rc::get_mut) {
            last.whose = whose;
        }
    }

    /// Notes that the bytes last copied to given memory are all among these.
    pub fn all_among(&mut self, region: &Rc<Region>, from: &Int, count: &Int) {
        if let Some(last) = self.log.as_mut().and_then(Rc::get_mut)
            && last.count.is_some()
            && Rc::ptr_eq(&last.region, region)
        {
            last.among = Some((from.clone(), count.clone()));
        }
    }

    pub fn fill(
        &mut self,
        to: &Pointer,
        byte: &Nat,
        count: &Nat,
        symbols: &Symbols,
        surely: &dyn Fn(&Bool) -> bool,
    ) -> Encoded<()> {
        let bytes = known(count, "a number of bytes to fill")?;
        let cell = Cell { bytes, content: Content::Filled(byte.clone()), written: yes() };
        self.put(to, &[(0, cell)], bytes, symbols, surely)
    }

    pub fn free(&mut self, pointer: &Pointer) -> Encoded<()> {
        for way in &pointer.ways {
            let Base::Own(n) = &way.base else {
                return Err("the end of memory that the function did not make".into());
            };
            let own = self.own.get_mut(n).expect("made before");
            own.live = match certain(&way.when) {
                true => no(),
                false => Bool::and(&[&own.live, &way.when.not()]),
            };
        }
        Ok(())
    }

    pub fn live(&self, pointer: &Pointer) -> Bool {
        let one = |way: &Way| {
            Ok(match &way.base {
                Base::Null => no(),
                Base::Given(region) => region.live.clone(),
                Base::Own(n) => self.own[n].live.clone(),
            })
        };
        pointer.truth(one).expect("always known")
    }

    pub fn in_bounds(&self, pointer: &Pointer, count: &Nat) -> Bool {
        let one = |way: &Way| {
            let size = match &way.base {
                Base::Null => Int::from_i64(0),
                Base::Given(region) => {
                    let at = region.start.distance(&way.offset);
                    if let (Some(at), Some(count)) = (at, &count.known)
                        && at + count <= BigUint::from(region.room)
                    {
                        return Ok(yes());
                    }
                    region.size.value.clone()
                }
                Base::Own(n) => Int::from_u64(self.own[n].size),
            };
            Ok(within(&way.offset, &count.value, &size))
        };
        pointer.truth(one).expect("always known")
    }

    pub fn aligned(&self, pointer: &Pointer, by: &Nat, symbols: &Symbols) -> Encoded<Bool> {
        pointer.truth(|way| match &way.base {
            Base::Null => Ok(way.offset.value.modulo(&by.value).eq(Int::from_i64(0))),
            Base::Given(region) => Ok(aligned(region, &way.offset, &by.value)),
            Base::Own(n) => {
                let by = known(by, "an alignment")?;
                match (by != 0 && self.own[n].align.is_multiple_of(by), place(way)) {
                    (true, Ok(at)) => Ok(Bool::from_bool(at % by == 0)),
                    (true, Err(_)) => {
                        let by = Int::from_u64(by);
                        Ok(way.offset.value.modulo(&by).eq(Int::from_i64(0)))
                    }
                    _ if pointer.ways.len() > 1 => {
                        symbols.approximate.set(true);
                        Ok(Bool::fresh_const("aligned"))
                    }
                    _ => Err("a local variable aligned by chance".into()),
                }
            }
        })
    }

    /// Whether so many bytes from a place have all been written.
    pub fn initialized(&self, pointer: &Pointer, count: &Int, symbols: &Symbols) -> Bool {
        let one = |way: &Way| {
            Ok(match &way.base {
                Base::Null => count.le(0),
                Base::Given(region) => written(region, &way.offset, count, &self.log, symbols),
                Base::Own(n) => {
                    let from = match place(way) {
                        Ok(at) => Skip::Constant(at),
                        Err(_) => Skip::Some(way.offset.value.clone()),
                    };
                    cells_written(&self.own[n].cells, &from, count, symbols)
                }
            })
        };
        pointer.spread().truth(one).expect("always known")
    }

    /// Whether so many bytes are there and have been written.
    pub fn readable(&self, pointer: &Pointer, count: &Int, symbols: &Symbols) -> Bool {
        let size = Nat::new(64, count.clone());
        let there = [
            self.live(pointer),
            self.in_bounds(pointer, &size),
            self.initialized(pointer, count, symbols),
        ];
        let there: Vec<Bool> = there.into_iter().filter(|b| !certain(b)).collect();
        Bool::or(&[&count.le(0), &all(&there)])
    }

    /// Whether so many bytes are there, and may be written to. They need not have
    /// a value yet.
    pub fn writable(&self, pointer: &Pointer, count: &Int) -> Bool {
        let size = Nat::new(64, count.clone());
        let constant = |way: &&Way| matches!(&way.base, Base::Given(r) if r.is_constant());
        let constant = pointer.ways.iter().filter(constant).map(|way| way.when.not());
        let there = [self.live(pointer), self.in_bounds(pointer, &size)];
        let there: Vec<Bool> = there.into_iter().chain(constant).filter(|b| !certain(b)).collect();
        Bool::or(&[&count.le(0), &all(&there)])
    }

    /// Whether so many bytes are there and a part of a stream. `around` says what
    /// they are known to be among.
    pub(crate) fn has_part(
        &self,
        pointer: &Pointer,
        count: &Int,
        part: Part,
        around: &[(Int, Int, Within)],
        symbols: &Symbols,
    ) -> Bool {
        let one = |way: &Way| {
            let (region, from, log) = match &way.base {
                Base::Null => return Ok(no()),
                Base::Given(region) => (region.clone(), way.offset.clone(), &self.log),
                Base::Own(n) => {
                    let owns = self.own.keys().copied().collect();
                    let Source { region, offset, log } = self.own[n].as_given(owns, symbols);
                    let from = sum(&offset, &way.offset);
                    let part = Part { local: Some(region.clone()), ..part.clone() };
                    return Ok(symbols.all_are(&region, &from.value, count, &log, Some(part)));
                }
            };
            let bytes = (from.value.clone(), count.clone());
            let log = about(&region, &bytes, log);
            // What has nothing to do with more bytes has nothing to do with these.
            let more = around.iter().find(|(start, size, (r, _))| {
                Rc::ptr_eq(r, &region) && (start, size) == (&bytes.0, &bytes.1)
            });
            let log = more.map_or(log.clone(), |(_, _, (_, more))| about(&region, more, &log));
            Ok(symbols.all_are(&region, &from.value, count, &log, Some(part.clone())))
        };
        let there = [
            self.live(pointer),
            self.in_bounds(pointer, &Nat::new(64, count.clone())),
            pointer.truth(one).expect("always known"),
        ];
        let there: Vec<Bool> = there.into_iter().filter(|b| !certain(b)).collect();
        Bool::or(&[&count.le(0), &all(&there)])
    }

    /// The memory that the program made and that one can get to from here.
    pub fn reached(&self, pointers: Vec<Pointer>) -> Vec<usize> {
        let mut waiting = pointers;
        // Any of what was written to given memory may be found there.
        let mut next = &self.log;
        while let Some(write) = next {
            held(&write.cell.content, &mut waiting);
            next = &write.earlier;
        }
        let mut found = vec![];
        while let Some(pointer) = waiting.pop() {
            for way in &pointer.ways {
                let owns = match &way.base {
                    Base::Null => &[][..],
                    Base::Given(region) => &region.owns,
                    Base::Own(n) => std::slice::from_ref(n),
                };
                for n in owns {
                    if !found.contains(n) {
                        found.push(*n);
                        self.own[n].cells.values().for_each(|c| held(&c.content, &mut waiting));
                    }
                }
            }
        }
        found.sort_unstable();
        found
    }

    /// This memory where the condition holds, and `other` elsewhere.
    pub fn choose(self, condition: &Bool, mut other: Memory) -> Memory {
        let mut merged =
            Memory { log: chosen(condition, self.log, other.log), ..Memory::default() };
        for (one, a) in self.counts {
            let count = match other.counts.get(&one) {
                Some(b) if *b != a => condition.ite(&a, b),
                _ => a,
            };
            merged.counts.insert(one, count);
        }
        for (n, a) in self.own {
            let Some(b) = other.own.remove(&n) else {
                merged.own.insert(n, a);
                continue;
            };
            merged.own.insert(n, together(condition, a, b));
        }
        merged.own.extend(other.own);
        merged
    }
}

/// The pointers in something that was stored.
fn held(content: &Content, into: &mut Vec<Pointer>) {
    match content {
        Content::Value(_, Term::Ptr(p)) => into.push(p.clone()),
        Content::Value(..) | Content::Filled(_) => {}
        Content::Kept(s) => {
            into.push(Pointer::to(Base::Given(s.region.clone())));
            let mut next = &s.log;
            while let Some(write) = next {
                held(&write.cell.content, into);
                next = &write.earlier;
            }
        }
        Content::Either(_, a, b, _) => {
            a.values().chain(b.values()).for_each(|c| held(&c.content, into));
        }
    }
}

/// All writes of both, each under its condition, after those they share.
fn chosen(condition: &Bool, a: Log, b: Log) -> Log {
    let length = |log: &Log| log.as_ref().map_or(0, |w| w.length);
    let (mut x, mut y) = (a.clone(), b.clone());
    let (mut left, mut right) = (vec![], vec![]);
    while !same_log(&x, &y) {
        let (from, into) = match length(&x) >= length(&y) {
            true => (&mut x, &mut left),
            false => (&mut y, &mut right),
        };
        let write = from.clone().expect("the longer one");
        *from = write.earlier.clone();
        into.push(write);
    }
    let mut merged = x;
    let otherwise = condition.not();
    for (writes, side) in [(right, &otherwise), (left, condition)] {
        for w in writes.into_iter().rev() {
            let earlier = merged.take();
            merged = w.after(earlier, both(side, &w.when));
        }
    }
    merged
}

/// Where cells of the two are, with those that overlap taken together.
pub(crate) fn groups(a: &Cells, b: &Cells) -> Vec<(u64, u64)> {
    let mut waiting: Vec<(u64, u64)> =
        a.iter().chain(b).map(|(at, c)| (*at, *at + c.bytes)).collect();
    waiting.sort_unstable();
    let mut groups: Vec<(u64, u64)> = vec![];
    for (start, end) in waiting {
        match groups.last_mut() {
            Some((_, last)) if start < *last => *last = end.max(*last),
            _ => groups.push((start, end)),
        }
    }
    groups
}

fn together(condition: &Bool, a: Own, b: Own) -> Own {
    let mut cells = Cells::new();
    for (start, end) in groups(&a.cells, &b.cells) {
        let these = |own: &Own| -> Cells {
            let found = own.cells.range(start..end);
            found.map(|(at, c)| (at - start, c.clone())).collect()
        };
        let (x, y) = (these(&a), these(&b));
        if x == y {
            cells.extend(x.into_iter().map(|(at, c)| (at + start, c)));
            continue;
        }
        let bytes = end - start;
        let whole = |cells: &Cells| cells.get(&0).is_some_and(|c| c.bytes == bytes);
        let cell = match (x.len(), y.len()) {
            (1, _) if whole(&x) => either(condition, x[&0].clone(), y),
            (_, 1) if whole(&y) => either(&condition.not(), y[&0].clone(), x),
            _ => {
                let content = Content::Either(condition.clone(), x.into(), y.into(), 0);
                Cell { bytes, content, written: yes() }
            }
        };
        cells.insert(start, cell);
    }
    Own { live: pick(condition, &a.live, &b.live), cells, size: a.size, align: a.align }
}

/// A byte of given memory, going by the log.
pub fn byte_at(region: &Rc<Region>, at: &Int, log: &Log, symbols: &Symbols) -> Encoded<Int> {
    let place = Nat::new(64, at.clone());
    match given(region, &place, &Type::Bv(8), log, symbols)?.value {
        Term::Nat(n) => Ok(n.value),
        _ => unreachable!("a byte"),
    }
}
