//! Loops. For a proof, a loop is cut: what is claimed about it holds when it is
//! reached, and if it holds at the start of any one iteration, it holds at the
//! start of the next. Nothing is said about whether the loop ever ends.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::time::Duration;

use num_bigint::BigUint;
use stemma_core::Op;
use stemma_core::ast::{Expr, Package, Program, Referred, Refers, StatementKind, Type};
use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Int};
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::{Rule, Value};
use stemma_spec::resolve::local_object;

use crate::check::NEAR;
use crate::contract::{Scope, parts, valid_contents};
use crate::encode::{self, Encoded, Term};
use crate::execute::{
    Execution, Leaving, Loops, Loose, Obligation, Run, Shape, State, Unsupported, What, merge,
};
use crate::memory::{
    Cell, Cells, Content, Found, Write, certain, groups, never, overlapping, same_log,
};
use crate::pointer::{Base, Pointer, Way};
use crate::shared::{Common, RING, Who};
use crate::symbols::{Region, Symbols};
use crate::whole::Nat;

/// What was found out about a loop when it was looked at before. Using it again
/// only saves time: what is true of the loop is proved each time.
#[derive(Default, Clone)]
pub(crate) struct Learned {
    /// Guesses that turned out wrong, by number.
    wrong: HashSet<usize>,
    /// Places in the program's own memory that the loop writes to, by where they
    /// start: where they end, and what can be there.
    written: BTreeMap<(usize, u64), (u64, Vec<Layout>)>,
    /// What the pointers that change in it can point into. This is checked each
    /// time, like all the rest.
    pointers: BTreeMap<Held, Vec<Base>>,
    /// Bytes in the program's own memory that are not always 0 or 1.
    large: BTreeSet<(usize, u64)>,
    /// Bytes that it writes to in memory that the function was given.
    given: Vec<Given>,
    /// What is not always true of the memory that it writes to.
    broken: BTreeSet<Hope>,
    /// What was true of it when the loop was reached. This has to be shown
    /// again each time that it is reached.
    met: BTreeSet<Hope>,
    /// Other tasks may run in each iteration.
    shared: bool,
    /// Objects that several tasks use and that it is about, by number, with the
    /// fields that it changes itself.
    common: BTreeMap<usize, BTreeSet<u64>>,
    /// Those of them that may lose bytes in the ring that are at their places.
    losing: BTreeSet<usize>,
    /// How far pointers and numbers move in each iteration.
    paces: BTreeMap<Moving, u64>,
}

/// Bytes at a place that is the same in each iteration.
#[derive(Clone)]
struct Given {
    region: Rc<Region>,
    offset: Nat,
    bytes: u64,
}

/// What may move by the same distance in each iteration.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Moving {
    Pointer(String),
    /// A number so wide at a place in the program's own memory.
    Place(usize, u64, u32),
}

/// Something that is mostly true of memory whenever an iteration starts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Hope {
    /// These bytes of the program's own memory, so many from a place, have all
    /// been written.
    Written(usize, u64, u64),
    /// All fields of an object that the program was given have values.
    Valid(usize),
    /// An object keeps this rule of its type.
    Rule(usize, usize),
    /// This has moved by so much in each iteration before.
    Paced(Moving, u64),
    /// It has not passed another one, which stays where it is.
    Until(Moving, Moving),
    /// A field of an object that the program made for itself, at this place and
    /// so wide, has grown by at most one in each iteration before, and by one
    /// more if the variable is not 0 or false.
    Grown(usize, u64, u32, Option<String>),
    /// This position of an object that several tasks use is where it was.
    Still(usize, usize),
}

/// The objects that a program is given or makes for itself, by the variable that
/// leads there, with the name of their type.
pub(crate) fn objects<'a>(package: &Package, program: &'a Program) -> Vec<(&'a str, String)> {
    let given = program.params.iter().filter_map(|p| match &p.refers {
        Some(Refers { ty: Type::Rec(name), what: Referred::Object | Referred::Result }) => {
            Some((p.name.as_str(), name.clone()))
        }
        _ => None,
    });
    let made = program.locals.iter().filter(|v| v.ty == Type::Ptr);
    let made = made.filter_map(|v| match local_object(package, program, &v.name)? {
        Type::Rec(name) => Some((&*v.name, name)),
        _ => None,
    });
    given.chain(made).collect()
}

/// What is stored in some bytes, one after the other. An `optional` that is
/// empty at first has two of these.
type Layout = Vec<Stored>;

#[derive(Debug, Clone, PartialEq)]
struct Stored {
    /// From the start of these bytes.
    at: u64,
    bytes: u64,
    /// `None` if it can be anything.
    what: Option<Content>,
    /// Otherwise it may be that nothing was written there.
    always: bool,
}

/// The most iterations that are followed one by one for a proof.
const FEW: usize = 8;
/// The same for one in which other tasks change what it looks at.
const FEW_SHARED: usize = 2;

/// So many are tried as the end of something that moves.
const ENDS: usize = 8;

/// More of them than a readable loop has.
const LAYOUTS: usize = 8;

/// Something that holds a pointer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Held {
    Variable(String),
    /// A place in the program's own memory.
    Place(usize, u64),
}

/// More places than a pointer in a readable loop leads to.
const BASES: usize = 8;

impl Learned {
    /// The program's own memory that any of this is about.
    fn places(&self) -> impl Iterator<Item = usize> {
        let held = self.pointers.iter().flat_map(|(held, bases)| {
            let place = match held {
                Held::Place(n, _) => Some(*n),
                Held::Variable(_) => None,
            };
            place.into_iter().chain(bases.iter().filter_map(|base| match base {
                Base::Own(n) => Some(*n),
                _ => None,
            }))
        });
        let paced = self.paces.keys().filter_map(|one| match one {
            Moving::Place(n, _, _) => Some(*n),
            Moving::Pointer(_) => None,
        });
        self.written.keys().map(|(n, _)| *n).chain(held).chain(paced)
    }

    /// Notes where a pointer leads, and says whether that is new.
    fn leads(&mut self, held: Held, pointer: &Pointer) -> Encoded<bool> {
        let known = self.pointers.entry(held).or_default();
        let before = known.len();
        for way in &pointer.ways {
            if !known.contains(&way.base) {
                known.push(way.base.clone());
            }
        }
        match known.len() > BASES {
            true => Err("a pointer that leads to too many places in a loop".into()),
            false => Ok(known.len() > before),
        }
    }

    /// Bytes that change, and that may always be 0 or 1.
    fn flags(&self) -> Vec<(usize, u64)> {
        let mut all = vec![];
        for ((n, from), (_, layouts)) in &self.written {
            for one in layouts.iter().flatten() {
                let place = (*n, from + one.at);
                if matches!(one.what, Some(Content::Value(Type::Bv(8), _)))
                    && !self.large.contains(&place)
                    && !all.contains(&place)
                {
                    all.push(place);
                }
            }
        }
        all.truncate(GUESSES);
        all
    }

    /// What to try of the memory that the loop writes to.
    fn hopes(&self, entry: &State, objects: &[Object], ends: &[&str], flags: &[&str]) -> Vec<Hope> {
        let mut all = vec![];
        for ((n, from), (_, layouts)) in &self.written {
            for one in layouts.iter().flatten().filter(|one| one.what.is_none()) {
                all.push(Hope::Written(*n, from + one.at, one.bytes));
            }
        }
        for (one, pace) in &self.paces {
            all.push(Hope::Paced(one.clone(), *pace));
            match one {
                Moving::Pointer(_) => {
                    let end = |end: &&str| Moving::Pointer(end.to_string());
                    all.extend(ends.iter().map(|e| Hope::Until(one.clone(), end(e))));
                }
                Moving::Place(_, _, width) => {
                    let ends = self.still(entry, ends, *width).into_iter().take(ENDS);
                    all.extend(ends.map(|end| Hope::Until(one.clone(), end)));
                }
            }
        }
        let counts = entry.memory.counts.keys().filter(|(id, _)| self.common.contains_key(id));
        all.extend(counts.map(|(id, index)| Hope::Still(*id, *index)));
        for (i, object) in objects.iter().enumerate() {
            let Some(Term::Ptr(pointer)) = entry.variables.get(object.variable) else { continue };
            let given = object.given && !self.given.is_empty();
            let leads = |way: &Way| matches!(way.base, Base::Own(n) if self.written.keys().any(|(m, _)| *m == n));
            if given {
                all.push(Hope::Valid(i));
            }
            if given || pointer.ways.iter().any(leads) {
                all.extend((0..object.rules.len()).map(|rule| Hope::Rule(i, rule)));
            }
            // Only where the bytes can be anything is nothing else known.
            let raw = |n: usize| {
                let mut layouts = self.written.iter().filter(|((m, _), _)| *m == n);
                layouts.any(|(_, (_, l))| l.iter().flatten().any(|one| one.what.is_none()))
            };
            if let [Way { base: Base::Own(n), .. }] = &pointer.ways[..]
                && raw(*n)
                && !self.paces.is_empty()
                && !object.rules.is_empty()
            {
                for (at, width) in &object.numbers {
                    all.push(Hope::Grown(*n, *at, *width, None));
                    let with = flags.iter().map(|f| Some(f.to_string()));
                    all.extend(with.map(|f| Hope::Grown(*n, *at, *width, f)));
                }
            }
        }
        all.sort_unstable();
        all.dedup();
        all
    }

    /// Numbers of the program's own memory that the loop writes to.
    fn numbers(&self) -> Vec<Moving> {
        let mut all = vec![];
        for ((n, from), (_, layouts)) in &self.written {
            for one in layouts.iter().flatten() {
                if let Some(Content::Value(Type::Bv(width @ (32 | 64)), _)) = one.what {
                    all.push(Moving::Place(*n, from + one.at, width));
                }
            }
        }
        all
    }

    /// Notes how far things move from one iteration to the next, and says
    /// whether that is new.
    fn moves(&mut self, moved: impl Fn(&Moving) -> Option<u64>, assigned: &BTreeSet<&str>) -> bool {
        let mut found = false;
        let pointers = assigned.iter().map(|name| Moving::Pointer(name.to_string()));
        for one in pointers.chain(self.numbers()) {
            if !self.paces.contains_key(&one)
                && let Some(far) = moved(&one)
            {
                self.paces.insert(one, far);
                found = true;
            }
        }
        found
    }

    /// Numbers so wide in the program's own memory that the loop only reads.
    fn still(&self, entry: &State, pointers: &[&str], width: u32) -> Vec<Moving> {
        let mut all = vec![];
        for name in pointers {
            let Some(Term::Ptr(pointer)) = entry.variables.get(name) else { continue };
            let [Way { base: Base::Own(n), .. }] = &pointer.ways[..] else { continue };
            let changes = |at: u64| {
                self.written.iter().any(|((m, from), (to, _))| m == n && (*from..*to).contains(&at))
            };
            for (at, cell) in &entry.memory.own[n].cells {
                if matches!(cell.content, Content::Value(Type::Bv(w), _) if w == width)
                    && !changes(*at)
                {
                    all.push(Moving::Place(*n, *at, width));
                }
            }
        }
        all
    }

    /// Notes a write to given memory, and says whether that is new.
    fn writes(
        &mut self,
        write: &Write,
        known: &[Rc<Region>],
        common: &[Rc<Common>],
    ) -> Encoded<bool> {
        if write.is_by_others() {
            return Ok(!std::mem::replace(&mut self.shared, true));
        }
        let (region, offset, bytes) = (&write.region, &write.offset, write.cell.bytes);
        if let Some(id) = write.whose.common {
            let new = !self.common.contains_key(&id);
            let own = self.common.entry(id).or_default();
            // Bytes of the ring have no place in the object.
            let place = match (write.bytes(), common.iter().find(|c| c.id == id)) {
                (Some(_), Some(c)) => c.offset.distance(offset).and_then(|n| u64::try_from(n).ok()),
                _ => None,
            };
            return Ok(!write.whose.foreign && own.insert(place.unwrap_or(RING)) || new);
        }
        // Others might be different ones in each iteration.
        if !known.iter().any(|r| Rc::ptr_eq(r, region)) || !region.is_in_object(offset, bytes) {
            return Err("a loop that writes to given memory at a place that changes".into());
        }
        let inside = |g: &Given| {
            let far = g.offset.distance(offset);
            Rc::ptr_eq(&g.region, region)
                && far.is_some_and(|far| far + bytes <= BigUint::from(g.bytes))
        };
        if self.given.iter().any(inside) {
            return Ok(false);
        }
        self.given.push(Given { region: region.clone(), offset: offset.clone(), bytes });
        Ok(true)
    }

    /// Notes what is in some bytes of memory, and says whether that is new.
    fn holds(&mut self, n: usize, (from, to): (u64, u64), cells: &Cells) -> Encoded<bool> {
        let mut pointers = vec![];
        let layouts = layouts(cells, from, to - from, true, &mut |at, p: &Pointer| {
            pointers.push((from + at, p.clone()));
        })?;
        let mut found = false;
        for (at, pointer) in pointers {
            found |= self.leads(Held::Place(n, at), &pointer)?;
        }
        let known = &mut self.written.entry((n, from)).or_insert((to, vec![])).1;
        for layout in layouts {
            let same = |a: &Layout| {
                let alike = |(x, y): (&Stored, &Stored)| {
                    (x.at, x.bytes, &x.what) == (y.at, y.bytes, &y.what)
                };
                a.len() == layout.len() && a.iter().zip(&layout).all(alike)
            };
            let Some(old) = known.iter_mut().find(|a| same(a)) else {
                known.push(layout);
                found = true;
                // The others are among what it can be.
                let all = |l: &Layout| matches!(&l[..], [one] if one.what.is_none() && one.bytes == to - from);
                if let Some(one) = known.iter().find(|l| all(l)).cloned() {
                    found = known.len() == 1 || !all(&known[0]);
                    *known = vec![one];
                }
                continue;
            };
            for (x, y) in old.iter_mut().zip(&layout) {
                found |= x.always && !y.always;
                x.always &= y.always;
            }
        }
        match known.len() > LAYOUTS {
            true => Err("memory that a loop uses for too many different things".into()),
            false => Ok(found),
        }
    }
}

/// Every way in which these bytes can be filled. Values are left open: what is
/// noted for them is 0, or a null pointer. `see` is shown all pointers.
fn layouts(
    cells: &Cells,
    from: u64,
    bytes: u64,
    always: bool,
    see: &mut dyn FnMut(u64, &Pointer),
) -> Encoded<Vec<Layout>> {
    let mut all: Vec<Layout> = vec![vec![]];
    for (start, cell) in overlapping(cells, from, bytes) {
        if never(&cell.written) {
            continue;
        }
        let always = always && certain(&cell.written);
        let (first, last) = (start.max(from), (start + cell.bytes).min(from + bytes));
        let (at, bytes) = (first - from, last - first);
        let these: Vec<Layout> = match &cell.content {
            Content::Value(ty, value) if bytes == cell.bytes => {
                let nothing = match value {
                    Term::Ptr(p) => {
                        see(at, p);
                        Term::Ptr(Pointer::to(Base::Null))
                    }
                    _ => Term::Unit,
                };
                let what = Some(Content::Value(ty.clone(), nothing));
                vec![vec![Stored { at, bytes, what, always }]]
            }
            Content::Filled(byte) if byte.known.is_some() => {
                vec![vec![Stored { at, bytes, what: Some(cell.content.clone()), always }]]
            }
            Content::Kept(_) => vec![vec![Stored { at, bytes, what: None, always }]],
            Content::Either(_, a, b, n) => {
                let mut both = vec![];
                for side in [a, b] {
                    let see = &mut |more: u64, p: &Pointer| see(at + more, p);
                    both.extend(layouts(side, n + (first - start), bytes, always, see)?);
                }
                both.iter_mut().flatten().for_each(|s| s.at += at);
                both
            }
            _ => return Err("memory that a loop uses for different things".into()),
        };
        let mut next: Vec<Layout> = vec![];
        for (a, b) in all.iter().flat_map(|a| these.iter().map(move |b| (a, b))) {
            let layout = [&a[..], &b[..]].concat();
            if !next.contains(&layout) {
                next.push(layout);
            }
        }
        if next.len() > LAYOUTS {
            return Err("memory that a loop uses for too many different things".into());
        }
        all = next;
    }
    Ok(all)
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
            Loops::Cut => match self.go_through(shape, head, &entry) {
                Some(all) => Ok(all),
                None => self.cut(shape, head, entry),
            },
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

    /// Every iteration of a loop, one after the other. `None` unless it is sure
    /// that there are no more than a few. Then nothing has to be claimed.
    fn go_through(
        &mut self,
        shape: &Shape<'a>,
        head: usize,
        entry: &State<'a>,
    ) -> Option<Leaving<'a>> {
        // Loops in loops in loops would take too long.
        if self.wary || self.around >= 2 || self.claimed(shape, head).next().is_some() {
            return None;
        }
        let (mark, statements) = (self.mark(), self.statements);
        let (active, path) = (self.active.len(), self.path.len());
        self.around += 1;
        let all = self.few(shape, head, entry.clone());
        self.around -= 1;
        // What makes no sense in the first iterations is for `cut` to report.
        all.ok().flatten().or_else(|| {
            self.go_back(&mark);
            self.statements = statements;
            // An iteration that failed may have ended inside of a call.
            self.active.truncate(active);
            self.entered.truncate(active);
            self.path.truncate(path);
            None
        })
    }

    fn few(
        &mut self,
        shape: &Shape<'a>,
        head: usize,
        mut state: State<'a>,
    ) -> Run<Option<Leaving<'a>>> {
        let mut all = Leaving::default();
        let counts = state.memory.counts.clone();
        for n in 0..FEW {
            // What waits for other tasks, or tries again after them, seldom has
            // a limit.
            if n == FEW_SHARED && state.memory.counts != counts {
                return Ok(None);
            }
            let mut ways = self.follow(shape, Some(head), state)?;
            all.ends(&mut ways);
            all.left.append(&mut ways.left);
            ways.back.retain(|s| !never(&s.when));
            if ways.back.is_empty() {
                return Ok(Some(all));
            }
            state = merge(ways.back);
            // How often it goes around can depend on what was learned on the way
            // here, such as what a call promised.
            if self.cannot_be(&state) || n > 0 && self.shown(&Bool::from_bool(false), &state) {
                return Ok(Some(all));
            }
        }
        Ok(None)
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
        // When loops around it are followed one by one, each time is different.
        let again = if self.around == 0 { self.learned.get(&key).cloned() } else { None };
        // It may be reached with other memory now.
        let fits = |l: &Learned| l.places().all(|n| entry.memory.own.contains_key(&n));
        let mut learned = again.filter(fits).unwrap_or_default();
        learned.met.clear();
        let assigned = assigned(shape, head);
        for ((n, from), (to, _)) in learned.written.clone() {
            let cells = &entry.memory.own[&n].cells;
            let new = learned.holds(n, (from, to), cells);
            new.map_err(|reason| problem(shape, head, reason))?;
        }
        for name in &assigned {
            if let Some(Term::Ptr(pointer)) = entry.variables.get(name) {
                let new = learned.leads(Held::Variable(name.to_string()), pointer);
                new.map_err(|reason| problem(shape, head, reason))?;
            }
        }
        let objects = self.objects(shape, &assigned);
        let regions = self.symbols.regions.borrow().clone();
        let common = self.symbols.common.borrow().clone();
        let (ends, flags) = self.landmarks(shape, head, &entry, &assigned);
        // How many iterations there were before this one.
        let turn = Int::fresh_const("turn");
        self.symbols.learn(turn.ge(0));
        let first = Turn { number: Int::from_i64(0), entry: &entry };
        let this = Turn { number: turn.clone(), entry: &entry };
        let next = Turn { number: turn + 1, entry: &entry };
        let guesses = guesses(shape, head, &entry, &assigned);
        for (n, guess) in guesses.iter().enumerate() {
            if !learned.wrong.contains(&n) && !self.right(guess, &entry, &entry) {
                learned.wrong.insert(n);
            }
        }
        loop {
            let mark = self.mark();
            let start = self.any_iteration(&entry, &assigned, &learned);
            let mut start = start.map_err(|reason| problem(shape, head, reason))?;
            self.starts_over(&mut start.memory);
            for (id, fields) in &learned.common {
                let Some(t) = self.tracked.iter().find(|t| t.common.id == *id).cloned() else {
                    continue;
                };
                let when = start.when.clone();
                let who = match learned.losing.contains(id) {
                    true => Who::Around(fields),
                    false => Who::Keeping(fields),
                };
                self.others(&t, who, &when, &mut start.memory)
                    .map_err(|reason| problem(shape, head, reason))?;
            }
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
            for flag in learned.flags() {
                if !self.shown(&self.is_flag(flag, &entry), &entry) {
                    learned.large.insert(flag);
                    continue;
                }
                self.facts.push(start.when.implies(self.is_flag(flag, &start)));
            }
            let mut hopes = vec![];
            for hope in learned.hopes(&entry, &objects, &ends, &flags) {
                if learned.broken.contains(&hope) || self.is_moved(&hope) {
                    continue;
                }
                if !learned.met.contains(&hope) {
                    if !self.fulfilled(&hope, &objects, &first, &entry) {
                        learned.broken.insert(hope);
                        continue;
                    }
                    learned.met.insert(hope.clone());
                }
                match self.hoped(&hope, &objects, &this, &start) {
                    Ok(holds) => self.facts.push(start.when.implies(&holds)),
                    Err(_) => {
                        learned.broken.insert(hope);
                        continue;
                    }
                }
                hopes.push(hope);
            }
            let mut ways = self.follow(shape, Some(head), start.clone())?;
            let mut again = false;
            if !ways.back.is_empty() {
                let back = merge(std::mem::take(&mut ways.back));
                again = changes(&start, &back, &mut learned, &regions, &common)
                    .map_err(|reason| problem(shape, head, reason))?;
                let moved = |one: &Moving| {
                    let (from, to) = (self.place_of(one, &start), self.place_of(one, &back));
                    let ((a, from), (b, to)) = (from.ok()?, to.ok()?);
                    let far = u64::try_from(from.distance(&to)?).ok()?;
                    (a == b && far > 0).then_some(far)
                };
                again |= learned.moves(moved, &assigned);
                if !again {
                    for (n, guess) in guesses.iter().enumerate() {
                        if !learned.wrong.contains(&n) && !self.right(guess, &entry, &back) {
                            learned.wrong.insert(n);
                            again = true;
                        }
                    }
                    for flag in learned.flags() {
                        if !self.shown(&self.is_flag(flag, &back), &back) {
                            learned.large.insert(flag);
                            again = true;
                        }
                    }
                    for (id, _) in learned.common.iter().filter(|(_, f)| f.contains(&RING)) {
                        let Some(t) = self.tracked.iter().find(|t| t.common.id == *id) else {
                            continue;
                        };
                        if learned.losing.contains(id) {
                            continue;
                        }
                        let lost = self.loses(t, &entry.memory, &back.memory);
                        let lost = lost.map_err(|reason| problem(shape, head, reason))?;
                        if lost.is_some_and(|lost| !self.shown_somehow(&lost.not(), &back)) {
                            learned.losing.insert(*id);
                            again = true;
                        }
                    }
                    for hope in hopes {
                        if !self.fulfilled(&hope, &objects, &next, &back) {
                            learned.broken.insert(hope);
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

    /// The objects whose types have rules, and those that were given.
    fn objects(&self, shape: &Shape<'a>, assigned: &BTreeSet<&'a str>) -> Vec<Object<'a>> {
        let all = objects(self.symbols.package, shape.program).into_iter();
        let all = all.filter(|(variable, _)| !assigned.contains(variable));
        all.map(|(variable, ty)| {
            let given = shape.program.params.iter().any(|p| p.name == variable);
            let rules = self.contracts.objects.get(ty.as_str()).copied().unwrap_or_default();
            let ty = Type::Rec(ty);
            let numbers = parts(self.symbols.package, &ty).into_iter().filter_map(|p| match p.ty {
                Type::Bv(width @ (32 | 64)) => Some((p.offset, width)),
                _ => None,
            });
            Object { variable, numbers: numbers.take(4).collect(), ty, given, rules }
        })
        .collect()
    }

    /// Pointers that stay the same in the loop, and what may be a flag that
    /// changes.
    fn landmarks(
        &self,
        shape: &Shape<'a>,
        head: usize,
        entry: &State<'a>,
        assigned: &BTreeSet<&'a str>,
    ) -> (Vec<&'a str>, Vec<&'a str>) {
        const EACH: usize = 6;
        let program: &'a Program = shape.program;
        let mut names = BTreeSet::new();
        for block in shape.bodies[&head].iter().map(|b| &program.blocks[*b]) {
            let mut waiting: Vec<&Expr> =
                block.statements.iter().flat_map(|s| s.kind.exprs()).collect();
            waiting.extend(block.ending.kind.expr());
            while let Some(e) = waiting.pop() {
                if let Expr::Var(name) = e {
                    names.insert(name.as_str());
                }
                waiting.extend(e.children());
            }
        }
        let is = |name: &&str, test: &dyn Fn(&Term) -> bool| {
            entry.variables.get(*name).is_some_and(test)
        };
        let still = names.iter().copied().filter(|n| !assigned.contains(n));
        let ends = still.filter(|n| is(n, &|t| matches!(t, Term::Ptr(p) if p.ways.len() == 1)));
        let flag = |t: &Term| matches!(t, Term::Bool(_) | Term::Nat(Nat { width: 8, .. }));
        let flags = assigned.iter().copied().filter(|n| is(n, &flag));
        (ends.collect(), flags.take(EACH).collect())
    }

    fn hoped(
        &self,
        hope: &Hope,
        objects: &[Object<'a>],
        turn: &Turn<'_, 'a>,
        state: &State<'a>,
    ) -> Encoded<Bool> {
        let (object, rule) = match hope {
            Hope::Written(n, at, bytes) => {
                let mut place = Pointer::to(Base::Own(*n));
                place.ways[0].offset = Nat::constant(64, &(*at).into());
                let count = Int::from_u64(*bytes);
                return Ok(state.memory.initialized(&place, &count, self.symbols));
            }
            Hope::Paced(one, pace) => {
                let (a, from) = self.place_of(one, turn.entry)?;
                let (b, to) = self.place_of(one, state)?;
                if a != b {
                    return Err("a pointer that leads to different places".into());
                }
                let moved = &turn.number * Int::from_u64(*pace);
                return Ok(to.value.eq(&from.value + moved));
            }
            Hope::Until(one, end) => {
                let ((a, here), (b, end)) =
                    (self.place_of(one, state)?, self.place_of(end, state)?);
                if a != b {
                    return Err("pointers to different places".into());
                }
                return Ok(here.value.le(&end.value));
            }
            Hope::Grown(n, at, width, flag) => {
                let field = Moving::Place(*n, *at, *width);
                let load = |state| Ok::<_, String>(self.place_of(&field, state)?.1.value);
                let more = match flag.as_ref().map(|name| &state.variables[name.as_str()]) {
                    None => Int::from_i64(0),
                    Some(Term::Bool(b)) => b.ite(&Int::from_i64(1), &Int::from_i64(0)),
                    Some(Term::Nat(n)) => {
                        n.value.eq(Int::from_i64(0)).ite(&Int::from_i64(0), &Int::from_i64(1))
                    }
                    _ => return Err("not a flag".into()),
                };
                return Ok(load(state)?.le(load(turn.entry)? + &turn.number + more));
            }
            Hope::Still(id, index) => {
                let count = |state: &State| state.memory.counts[&(*id, *index)].clone();
                return Ok(count(state).eq(count(turn.entry)));
            }
            Hope::Valid(object) => (&objects[*object], None),
            Hope::Rule(object, rule) => {
                let object = &objects[*object];
                (object, Some(&object.rules[*rule].truth))
            }
        };
        let place =
            state.variables.get(object.variable).ok_or("an object that is not there yet")?;
        match rule {
            None => valid_contents(self.symbols, &state.memory, place.pointer(), &object.ty),
            Some(rule) => {
                let args = [place.clone()];
                let scope = Scope::new(self.symbols, &args);
                scope.in_memory(&state.memory, &state.memory).truth(rule)
            }
        }
    }

    /// Whether other tasks move this position whenever they like.
    fn is_moved(&self, hope: &Hope) -> bool {
        let Hope::Still(id, index) = hope else { return false };
        let of = self.tracked.iter().find(|t| t.common.id == *id);
        of.is_some_and(|t| t.others_move(*index))
    }

    /// Where a pointer leads, or a number.
    fn place_of(&self, one: &Moving, state: &State<'a>) -> Encoded<(Option<Base>, Nat)> {
        match one {
            Moving::Pointer(name) => match state.variables.get(name.as_str()) {
                Some(Term::Ptr(p)) if p.ways.len() == 1 => {
                    Ok((Some(p.ways[0].base.clone()), p.ways[0].offset.clone()))
                }
                _ => Err("a pointer to one of several places".into()),
            },
            Moving::Place(n, at, width) => {
                let mut place = Pointer::to(Base::Own(*n));
                place.ways[0].offset = Nat::constant(64, &(*at).into());
                match state.memory.load(&place, &Type::Bv(*width), self.symbols)?.value {
                    Term::Nat(n) => Ok((None, n)),
                    _ => Err("bits".into()),
                }
            }
        }
    }

    /// Whether this is proved to be true here.
    fn fulfilled(
        &self,
        hope: &Hope,
        objects: &[Object<'a>],
        turn: &Turn<'_, 'a>,
        state: &State<'a>,
    ) -> bool {
        let holds = self.hoped(hope, objects, turn, state);
        // There are only a few of these, and what comes later often needs them.
        holds.is_ok_and(|b| certain(&b) || self.shown_somehow(&b, state))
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
                return Err("an object with a pointer, which changes in a loop".into());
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
        // `old` is about when the function was called.
        let before = self.entered.last().expect("the loop is in a function");
        let mut scope = Scope::new(self.symbols, &args).in_memory(before, &state.memory);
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
                learned: self.symbols.learned(),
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
        for (name, term) in &mut state.variables {
            if !assigned.contains(name) {
                continue;
            }
            let any = match &*term {
                Term::Ptr(_) => {
                    let bases = &learned.pointers[&Held::Variable(name.to_string())];
                    Some(Term::Ptr(Pointer::into_one_of(name, bases, self.symbols)))
                }
                other => again(name, other, self.symbols),
            };
            match any {
                Some(any) => *term = any,
                None => drop(state.lost.insert(name)),
            }
        }
        state.variables.retain(|name, _| !state.lost.contains(name));
        let owns: Vec<usize> = state.memory.own.keys().copied().collect();
        for Given { region, offset, bytes } in &learned.given {
            let mut place = Pointer::to(Base::Given(region.clone()));
            place.ways[0].offset = offset.clone();
            let cell = anything(*bytes, &owns, self.symbols);
            // It is a part of an object.
            state.memory.put(&place, &[(0, cell)], *bytes, self.symbols, &|_| true)?;
        }
        if learned.shared {
            state.memory.others_run(self.symbols);
        }
        for ((n, from), (to, layouts)) in &learned.written {
            let own = state.memory.own.get_mut(n).expect("made before the loop");
            let mut any: Option<Cells> = None;
            for layout in layouts {
                let mut cells = Cells::new();
                for Stored { at, bytes, what, always } in layout {
                    let written = match always {
                        true => Bool::from_bool(true),
                        false => Bool::fresh_const("written"),
                    };
                    let content = match what {
                        None => anything(*bytes, &owns, self.symbols).content,
                        Some(Content::Value(ty @ Type::Ptr, _)) => {
                            let bases = &learned.pointers[&Held::Place(*n, from + at)];
                            let pointer = Pointer::into_one_of("memory", bases, self.symbols);
                            Content::Value(ty.clone(), Term::Ptr(pointer))
                        }
                        Some(Content::Value(ty, _)) => {
                            let value = Term::fresh("memory", ty, self.symbols)?;
                            Content::Value(ty.clone(), value)
                        }
                        Some(other) => other.clone(),
                    };
                    cells.insert(*at, Cell { bytes: *bytes, content, written });
                }
                any = Some(match any {
                    None => cells,
                    Some(others) => {
                        let one = Bool::fresh_const("layout");
                        let content = Content::Either(one, cells.into(), others.into(), 0);
                        let written = Bool::from_bool(true);
                        Cells::from([(0, Cell { bytes: to - from, content, written })])
                    }
                });
            }
            for (start, cell) in overlapping(&own.cells, *from, to - from) {
                if start < *from || start + cell.bytes > *to {
                    return Err("memory that a loop uses for different things".into());
                }
            }
            own.cells.retain(|at, _| at < from || at >= to);
            let new = any.into_iter().flatten().map(|(at, cell)| (from + at, cell));
            own.cells.extend(new);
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

    /// Whether a byte is 0 or 1, if it has a value. What languages call true or
    /// false is stored like this.
    fn is_flag(&self, (n, at): (usize, u64), state: &State<'a>) -> Bool {
        let mut place = Pointer::to(Base::Own(n));
        place.ways[0].offset = Nat::constant(64, &at.into());
        match state.memory.load(&place, &Type::Bv(8), self.symbols) {
            Ok(Found { value: Term::Nat(n), written, .. }) => written.implies(n.value.le(1)),
            _ => Bool::from_bool(false),
        }
    }

    /// Whether a guess is proved to be true here.
    fn right(&self, guess: &Guess<'a>, entry: &State<'a>, state: &State<'a>) -> bool {
        self.shown(&self.truth(guess, entry, state), state)
    }

    /// Whether the way to this state contradicts itself, or what was given.
    /// Most such ways do, and all that was found out since then would only make
    /// the question harder.
    pub(crate) fn cannot_be(&self, state: &State<'a>) -> bool {
        let given = &self.facts[..self.given.min(self.facts.len())];
        // The conditions can be enough with the few facts that are only about
        // them, such as how large a number can be.
        let general = self.symbols.facts();
        let near = [given, &general].map(|facts| self.symbols.names.within(facts, &state.when));
        if self.refuted(near.iter().flatten().chain([&state.when]), 300) {
            return true;
        }
        // Often the last condition alone already does. What was decided before it
        // can be long, and have nothing to do with it.
        if let [_, last] = &state.when.children()[..]
            && state.when.decl().kind() == DeclKind::And
            && let Some(last) = last.as_bool()
        {
            let state = State { when: last, ..state.clone() };
            if self.shown_from(given, &state.when.not(), &state, 300) {
                return true;
            }
        }
        self.shown_from(given, &state.when.not(), state, 300)
    }

    pub(crate) fn shown(&self, truth: &Bool, state: &State<'a>) -> bool {
        self.shown_from(&self.facts, truth, state, 1000)
    }

    fn shown_from(&self, facts: &[Bool], truth: &Bool, state: &State<'a>, most: u64) -> bool {
        let wrong = truth.not();
        let general = self.symbols.facts();
        let said = || facts.iter().chain([&state.when, &wrong]);
        let general = self.symbols.names.choose(&general, said(), usize::MAX).unwrap_or(general);
        self.refuted(general.iter().chain(said()), most)
    }

    /// The same for what is worth more time: with fewer facts first.
    fn shown_somehow(&self, truth: &Bool, state: &State<'a>) -> bool {
        let wrong = truth.not();
        let all = self.facts.iter().cloned().chain(self.symbols.facts());
        let all: Vec<Bool> = all.filter(|f| !self.symbols.spells(f)).collect();
        let near = NEAR.iter().any(|steps| {
            let fewer = self.symbols.names.choose(&all, [&state.when, &wrong].into_iter(), *steps);
            fewer.is_some_and(|f| self.refuted(f.iter().chain([&state.when, &wrong]), 2000))
        });
        near || self.shown_from(&self.facts, truth, state, 5000)
    }

    /// Whether these cannot all be true.
    pub(crate) fn refuted<'b>(&self, all: impl Iterator<Item = &'b Bool>, most: u64) -> bool {
        let limits = self.options.limits;
        // A guess that takes long is not worth it.
        let limits = Limits { time: limits.time.min(Duration::from_millis(most)), ..limits };
        let query = Query::new(all);
        // Asked with something more, Z3 starts at once. It would first prepare
        // the question for longer than most of these guesses take.
        let answer = query.with(&Bool::from_bool(true), |q| q.ask(limits));
        matches!(answer, Answer::Unsatisfiable)
            && (!self.options.cross_check || matches!(query.ask_cvc5(limits), Ok(Some(false))))
    }
}

/// An object that a loop may write to.
struct Object<'a> {
    variable: &'a str,
    ty: Type,
    /// Not made by the program itself.
    given: bool,
    rules: &'a [Rule],
    /// Where a few numbers in it are, and how wide.
    numbers: Vec<(u64, u32)>,
}

/// The number of an iteration, and the state in which the loop was reached.
struct Turn<'s, 'a> {
    number: Int,
    entry: &'s State<'a>,
}

/// So many bytes that can be anything, written or not.
fn anything(bytes: u64, owns: &[usize], symbols: &Symbols) -> Cell {
    let region = symbols.contents("memory", bytes, owns.to_vec());
    let start = region.start.clone();
    Cell::kept(bytes, region, start, None)
}

fn problem(shape: &Shape, head: usize, reason: String) -> Unsupported {
    Unsupported {
        reason,
        instance: shape.program.instance.clone(),
        source: Some(shape.program.blocks[head].ending.source),
    }
}

/// Any value of the type that a term has. `None` if there is a pointer in it.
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
fn changes(
    before: &State,
    after: &State,
    learned: &mut Learned,
    regions: &[Rc<Region>],
    common: &[Rc<Common>],
) -> Encoded<bool> {
    let mut found = false;
    let mut log = &after.memory.log;
    while !same_log(&before.memory.log, log) {
        let write = log.as_ref().expect("what was there before is still in it");
        found |= learned.writes(write, regions, common)?;
        log = &write.earlier;
    }
    for (name, term) in &before.variables {
        if let (Term::Ptr(old), Some(Term::Ptr(new))) = (term, after.variables.get(name))
            && old != new
        {
            found |= learned.leads(Held::Variable(name.to_string()), new)?;
        }
    }
    for (n, old) in &before.memory.own {
        let new = after.memory.own.get(n).ok_or("memory that a loop loses")?;
        if new.live != old.live {
            return Err("memory whose life ends in a loop".into());
        }
        for (mut from, mut to) in groups(&old.cells, &new.cells) {
            let these = |cells: &Cells| -> Cells {
                cells.range(from..to).map(|(at, c)| (*at, c.clone())).collect()
            };
            if these(&old.cells) == these(&new.cells) {
                continue;
            }
            // Places that overlap are looked at as one.
            let near = |(m, a): &(usize, u64), (b, _): &(u64, Vec<Layout>)| {
                m == n && *a < to && from < *b && (*a, *b) != (from, to)
            };
            let others: Vec<(u64, u64)> = learned
                .written
                .iter()
                .filter(|(place, known)| near(place, known))
                .map(|((_, a), (b, _))| (*a, *b))
                .collect();
            for (a, b) in others {
                learned.written.remove(&(*n, a));
                (from, to) = (from.min(a), to.max(b));
                found = true;
            }
            for cells in [&old.cells, &new.cells] {
                found |= learned.holds(*n, (from, to), cells)?;
            }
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
