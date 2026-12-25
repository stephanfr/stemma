//! Memory that the program makes itself, such as local variables whose address
//! is used. Everything is at a known place there, so each value that was stored
//! is kept as a term of its own.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use stemma_core::ast::{ByteOrder, Type};
use stemma_solver::z3::ast::{Bool, Int};

use crate::encode::{Encoded, Term, all};
use crate::pointer::{Base, Pointer, Way, aligned, within};
use crate::symbols::{Region, Symbols};
use crate::whole::{Nat, int};

#[derive(Debug, Clone, Default)]
pub struct Memory {
    /// By number.
    pub own: BTreeMap<usize, Own>,
}

#[derive(Debug, Clone)]
pub struct Own {
    pub size: u64,
    pub align: u64,
    pub live: Bool,
    /// By offset. They do not overlap.
    pub cells: BTreeMap<u64, Cell>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Cell {
    pub ty: Type,
    pub bytes: u64,
    pub value: Term,
    pub written: Bool,
}

impl Own {
    fn overlapping(&self, start: u64, bytes: u64) -> Vec<(u64, &Cell)> {
        let near = self.cells.range(..start.saturating_add(bytes));
        near.filter(|(at, cell)| *at + cell.bytes > start).map(|(at, cell)| (*at, cell)).collect()
    }
}

/// The bytes that a value takes.
pub fn size_of(ty: &Type, symbols: &Symbols) -> Encoded<u64> {
    match ty {
        Type::Bv(width) => Ok(u64::from(width / 8)),
        Type::Ptr => Ok(u64::from(symbols.package.header.pointer_width / 8)),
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

fn certain(b: &Bool) -> bool {
    b.as_bool() == Some(true)
}

/// What stands for a value that is not there. Pointers cannot be made up: such
/// a one could point anywhere, even into this memory.
fn anything(ty: &Type, symbols: &Symbols) -> Encoded<Term> {
    match ty {
        Type::Ptr => Err("a pointer that may not have a value".into()),
        _ => Term::fresh("anything", ty, symbols),
    }
}

impl Memory {
    pub fn load(&self, pointer: &Pointer, ty: &Type, symbols: &Symbols) -> Encoded<Term> {
        let bytes = size_of(ty, symbols)?;
        let one = |way: &Way| match &way.base {
            Base::Null => anything(ty, symbols),
            Base::Given(region) => given(region, &way.offset, ty, symbols),
            Base::Own(n) => {
                let (own, at) = (&self.own[n], place(way)?);
                let cell = match own.overlapping(at, bytes)[..] {
                    [] => return anything(ty, symbols),
                    [(start, cell)] if start == at && cell.ty == *ty => cell,
                    _ => return Err("bytes of a value that was stored as something else".into()),
                };
                if certain(&own.live) && certain(&cell.written) {
                    return Ok(cell.value.clone());
                }
                let there = Bool::and(&[&own.live, &cell.written]);
                Ok(cell.value.choose(&there, &anything(ty, symbols)?))
            }
        };
        let (last, others) = pointer.ways.split_last().expect("at least one");
        others.iter().try_fold(one(last)?, |rest, way| Ok(one(way)?.choose(&way.when, &rest)))
    }

    pub fn store(
        &mut self,
        pointer: &Pointer,
        ty: &Type,
        value: &Term,
        symbols: &Symbols,
    ) -> Encoded<()> {
        let bytes = size_of(ty, symbols)?;
        for way in &pointer.ways {
            let n = match &way.base {
                // Nothing is stored there.
                Base::Null => continue,
                Base::Given(_) => {
                    return Err("a write through a pointer that the function was given".into());
                }
                Base::Own(n) => n,
            };
            let at = place(way)?;
            let own = self.own.get_mut(n).expect("made before");
            if at.checked_add(bytes).is_none_or(|end| end > own.size) {
                continue;
            }
            let mut cell =
                Cell { ty: ty.clone(), bytes, value: value.clone(), written: way.when.clone() };
            let there: Vec<(u64, Cell)> =
                own.overlapping(at, bytes).into_iter().map(|(at, c)| (at, c.clone())).collect();
            if !certain(&way.when)
                && let Some((start, old)) = there.first()
            {
                if *start != at || old.ty != *ty {
                    return Err("a write that may change a part of a value".into());
                }
                cell.value = value.choose(&way.when, &old.value);
                cell.written = Bool::or(&[&way.when, &old.written]);
            }
            if there.iter().any(|(start, c)| *start < at || start + c.bytes > at + bytes) {
                return Err("a write to a part of a value".into());
            }
            there.iter().for_each(|(at, _)| drop(own.cells.remove(at)));
            own.cells.insert(at, cell);
        }
        Ok(())
    }

    /// Copies whole values within this memory.
    pub fn copy(&mut self, to: &Pointer, from: &Pointer, count: &Nat) -> Encoded<()> {
        let count = known(count, "a number of bytes to copy")?;
        let ([Way { base: Base::Own(m), .. }], [Way { base: Base::Own(n), .. }]) =
            (&to.ways[..], &from.ways[..])
        else {
            return Err("a copy between other things than local variables".into());
        };
        let (to, from) = (place(&to.ways[0])?, place(&from.ways[0])?);
        let inside = |own: &Own, at: u64| at.checked_add(count).is_some_and(|end| end <= own.size);
        if !inside(&self.own[m], to) || !inside(&self.own[n], from) {
            return Err("a copy past the end of a local variable".into());
        }
        let whole = |own: &Own, at: u64| -> Encoded<Vec<(u64, Cell)>> {
            let cells = own.overlapping(at, count).into_iter();
            let cells: Vec<_> = cells.map(|(start, c)| (start, c.clone())).collect();
            let split = |(start, c): &(u64, Cell)| *start < at || start + c.bytes > at + count;
            if cells.iter().any(split) {
                return Err("a copy of a part of a value".into());
            }
            Ok(cells)
        };
        let copied = whole(&self.own[n], from)?;
        let replaced = whole(&self.own[m], to)?;
        let own = self.own.get_mut(m).expect("made before");
        replaced.iter().for_each(|(at, _)| drop(own.cells.remove(at)));
        own.cells.extend(copied.into_iter().map(|(at, cell)| (at - from + to, cell)));
        Ok(())
    }

    pub fn free(&mut self, pointer: &Pointer) -> Encoded<()> {
        for way in &pointer.ways {
            let Base::Own(n) = &way.base else {
                return Err("the end of memory that the function did not make".into());
            };
            let own = self.own.get_mut(n).expect("made before");
            own.live = match certain(&way.when) {
                true => Bool::from_bool(false),
                false => Bool::and(&[&own.live, &way.when.not()]),
            };
        }
        Ok(())
    }

    pub fn live(&self, pointer: &Pointer) -> Bool {
        let one = |way: &Way| {
            Ok(match &way.base {
                Base::Null => Bool::from_bool(false),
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
                Base::Given(region) => region.size.value.clone(),
                Base::Own(n) => Int::from_u64(self.own[n].size),
            };
            Ok(within(&way.offset, &count.value, &size))
        };
        pointer.truth(one).expect("always known")
    }

    pub fn aligned(&self, pointer: &Pointer, by: &Nat) -> Encoded<Bool> {
        pointer.truth(|way| match &way.base {
            Base::Null => Ok(way.offset.value.modulo(&by.value).eq(Int::from_i64(0))),
            Base::Given(region) => Ok(aligned(region, &way.offset, &by.value)),
            Base::Own(n) => {
                let (at, by) = (place(way)?, known(by, "an alignment")?);
                match by != 0 && self.own[n].align.is_multiple_of(by) {
                    true => Ok(Bool::from_bool(at % by == 0)),
                    false => Err("a local variable aligned by chance".into()),
                }
            }
        })
    }

    pub fn initialized(&self, pointer: &Pointer, count: &Nat, symbols: &Symbols) -> Encoded<Bool> {
        pointer.truth(|way| match &way.base {
            Base::Null => Ok(count.value.eq(Int::from_i64(0))),
            Base::Given(region) => Ok(match count.known.as_ref().map(u64::try_from) {
                Some(Ok(n @ 0..=16)) => {
                    let each = (0..n).map(|i| symbols.written(region, &(&way.offset.value + i)));
                    all(&each.collect::<Vec<_>>())
                }
                _ => symbols.all_written(region, &way.offset.value, &count.value),
            }),
            Base::Own(n) => {
                let (own, at) = (&self.own[n], place(way)?);
                let count = known(count, "a number of bytes")?;
                let cells = own.overlapping(at, count);
                let covered: u64 = cells
                    .iter()
                    .map(|(start, c)| (start + c.bytes).min(at + count) - (*start).max(at))
                    .sum();
                if covered < count {
                    return Ok(Bool::from_bool(false));
                }
                Ok(all(&cells.iter().map(|(_, c)| c.written.clone()).collect::<Vec<_>>()))
            }
        })
    }

    /// This memory where the condition holds, and `other` elsewhere.
    pub fn choose(self, condition: &Bool, mut other: Memory) -> Memory {
        let mut merged = Memory::default();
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

fn together(condition: &Bool, a: Own, mut b: Own) -> Own {
    let pick = |x: &Bool, y: &Bool| if x == y { x.clone() } else { condition.ite(x, y) };
    let no = Bool::from_bool(false);
    let mut cells = BTreeMap::new();
    let mut left = vec![];
    for (at, x) in a.cells {
        match b.cells.get(&at) {
            Some(y) if y.ty == x.ty => {
                let y = b.cells.remove(&at).expect("just seen");
                let value = x.value.choose(condition, &y.value);
                cells.insert(at, Cell { value, written: pick(&x.written, &y.written), ..x });
            }
            _ => left.push((at, Cell { written: pick(&x.written, &no), ..x })),
        }
    }
    let others =
        b.cells.into_iter().map(|(at, y)| (at, Cell { written: pick(&no, &y.written), ..y }));
    left.extend(others);
    // Where the two ways stored different things, nothing counts as written.
    for (i, (at, cell)) in left.iter().enumerate() {
        let hit = |other: &(u64, Cell)| other.0 < at + cell.bytes && *at < other.0 + other.1.bytes;
        let clash = left.iter().enumerate().any(|(j, other)| i != j && hit(other));
        if !clash {
            cells.insert(*at, cell.clone());
        }
    }
    Own {
        live: pick(&a.live, &b.live),
        cells,
        ..Own { size: a.size, align: a.align, live: no, cells: BTreeMap::new() }
    }
}

/// A number made of bytes that the function was given.
fn given(region: &Region, offset: &Nat, ty: &Type, symbols: &Symbols) -> Encoded<Term> {
    let Type::Bv(width) = ty else {
        return Err("a pointer in memory that the function was given".into());
    };
    let bytes = width / 8;
    let each = (0..bytes).map(|i| {
        let weight = match symbols.package.header.byte_order {
            ByteOrder::Little => i,
            ByteOrder::Big => bytes - 1 - i,
        };
        let byte = symbols.byte(region, &(&offset.value + u64::from(i)));
        if weight == 0 { byte } else { byte * int(&(BigUint::from(1u8) << (8 * weight)).into()) }
    });
    let value = each.reduce(|a, b| a + b).expect("at least one byte");
    Ok(Term::Nat(Nat::new(*width, value)))
}
