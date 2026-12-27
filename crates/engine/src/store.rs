//! Memory with concrete values in it, for the interpreter and for what
//! contracts say about a run.

use std::collections::HashMap;
use std::sync::Arc;

use num_bigint::{BigInt, BigUint};
use stemma_core::ast::{ByteOrder, Package, Referred, Refers, Type};
use stemma_spec::checked::{Contract, Waits};

use crate::contract::{Computed, extent, parts};
use crate::value::{Base, Pointer, Value};

#[derive(Clone)]
pub struct Store {
    /// The memory that the program has made, by number.
    pub own: Vec<Own>,
    /// The contents of blocks that were written to, by their ID.
    changed: HashMap<u64, Vec<Byte>>,
    /// Every write to a block: its ID, where it starts and where it ends.
    pub writes: Vec<(u64, u64, u64)>,
    /// The objects that several tasks use.
    pub ghosts: Vec<Ghost>,
    /// What the function did so far about the wake-ups that its contract is about.
    pub claims: Vec<Claim>,
    order: ByteOrder,
    pointer: u64,
}

/// What the function did so far, as in [`stemma_spec::checked::Waits`].
#[derive(Debug, Clone)]
pub struct Claim {
    pub is: Arc<Waits>,
    /// The objects that the flag is in and that the condition is about, by their
    /// place in [`Store::ghosts`].
    pub flag: usize,
    pub about: Option<usize>,
    pub set: bool,
    pub waits: bool,
    pub nobody: bool,
}

/// What such an object has only in proofs.
#[derive(Debug, Clone)]
pub struct Ghost {
    pub pointer: Pointer,
    /// The type's name in the package.
    pub ty: String,
    /// The one of its tasks that runs.
    pub task: Option<usize>,
    /// Its positions, in their order.
    pub counts: Vec<BigInt>,
    /// Those bytes of its stream that matter.
    pub stream: Arc<HashMap<BigInt, u8>>,
    /// Whether the task that runs adds bytes to its ring, or takes them out.
    pub adds: bool,
    pub takes: bool,
}

#[derive(Clone)]
pub struct Own {
    pub align: u64,
    pub live: bool,
    pub bytes: Vec<Byte>,
}

#[derive(Clone, PartialEq)]
pub enum Byte {
    Unwritten,
    Number(u8),
    /// One byte of a pointer, counted from its first.
    Part(Pointer, usize),
}

/// Inputs as a person would read them: an object instead of the pointer to it.
/// `None` for the place where a function puts its result.
pub fn shown(
    package: &Package,
    params: &[(&str, Option<&Refers>)],
    values: &[Value],
) -> Vec<Option<String>> {
    let store = Store::new(package);
    let given = |i: usize| match (params[i].1, &values[i]) {
        (Some(_), Value::Ptr(Pointer { base: Base::Given(block), offset })) => {
            Some((block, offset))
        }
        _ => None,
    };
    let one = |(i, ((_, refers), value)): (usize, (&(&str, Option<&Refers>), &Value))| {
        let (Some(refers), Value::Ptr(pointer)) = (refers, value) else {
            return Some(value.to_string());
        };
        match refers.what {
            Referred::Result => return None,
            Referred::Place => return Some("a new object".into()),
            Referred::Object => {}
        }
        let mut text = match store.object(package, pointer, &refers.ty) {
            Some(object) => object.to_string(),
            None => value.to_string(),
        };
        // Two references can lead to the same memory, and often that is the point.
        let Some((block, offset)) = given(i) else { return Some(text) };
        let same = (0..i).find_map(|j| Some((j, given(j).filter(|(b, _)| b.id == block.id)?.1)));
        if let Some((j, other)) = same {
            let name = params[j].0;
            text += &match offset.checked_sub(*other) {
                Some(0) => format!(", the same object as {name}"),
                Some(n) => format!(", {n} bytes after the start of {name}"),
                None => format!(", {} bytes before the start of {name}", other - offset),
            };
        }
        Some(text)
    };
    params.iter().zip(values).enumerate().map(one).collect()
}

impl Store {
    pub fn new(package: &Package) -> Store {
        Store {
            own: vec![],
            changed: HashMap::new(),
            writes: vec![],
            ghosts: vec![],
            claims: vec![],
            order: package.header.byte_order,
            pointer: u64::from(package.header.pointer_width / 8),
        }
    }

    /// With the places that a function is given to put objects in.
    pub fn of(package: &Package, contract: &Contract) -> Store {
        let mut store = Store::new(package);
        let refers = contract.params.iter().filter_map(|p| p.refers.as_ref());
        store.make_places(package, refers);
        store
    }

    pub fn make_places<'a>(
        &mut self,
        package: &Package,
        refers: impl Iterator<Item = &'a stemma_core::ast::Refers>,
    ) {
        for r in refers.filter(|r| r.what != Referred::Object) {
            if let Ok((size, align)) = extent(package, &r.ty) {
                let bytes = vec![Byte::Unwritten; size as usize];
                self.own.push(Own { align, live: true, bytes });
            }
        }
    }

    /// The object of this type that a pointer leads to.
    pub fn ghost(&self, pointer: &Pointer, ty: &str) -> Option<&Ghost> {
        self.ghosts.iter().find(|g| g.pointer == *pointer && g.ty == ty)
    }

    /// The size of what a pointer points into, and whether it is still there.
    pub fn extent(&self, pointer: &Pointer) -> (u64, bool) {
        match &pointer.base {
            Base::Null => (0, false),
            Base::Given(block) => (block.bytes.len() as u64, block.live),
            Base::Own(n) => {
                self.own.get(*n).map_or((0, false), |own| (own.bytes.len() as u64, own.live))
            }
        }
    }

    /// `None` if they are not all inside of live memory.
    pub fn read(&self, pointer: &Pointer, count: u64) -> Option<Vec<Byte>> {
        self.extent(pointer).1.then(|| self.contents(pointer, count)).flatten()
    }

    /// The same, also for memory that is gone.
    pub fn contents(&self, pointer: &Pointer, count: u64) -> Option<Vec<Byte>> {
        let size = self.extent(pointer).0;
        let end = pointer.offset.checked_add(count).filter(|end| *end <= size)?;
        let range = pointer.offset as usize..end as usize;
        Some(match &pointer.base {
            Base::Null => vec![],
            Base::Given(block) => match self.changed.get(&block.id) {
                Some(bytes) => bytes.get(range)?.to_vec(),
                None => {
                    let mut bytes: Vec<Byte> = block.bytes[range.clone()]
                        .iter()
                        .map(|b| b.map_or(Byte::Unwritten, Byte::Number))
                        .collect();
                    for (at, p) in &block.pointers {
                        for i in 0..self.pointer as usize {
                            let here = (*at as usize + i).checked_sub(range.start);
                            if let Some(byte) = here.and_then(|i| bytes.get_mut(i))
                                && *byte != Byte::Unwritten
                            {
                                *byte = Byte::Part(p.clone(), i);
                            }
                        }
                    }
                    bytes
                }
            },
            Base::Own(n) => self.own[*n].bytes[range].to_vec(),
        })
    }

    pub fn is_written(&self, pointer: &Pointer, count: u64) -> bool {
        self.read(pointer, count).is_some_and(|b| !b.contains(&Byte::Unwritten))
    }

    /// Outside of live memory, nothing changes.
    pub fn write(&mut self, pointer: &Pointer, bytes: &[Byte]) {
        let (size, live) = self.extent(pointer);
        let end = pointer.offset.checked_add(bytes.len() as u64).filter(|end| live && *end <= size);
        let Some(end) = end else { return };
        let range = pointer.offset as usize..end as usize;
        match &pointer.base {
            Base::Null => {}
            Base::Own(n) => self.own[*n].bytes[range].clone_from_slice(bytes),
            Base::Given(block) => {
                if !self.changed.contains_key(&block.id) {
                    let start = Pointer { offset: 0, ..pointer.clone() };
                    let all = self.contents(&start, size).expect("all of it");
                    self.changed.insert(block.id, all);
                }
                let all = self.changed.get_mut(&block.id).expect("just added");
                if let Some(these) = all.get_mut(range) {
                    these.clone_from_slice(bytes);
                }
                self.writes.push((block.id, pointer.offset, end));
            }
        }
    }

    pub fn size_of(&self, ty: &Type) -> Computed<u64> {
        match ty {
            Type::Bv(width) if width % 8 == 0 => Ok(u64::from(width / 8)),
            Type::Ptr => Ok(self.pointer),
            _ => Err("such a value in memory".into()),
        }
    }

    /// `None` if there is no value.
    pub fn load(&self, pointer: &Pointer, ty: &Type) -> Computed<Option<Value>> {
        let Some(mut bytes) = self.read(pointer, self.size_of(ty)?) else { return Ok(None) };
        if bytes.contains(&Byte::Unwritten) {
            return Ok(None);
        }
        if *ty == Type::Ptr {
            if bytes.iter().all(|b| *b == Byte::Number(0)) {
                return Ok(Some(Value::Ptr(Pointer::NULL)));
            }
            let Some(Byte::Part(there, 0)) = bytes.first() else {
                return Err("a number used as a pointer".into());
            };
            let whole = bytes.iter().enumerate().all(|(i, b)| *b == Byte::Part(there.clone(), i));
            return match whole {
                true => Ok(Some(Value::Ptr(there.clone()))),
                false => Err("a torn pointer".into()),
            };
        }
        let Type::Bv(width) = ty else { unreachable!("it has a size") };
        if self.order == ByteOrder::Little {
            bytes.reverse();
        }
        let mut number = BigUint::ZERO;
        for byte in bytes {
            let Byte::Number(byte) = byte else {
                return Err("a pointer used as a number".into());
            };
            number = (number << 8u32) + byte;
        }
        Ok(Some(Value::Bv(*width, number)))
    }

    /// How a value is stored.
    pub fn bytes(&self, ty: &Type, value: &Value) -> Computed<Vec<Byte>> {
        let size = self.size_of(ty)? as usize;
        Ok(match value {
            Value::Bv(_, n) => {
                let mut bytes = n.to_bytes_le();
                bytes.resize(size, 0);
                if self.order == ByteOrder::Big {
                    bytes.reverse();
                }
                bytes.into_iter().map(Byte::Number).collect()
            }
            Value::Ptr(p) => (0..size).map(|i| Byte::Part(p.clone(), i)).collect(),
            _ => unreachable!("validated"),
        })
    }

    /// `None` for memory of the program that is aligned by chance.
    pub fn is_aligned(&self, pointer: &Pointer, by: u64) -> Option<bool> {
        let address = match &pointer.base {
            Base::Null => 0,
            Base::Given(block) => block.address,
            Base::Own(n) if self.own.get(*n)?.align.is_multiple_of(by) => 0,
            Base::Own(_) => return None,
        };
        Some(address.wrapping_add(pointer.offset) % by == 0)
    }

    /// What is there, to show it. Fields without a value are left out, and so
    /// are arrays. `None` if nothing is left.
    pub fn object(&self, package: &Package, pointer: &Pointer, ty: &Type) -> Option<Value> {
        match ty {
            Type::Rec(name) => {
                let def = package.types.iter().find(|t| t.name == *name)?;
                let field = |f: &stemma_core::ast::Field| {
                    let offset = pointer.offset.checked_add(f.offset?)?;
                    let place = Pointer { base: pointer.base.clone(), offset };
                    Some((f.name.clone(), self.object(package, &place, &f.ty)?))
                };
                let fields: Vec<_> = def.fields.iter().filter_map(field).collect();
                (!fields.is_empty()).then(|| Value::Rec(name.clone(), fields))
            }
            Type::Bool => match self.load(pointer, &Type::Bv(8)).ok()?? {
                Value::Bv(_, n) if n.bits() <= 1 => Some(Value::Bool(n.bits() == 1)),
                _ => None,
            },
            Type::Bv(_) | Type::Ptr => self.load(pointer, ty).ok()?,
            _ => None,
        }
    }

    /// Whether an object can be there.
    pub fn has_place(&self, package: &Package, pointer: &Pointer, ty: &Type) -> bool {
        extent(package, ty).is_ok_and(|(size, align)| {
            self.read(pointer, size).is_some() && self.is_aligned(pointer, align) == Some(true)
        })
    }

    /// Whether all parts of an object that need a value have one.
    pub fn has_contents(&self, package: &Package, pointer: &Pointer, ty: &Type) -> bool {
        parts(package, ty).iter().all(|part| {
            let offset = pointer.offset.wrapping_add(part.offset);
            let place = Pointer { base: pointer.base.clone(), offset };
            match part.ty {
                Type::Bool => {
                    let value = self.load(&place, &Type::Bv(8));
                    matches!(value, Ok(Some(Value::Bv(_, n))) if n.bits() <= 1)
                }
                _ => self.is_written(&place, part.size),
            }
        })
    }
}
