//! Definitions that use themselves. For the solver each one is a function about
//! which it knows nothing, but for each use, what the definition says there.
//! Such equations only make sense if the definition comes to an end, which is
//! proved first, without them.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

use stemma_core::ast::{Package, Type};
use stemma_solver::z3::ast::{Ast, Bool, Dynamic, Int};
use stemma_solver::z3::{FuncDecl, Sort};
use stemma_solver::{Answer, Query};
use stemma_spec::checked::{Applied, Argument, Body, Moment, Recursive, Slot};

use crate::check::Options;
use crate::contract::{DEEPEST, Scope, again_count};
use crate::encode::{self, Encoded, Term};
use crate::memory::{Memory, same_log};
use crate::pointer::{Base, Pointer};
use crate::symbols::Symbols;

/// Uses that are filled in for one that somebody wrote.
const FILLED: usize = 64;

/// What is known of these definitions in one proof.
#[derive(Default)]
pub(crate) struct Uses {
    functions: Vec<Rc<Function>>,
    /// Those for which the solver knows what the definition says.
    filled: HashSet<Dynamic>,
    /// Those that somebody wrote.
    written: Vec<Use>,
    /// When something is used about which the solver knows nothing.
    pub open: Vec<Bool>,
}

/// A definition about certain sequences.
struct Function {
    of: Arc<Recursive>,
    sequences: Vec<Sequence>,
    symbol: FuncDecl,
}

struct Sequence {
    pointer: Pointer,
    size: Int,
    memory: Memory,
}

struct Use {
    function: Rc<Function>,
    args: Vec<Dynamic>,
    value: Dynamic,
}

/// A definition that is being read, and what it was given.
#[derive(Clone)]
pub(crate) struct Frame {
    function: Rc<Function>,
    pub slots: Rc<Vec<Term>>,
}

/// Where a definition uses itself: when, and with what.
type Calls = RefCell<Vec<(Bool, Frame)>>;

impl Uses {
    /// The definitions that were used.
    pub fn definitions(&self) -> Vec<Arc<Recursive>> {
        let mut all: Vec<Arc<Recursive>> = vec![];
        for f in &self.functions {
            if !all.contains(&f.of) {
                all.push(f.of.clone());
            }
        }
        all
    }
}

impl Sequence {
    /// Whether it is for sure the same as another one, as it is written.
    fn is(&self, other: &Sequence) -> bool {
        let (a, b) = (&self.memory, &other.memory);
        self.pointer == other.pointer
            && self.size == other.size
            && self.pointer.ways.iter().all(|way| match &way.base {
                Base::Null => true,
                Base::Given(_) => same_log(&a.log, &b.log),
                Base::Own(n) => {
                    let cells = |m: &Memory| m.own.get(n).map(|own| own.cells.clone());
                    // What was copied there may have come from given memory.
                    cells(a) == cells(b)
                }
            })
    }
}

fn dynamic(term: &Term) -> Dynamic {
    match term {
        Term::Int(i) => i.clone().into(),
        Term::Nat(n) => n.value.clone().into(),
        Term::Bool(b) => b.clone().into(),
        _ => unreachable!("only numbers and truth values"),
    }
}

/// Without what belongs to sequences.
fn plain<'t>(of: &Recursive, slots: &'t [Term]) -> impl Iterator<Item = &'t Term> + use<'t> {
    let sequence: Vec<bool> =
        of.slots.iter().map(|s| matches!(s, Slot::Pointer(_) | Slot::Size)).collect();
    slots.iter().zip(sequence).filter(|(_, sequence)| !sequence).map(|(t, _)| t)
}

impl Scope<'_> {
    fn given(&self, arg: &Argument) -> Encoded<Term> {
        Ok(match arg {
            Argument::Number(n) => Term::Int(self.integer(n)?),
            Argument::Truth(t) => Term::Bool(self.holds(t)?),
            Argument::Value(v) => match self.value(v)? {
                Term::Bv(_) => return Err("bits in a definition that uses itself".into()),
                term => term,
            },
        })
    }

    /// The value of a definition that uses itself.
    pub(crate) fn applied(&self, it: &Applied) -> Encoded<Dynamic> {
        let slots = it.args.iter().map(|a| self.given(a)).collect::<Encoded<Vec<_>>>()?;
        let function = self.function(&it.of, &slots);
        self.used(Frame { function, slots: slots.into() })
    }

    /// The definition that is being read, with something else.
    pub(crate) fn again(&self, args: &[Argument]) -> Encoded<Dynamic> {
        let args = args.iter().map(|a| self.given(a)).collect::<Encoded<Vec<_>>>()?;
        let frame = self.frames.borrow().last().expect("resolved").clone();
        let mut args = args.into_iter();
        let old = frame.function.of.slots.iter().zip(&*frame.slots);
        let slots: Vec<Term> = old
            .map(|(slot, old)| match slot {
                Slot::Pointer(_) | Slot::Size => old.clone(),
                _ => args.next().expect("resolved"),
            })
            .collect();
        let frame = Frame { slots: slots.into(), ..frame };
        if let Some(calls) = &self.calls {
            calls.borrow_mut().push((encode::all(&self.path.borrow()), frame.clone()));
        }
        self.used(frame)
    }

    fn function(&self, of: &Arc<Recursive>, slots: &[Term]) -> Rc<Function> {
        let mut sequences = vec![];
        for (n, slot) in of.slots.iter().enumerate() {
            if let Slot::Pointer(when) = slot {
                let Term::Int(size) = &slots[n + 1] else { unreachable!("a size") };
                sequences.push(Sequence {
                    pointer: slots[n].pointer().clone(),
                    size: size.clone(),
                    memory: self.memory(*when).clone(),
                });
            }
        }
        let known = self
            .symbols
            .uses
            .borrow()
            .functions
            .iter()
            .find(|f| f.of == *of && f.sequences.iter().zip(&sequences).all(|(a, b)| a.is(b)))
            .cloned();
        known.unwrap_or_else(|| {
            let sorts: Vec<Sort> = plain(of, slots).map(|t| dynamic(t).get_sort()).collect();
            let result = match of.body {
                Body::Number(_) => Sort::int(),
                Body::Truth(_) => Sort::bool(),
            };
            let name = self.symbols.name(&of.name);
            let symbol = FuncDecl::new(name, &sorts.iter().collect::<Vec<_>>(), &result);
            let function = Rc::new(Function { of: of.clone(), sequences, symbol });
            self.symbols.uses.borrow_mut().functions.push(function.clone());
            function
        })
    }

    fn used(&self, frame: Frame) -> Encoded<Dynamic> {
        let of = frame.function.of.clone();
        let args: Vec<Dynamic> = plain(&of, &frame.slots).map(dynamic).collect();
        let refs: Vec<&dyn Ast> = args.iter().map(|a| a as &dyn Ast).collect();
        let value = frame.function.symbol.apply(&refs);
        if self.calls.is_some() {
            return Ok(value);
        }
        let inside = self.frames.borrow().iter().filter(|f| f.function.of.name == of.name).count();
        if self.frames.borrow().is_empty() {
            self.compare(&frame.function, &args, &value)?;
        }
        if self.symbols.uses.borrow().filled.contains(&value) {
            return Ok(value);
        }
        // Each one that is filled in has so many others inside.
        let more = again_count(&of).max(1);
        let mut deepest = self.symbols.unfold.saturating_sub(1).max(1) as usize;
        if more > 1 {
            let most = std::iter::successors(Some(1usize), |n| n.checked_mul(more));
            deepest = deepest.min(most.take_while(|n| *n <= FILLED).count().max(2) - 1);
        }
        // Each one takes some of the stack, too.
        deepest = deepest.min((DEEPEST / of.depth.max(1)).max(1) as usize);
        if inside >= deepest {
            let here = encode::all(&self.path.borrow());
            self.symbols.uses.borrow_mut().open.push(here);
            return Ok(value);
        }
        self.symbols.uses.borrow_mut().filled.insert(value.clone());
        self.frames.borrow_mut().push(frame);
        let says = self.apart(|| {
            Ok(match &of.body {
                Body::Number(n) => value.as_int().expect("an integer").eq(self.integer(n)?),
                Body::Truth(t) => value.as_bool().expect("a truth value").iff(self.holds(t)?),
            })
        });
        self.frames.borrow_mut().pop();
        let (says, needs) = says?;
        debug_assert_eq!(needs.as_bool(), Some(true), "sequences are always there");
        self.symbols.learn(says);
        Ok(value)
    }

    /// A definition says the same about sequences with the same bytes. Said
    /// without quantifiers: if the values differ, some byte does.
    fn compare(&self, function: &Rc<Function>, args: &[Dynamic], value: &Dynamic) -> Encoded<()> {
        let others: Vec<(Rc<Function>, Vec<Dynamic>, Dynamic)> = {
            let uses = self.symbols.uses.borrow();
            if uses.written.iter().any(|u| u.value == *value) {
                return Ok(());
            }
            let others = uses.written.iter().filter(|u| {
                u.function.of.name == function.of.name && !Rc::ptr_eq(&u.function, function)
            });
            others.map(|u| (u.function.clone(), u.args.clone(), u.value.clone())).collect()
        };
        for (other, others_args, others_value) in others {
            let mut all: Vec<Bool> = args.iter().zip(&others_args).map(|(a, b)| a.eq(b)).collect();
            let mut some = vec![value.eq(&others_value)];
            for (a, b) in function.sequences.iter().zip(&other.sequences) {
                all.push(a.size.eq(&b.size));
                let place = Int::fresh_const("differs");
                let byte = |s: &Sequence| s.memory.byte(&s.pointer, &place, self.symbols);
                let differ = byte(a)?.eq(byte(b)?).not();
                some.push(Bool::and(&[&place.ge(0), &place.lt(&a.size), &differ]));
            }
            self.symbols.learn(encode::all(&all).implies(Bool::or(&some)));
        }
        let new = Use { function: function.clone(), args: args.to_vec(), value: value.clone() };
        self.symbols.uses.borrow_mut().written.push(new);
        Ok(())
    }
}

/// Proves that a definition comes to an end, whatever it is given: each time
/// that it uses itself, what decreases was not negative and gets smaller.
pub(crate) fn ends(
    package: &Package,
    of: &Arc<Recursive>,
    options: &Options,
) -> Result<(), String> {
    // What the definition says is not known here, or a wrong one would prove
    // itself.
    let symbols = Symbols::new(package, true);
    let calls = Calls::default();
    let fails = {
        let mut scope = Scope::new(&symbols, &[]);
        scope.calls = Some(&calls);
        let slots = of.slots.iter().map(|slot| {
            Ok(match slot {
                Slot::Number | Slot::Size => Term::Int(Int::fresh_const("given")),
                Slot::Truth => Term::Bool(Bool::fresh_const("given")),
                Slot::Fixed(width) => Term::fresh("given", &Type::Bv(*width), &symbols)?,
                Slot::Pointer(Moment::Before | Moment::After) => {
                    Term::Ptr(Pointer::fresh("given", &symbols))
                }
            })
        });
        let slots = slots.collect::<Encoded<Vec<Term>>>()?;
        let function = scope.function(of, &slots);
        let measure = |frame: Frame| {
            scope.frames.borrow_mut().push(frame);
            let measure = scope.integer(&of.decreases);
            scope.frames.borrow_mut().pop();
            measure
        };
        let frame = Frame { function, slots: slots.into() };
        let before = measure(frame.clone())?;
        scope.frames.borrow_mut().push(frame);
        match &of.body {
            Body::Number(n) => drop(scope.integer(n)?),
            Body::Truth(t) => drop(scope.holds(t)?),
        }
        scope.frames.borrow_mut().pop();
        let used = calls.take();
        let mut fails = vec![];
        for (when, frame) in used {
            let closer = Bool::and(&[before.ge(0), measure(frame)?.lt(&before)]);
            fails.push(Bool::and(&[when, closer.not()]));
        }
        encode::any(&fails)
    };
    let facts = symbols.facts();
    let query = Query::new(facts.iter().chain([&fails]));
    let sure = match query.ask(options.limits) {
        Answer::Unsatisfiable if options.cross_check => {
            matches!(query.ask_cvc5(options.limits), Ok(Some(false)))
        }
        answer => matches!(answer, Answer::Unsatisfiable),
    };
    match sure {
        true => Ok(()),
        false => Err(format!(
            "the definition `{}` uses itself, and it is not proved that what `decreases` gets \
             smaller each time and stops at 0",
            of.name
        )),
    }
}
