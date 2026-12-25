//! Proves that two versions of a function behave the same for all inputs.
//!
//! They must end the same way, with equal values. An input for which the old
//! version fails one of its checks has no behavior to preserve, so it is left
//! out; one for which only the new version fails is a difference.

use stemma_core::ast::*;
use stemma_solver::z3::ast::Bool;
use stemma_solver::{Answer, Query};

use crate::check::{Counterexample, Options, inputs, whole};
use crate::contract::{Contracts, has_pointer};
use crate::execute::{Execution, Exits, Loops, Unsupported};
use crate::interpret::{End, Interpreter};
use crate::memory::Memory;
use crate::symbols::Symbols;

#[derive(Debug, Clone)]
pub enum Difference {
    /// The same for every input for which the old version passes its checks.
    Equivalent,
    Differs {
        /// With the end of the new version.
        inputs: Counterexample,
        old: End,
    },
    Unknown(String),
    Unsupported(Unsupported),
}

pub fn diff(old: (&Package, &Program), new: (&Package, &Program), options: &Options) -> Difference {
    match compare(old, new, options) {
        Ok(difference) => difference,
        Err(unsupported) => Difference::Unsupported(unsupported),
    }
}

fn compare(
    old: (&Package, &Program),
    new: (&Package, &Program),
    options: &Options,
) -> Result<Difference, Unsupported> {
    let cannot = |instance: &str, reason: String| Unsupported {
        reason,
        instance: instance.into(),
        source: None,
    };
    let types = |(package, p): (&Package, &Program)| {
        let mut all: Vec<Type> = p.params.iter().map(|p| p.ty.clone()).collect();
        all.push(p.returns.clone());
        (all.iter().map(|t| layout(package, t)).collect::<Vec<_>>(), all)
    };
    if types(old) != types(new) {
        return Err(cannot(&new.1.instance, "its parameters or result have other types".into()));
    }
    for (package, program) in [old, new] {
        let own = |g: &&Gap| g.instance.as_ref() == Some(&program.instance);
        if let Some(gap) = package.gaps.iter().find(own) {
            let reason = format!("{}: {}", gap.reason, gap.explanation);
            return Err(cannot(&program.instance, reason));
        }
    }

    // A contract can leave open what a function returns, which is no help here.
    let none = Contracts::new();
    let mut all = old.1.params.iter().map(|p| &p.ty).chain([&old.1.returns]);
    if all.any(|ty| has_pointer(old.0, ty)) {
        return Err(cannot(&new.1.instance, "it is given a pointer or returns one".into()));
    }
    let whole = [old, new].iter().any(|(package, program)| whole(package, program, &none));
    let (a, b) = (Symbols::new(old.0, whole), Symbols::new(new.0, whole));
    let args = inputs(&a, old.1)?.terms;
    let always = Bool::from_bool(true);
    let mut a = Execution::new(&a, &none, options, Loops::Refuse);
    let old_exits = a.run(old.1, args.clone(), always.clone(), Memory::default())?;
    let mut b = Execution::new(&b, &none, options, Loops::Refuse);
    let new_exits = b.run(new.1, args.clone(), always, Memory::default())?;
    for (execution, program) in [(&a, old.1), (&b, new.1)] {
        if !execution.choices.is_empty() {
            return Err(cannot(&program.instance, "it uses arbitrary values".into()));
        }
        if !execution.assumptions.is_empty() {
            return Err(cannot(&program.instance, "it relies on assumptions".into()));
        }
    }

    let differ = outcomes_differ(&old_exits, &new_exits);
    let general = [a.symbols.facts(), b.symbols.facts()].concat();
    let mut queries: Vec<Vec<&Bool>> = vec![];
    for o in &b.obligations {
        let known = general.iter().chain(&a.facts).chain(&b.facts[..o.facts]);
        queries.push(known.chain([&o.fails]).collect());
    }
    queries.push(general.iter().chain(&a.facts).chain(&b.facts).chain([&differ]).collect());

    for query in queries {
        let model = match Query::new(query).ask(options.limits) {
            Answer::Unsatisfiable => continue,
            Answer::Unknown(reason) => return Ok(Difference::Unknown(reason)),
            Answer::Satisfiable(model) => model,
        };
        let Some(values) = args.iter().map(|a| a.value(&model)).collect::<Option<Vec<_>>>() else {
            let reason = "the solver's counterexample could not be read";
            return Ok(Difference::Unknown(reason.into()));
        };
        let old_end = Interpreter::new(old.0).run(old.1, values.clone());
        let new_end = Interpreter::new(new.0).run(new.1, values.clone());
        if old_end == new_end || matches!(old_end, End::Failed { .. }) {
            return Ok(Difference::Unknown(format!(
                "internal error: the solver's difference ends with {old_end:?} and {new_end:?}"
            )));
        }
        let inputs = new.1.params.iter().cloned().zip(values).collect();
        let inputs = Counterexample { inputs, choices: vec![], end: new_end };
        return Ok(Difference::Differs { inputs, old: old_end });
    }
    Ok(Difference::Equivalent)
}

/// A record's fields, so that two records of one name are only equal if they
/// have the same contents.
fn layout(package: &Package, ty: &Type) -> Vec<(String, Type)> {
    let Type::Rec(name) = ty else { return vec![] };
    let def = package.types.iter().find(|t| t.name == *name).expect("validated");
    let inner = def.fields.iter().flat_map(|f| layout(package, &f.ty));
    def.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).chain(inner).collect()
}

fn outcomes_differ(old: &Exits, new: &Exits) -> Bool {
    let no = Bool::from_bool(false);
    let mut differences = vec![];
    match (&old.returned, &new.returned) {
        (Some((a, x, _)), Some((b, y, _))) => {
            differences.push(a.eq(b).not());
            differences.push(Bool::and(&[a, b, &x.equals(y).not()]));
        }
        (Some((a, ..)), None) | (None, Some((a, ..))) => differences.push(a.clone()),
        (None, None) => {}
    }
    let when = |exits: &Exits, kind: &str| {
        let these = exits.raised.iter().filter(|r| r.kind == kind).map(|r| r.when.clone());
        Bool::or(&these.chain([no.clone()]).collect::<Vec<_>>())
    };
    for r in old.raised.iter().chain(&new.raised) {
        differences.push(when(old, &r.kind).eq(when(new, &r.kind)).not());
    }
    for a in &old.raised {
        for b in new.raised.iter().filter(|b| b.kind == a.kind) {
            // Payload types agree within a package, not always between two.
            let equal =
                match std::mem::discriminant(&a.payload) == std::mem::discriminant(&b.payload) {
                    true => a.payload.equals(&b.payload),
                    false => no.clone(),
                };
            differences.push(Bool::and(&[&a.when, &b.when, &equal.not()]));
        }
    }
    crate::encode::any(&differences)
}
