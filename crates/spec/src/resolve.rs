//! Gives names their meaning and checks types.
//!
//! Core's fixed-width integers have no sign. A parameter gets one from the type
//! in the contract. A field has none, so a contract has to say how to read it,
//! by passing it to a typed parameter or writing `uint32(…)`.

use std::collections::HashMap;
use std::sync::Arc;

use num_bigint::BigInt;
use stemma_core::ast::{Package, Program, SymbolKind, Type, TypeDef, View};
use stemma_core::graph;

use crate::checked::{self, Number, Sequence, Truth, Value};
use crate::parse::fixed_width;
use crate::syntax::{
    Arithmetic, Comparison, Contract, Define, Expr, ExprKind, Item, Loop, Outcome, Param, Sum, When,
};
use crate::{Place, Result, error, limits};

/// The definitions that contracts can use, by name.
#[derive(Default)]
pub struct Definitions<'a>(HashMap<&'a str, &'a Define>);

impl<'a> Definitions<'a> {
    pub fn new(items: impl IntoIterator<Item = &'a Item>) -> Result<Self> {
        let mut all = HashMap::new();
        for item in items {
            if let Item::Define(d) = item
                && all.insert(d.name.as_str(), d).is_some()
            {
                return error(d.at, format!("`{}` is defined twice", d.name));
            }
        }
        Ok(Definitions(all))
    }

    pub fn get(&self, name: &str) -> Option<&'a Define> {
        self.0.get(name).copied()
    }

    /// The definitions an item depends on, directly or through others, sorted
    /// by name. A parameter can share the name of a definition only if that one
    /// takes arguments, so the number of arguments tells them apart.
    pub fn reached(&self, item: &'a Item) -> Vec<&'a Define> {
        let used = |uses: Vec<(&str, usize)>| -> Vec<&'a Define> {
            let defined = uses.into_iter().filter_map(|(n, args)| Some((self.get(n)?, args)));
            defined.filter(|(d, args)| d.params.len() == *args).map(|(d, _)| d).collect()
        };
        let mut found: HashMap<&str, &'a Define> = HashMap::new();
        let mut waiting = used(item.uses());
        while let Some(d) = waiting.pop() {
            if found.insert(&d.name, d).is_none() {
                waiting.extend(used(d.uses()));
            }
        }
        let mut all: Vec<_> = found.into_values().collect();
        all.sort_by(|a, b| a.name.cmp(&b.name));
        all
    }
}

/// Checks a definition on its own, whether or not a contract uses it.
pub fn definition(d: &Define, definitions: &Definitions, package: &Package) -> Result<()> {
    let mut resolver = Resolver { definitions, package, active: vec![&d.name], sums: 0 };
    let mut scope = Scope::default();
    for (i, p) in d.params.iter().enumerate() {
        let ty = resolver.written(p)?;
        scope.add(p.at, &p.name, resolver.typed(Value::Param(i), &ty), definitions)?;
    }
    resolver.expr(&d.value, &scope)?;
    Ok(())
}

/// Whether the package has a function of this name.
pub fn knows(package: &Package, function: &str) -> bool {
    package.symbols.iter().any(|s| s.kind == SymbolKind::Function && s.name == function)
}

/// The programs that a contract is about, each with the contract in its terms.
/// None if the package has the function but could not translate it.
pub fn contract(
    c: &Contract,
    definitions: &Definitions,
    package: &Package,
) -> Result<Vec<checked::Contract>> {
    let symbols = symbols(c.at, &c.function, package)?;

    // What is known of each function: its parameters and result.
    type Signature<'a> = (&'a str, &'a str, Vec<(Option<&'a str>, &'a Type)>, &'a Type);
    let mut functions: Vec<Signature> = vec![];
    for p in &package.programs {
        // Two views of one function have the same signature.
        let twice = p.view == View::Safety
            && package
                .programs
                .iter()
                .any(|o| o.instance == p.instance && o.view == View::Contract);
        if symbols.contains(&p.symbol.as_str()) && !twice {
            let params = p.params.iter().map(|v| (v.source_name.as_deref(), &v.ty)).collect();
            functions.push((&p.instance, &p.symbol, params, &p.returns));
        }
    }
    for d in &package.declarations {
        if symbols.contains(&d.symbol.as_str()) {
            let params = d.params.iter().map(|ty| (None, ty)).collect();
            functions.push((&d.instance, &d.symbol, params, &d.returns));
        }
    }

    let mut found: Vec<(&str, checked::Contract)> = vec![];
    let mut mismatch = None;
    for (instance, symbol, params, returns) in &functions {
        let mut resolver = Resolver { definitions, package, active: vec![], sums: 0 };
        match resolver.params(c.at, &c.function, &c.params, symbol, params) {
            Err(e) => mismatch = mismatch.or(Some(e)),
            Ok(scope) => {
                found.push((symbol, resolver.contract(c, scope, instance, params, returns)?));
            }
        }
    }
    if let Some((first, _)) = found.first()
        && found.iter().any(|(symbol, _)| symbol != first)
    {
        return error(
            c.at,
            format!("the code has several functions `{}` with these parameters", c.function),
        );
    }
    match mismatch {
        // An instance with other types is another function of the same template.
        Some(e) if found.is_empty() => Err(e),
        _ => Ok(found.into_iter().map(|(_, c)| c).collect()),
    }
}

/// The IDs of the functions with this name.
fn symbols<'p>(at: Place, function: &str, package: &'p Package) -> Result<Vec<&'p str>> {
    let functions = || package.symbols.iter().filter(|s| s.kind == SymbolKind::Function);
    let found: Vec<&str> =
        functions().filter(|s| s.name == function).map(|s| s.id.as_str()).collect();
    if found.is_empty() {
        let near = functions()
            .find(|s| ends_with_name(&s.name, function) || ends_with_name(function, &s.name));
        let hint = near.map(|s| format!("; did you mean `{}`?", s.name)).unwrap_or_default();
        return error(at, format!("the code has no function `{function}`{hint}"));
    }
    Ok(found)
}

/// The loops that these claims are about: one for each program made from the
/// function. None if the package could not translate it.
pub fn loops(l: &Loop, definitions: &Definitions, package: &Package) -> Result<Vec<checked::Loop>> {
    let symbols = symbols(l.at, &l.function, package)?;
    let mut found: Vec<(&str, checked::Loop)> = vec![];
    let mut mismatch = None;
    for p in package.programs.iter().filter(|p| symbols.contains(&p.symbol.as_str())) {
        // Claims are about the program that the contract is proved of too.
        let views = package.programs.iter().filter(|o| o.instance == p.instance);
        if p.view == View::Safety && views.count() > 1 {
            continue;
        }
        let params: Vec<_> = p.params.iter().map(|v| (v.source_name.as_deref(), &v.ty)).collect();
        let mut resolver = Resolver { definitions, package, active: vec![], sums: 0 };
        let scope = match resolver.params(l.at, &l.function, &l.params, &p.symbol, &params) {
            Err(e) => {
                mismatch = mismatch.or(Some(e));
                continue;
            }
            Ok(scope) => scope,
        };
        // In the order they are written.
        let mut written: Vec<_> = package
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Loop && s.owner.as_ref() == Some(&p.symbol))
            .collect();
        written.sort_by_key(|s| (&s.location.file, s.location.begin));
        let Some(symbol) = written.get(l.number as usize - 1) else {
            let message = match written.len() {
                0 => format!("`{}` has no loops", l.function),
                1 => format!("`{}` has only one loop", l.function),
                n => format!("`{}` has only {n} loops", l.function),
            };
            return error(l.at, message);
        };
        let Some(head) = p.blocks.iter().position(|b| b.loop_id.as_ref() == Some(&symbol.id))
        else {
            let message = format!("the compiled code of `{}` does not have this loop", l.function);
            return error(l.at, message);
        };
        let scope = resolver.inside(l, p, head, scope)?;
        let keeps = l.keeps.iter().map(|e| {
            let truth = resolver.truth(e, &scope)?;
            no_readable(e.at, &truth)?;
            Ok((e.at, truth))
        });
        let one = checked::Loop {
            instance: p.instance.clone(),
            id: symbol.id.clone(),
            function: l.function.clone(),
            number: l.number,
            at: l.at,
            keeps: keeps.collect::<Result<_>>()?,
        };
        found.push((&p.symbol, one));
    }
    if let Some((first, _)) = found.first()
        && found.iter().any(|(symbol, _)| symbol != first)
    {
        return error(
            l.at,
            format!("the code has several functions `{}` with these parameters", l.function),
        );
    }
    match mismatch {
        Some(e) if found.is_empty() => Err(e),
        _ => Ok(found.into_iter().map(|(_, l)| l).collect()),
    }
}

/// A caller can be asked to have written some bytes, but no code can test it.
fn no_readable(at: Place, t: &Truth) -> Result<()> {
    fn number(n: &Number) -> bool {
        match n {
            Number::Constant(_) | Number::Bound(_) => false,
            Number::Of { value: v, .. } | Number::Unbounded(v) => value(v),
            Number::Add(a, b) | Number::Subtract(a, b) | Number::Multiply(a, b) => {
                number(a) || number(b)
            }
            Number::Divide(a, _) | Number::Remainder(a, _) => number(a),
            Number::If(t, a, b) => truth(t) || number(a) || number(b),
            Number::Sum { count, value, .. } => number(count) || number(value),
        }
    }
    fn value(v: &Value) -> bool {
        match v {
            Value::Param(_) | Value::Result | Value::Local(_) | Value::Held(..) => false,
            Value::Element(s, n) => value(&s.pointer) || number(&s.size) || number(n),
            Value::Field(v, _) => value(v),
            Value::Truth(t) => truth(t),
            Value::Wrap(_, n) | Value::Whole(n) => number(n),
        }
    }
    fn truth(t: &Truth) -> bool {
        match t {
            Truth::Constant(_) => false,
            Truth::Of(v) => value(v),
            Truth::Not(a) => truth(a),
            Truth::And(a, b) | Truth::Or(a, b) => truth(a) || truth(b),
            Truth::Same(a, b) => value(a) || value(b),
            Truth::Compare(_, a, b) => number(a) || number(b),
            Truth::Readable(..) => true,
        }
    }
    match truth(t) {
        true => error(
            at,
            "`readable` can only stand after `requires`, by itself or joined to others with `and`",
        ),
        false => Ok(()),
    }
}

/// Whether `full` is `name` with something in front, such as a namespace.
fn ends_with_name(full: &str, name: &str) -> bool {
    full.strip_suffix(name).is_some_and(|front| {
        !front.ends_with(|c: char| c.is_alphanumeric() || c == '_') && !name.is_empty()
    })
}

/// A type as a spec sees it.
#[derive(Debug, Clone, PartialEq)]
enum Ty {
    Bool,
    Number,
    Fixed {
        signed: bool,
        width: u32,
    },
    Record(String),
    /// Of numbers of 8 bits without a sign.
    Sequence,
    Pointer,
}

/// An expression with its type, and how large it is with everything filled in.
#[derive(Debug, Clone)]
struct Typed {
    kind: Kind,
    size: Size,
}

#[derive(Debug, Clone, Copy)]
struct Size {
    parts: u64,
    depth: u32,
    /// Bits that hold every value, if it is a number.
    bits: u64,
}

const ONE: Size = Size { parts: 1, depth: 1, bits: 0 };

#[derive(Debug, Clone)]
enum Kind {
    Truth(Truth),
    Number(Number),
    Fixed {
        signed: bool,
        width: u32,
        value: Value,
    },
    /// An integer from the program that nothing gave a sign yet.
    Bits {
        width: u32,
        value: Value,
    },
    Record {
        name: String,
        value: Value,
    },
    Sequence(Arc<Sequence>),
    Pointer(Value),
}

impl Kind {
    fn describe(&self) -> String {
        match self {
            Kind::Truth(_) => "a truth value".into(),
            Kind::Number(_) => "a number".into(),
            Kind::Fixed { signed, width, .. } => {
                format!("`{}int{width}`", if *signed { "" } else { "u" })
            }
            Kind::Bits { width, .. } => {
                format!(
                    "an integer of {width} bits without a sign (`uint{width}(…)` and \
                     `int{width}(…)` give it one)"
                )
            }
            Kind::Record { .. } => "an object".into(),
            Kind::Sequence(_) => "a sequence".into(),
            Kind::Pointer(_) => "a pointer".into(),
        }
    }
}

#[derive(Default)]
struct Scope<'s> {
    names: Vec<(&'s str, Typed)>,
    /// In a loop: the parameters as they were at the start.
    old: Option<Vec<(&'s str, Typed)>>,
}

impl<'s> Scope<'s> {
    fn add(&mut self, at: Place, name: &'s str, value: Typed, all: &Definitions) -> Result<()> {
        if self.names.iter().any(|(n, _)| *n == name) {
            return error(at, format!("`{name}` has a meaning here already"));
        }
        if all.get(name).is_some_and(|d| d.params.is_empty()) {
            return error(at, format!("`{name}` is also the name of a definition"));
        }
        self.names.push((name, value));
        Ok(())
    }
}

struct Resolver<'a, 'd> {
    definitions: &'d Definitions<'a>,
    package: &'d Package,
    /// The definitions being filled in, to find circles.
    active: Vec<&'d str>,
    /// How many sums have got a number so far.
    sums: u32,
}

impl<'a: 'd, 'd> Resolver<'a, 'd> {
    // Contracts

    fn params<'c>(
        &self,
        at: Place,
        function: &str,
        named: &'c [Param],
        symbol: &str,
        params: &[(Option<&str>, &Type)],
    ) -> Result<Scope<'c>> {
        if named.len() != params.len() {
            let message = format!(
                "`{function}` has {} parameters, but the contract names {}",
                params.len(),
                named.len()
            );
            return error(at, message);
        }
        let mut scope = Scope::default();
        for (i, (p, (name, ty))) in named.iter().zip(params).enumerate() {
            // Other names are fine, but not the names of other parameters.
            if *name != Some(&p.name) && params.iter().any(|(n, _)| *n == Some(&p.name)) {
                return error(p.at, format!("`{}` is a different parameter in the code", p.name));
            }
            let written = match ty {
                Type::Ptr => self.pointer(p, symbol)?,
                _ => self.written(p)?,
            };
            let fits = match (&written, ty) {
                (Ty::Bool, Type::Bool) | (Ty::Number, Type::Int) => true,
                (Ty::Fixed { width, .. }, Type::Bv(actual)) => width == actual,
                (Ty::Record(name), Type::Rec(actual)) => name == actual,
                (Ty::Pointer, Type::Ptr) => true,
                _ => false,
            };
            if !fits {
                let actual = self.show(ty);
                return error(
                    p.at,
                    format!("`{}` is {actual} in the code, not `{}`", p.name, p.ty),
                );
            }
            let value = self.typed(Value::Param(i), &written);
            scope.add(p.at, &p.name, value, self.definitions)?;
        }
        Ok(scope)
    }

    /// How a pointer type is written is up to the source language, so it only
    /// has to be written as in the code.
    fn pointer(&self, p: &Param, symbol: &str) -> Result<Ty> {
        let plain = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
        let found = self.package.symbols.iter().find(|s| s.id == symbol);
        let signature = found.map_or("", |s| &s.signature);
        match plain(signature).contains(&plain(&p.ty)) {
            true => Ok(Ty::Pointer),
            false => error(
                p.at,
                format!("`{}` is a pointer in the code, not `{}`: `{signature}`", p.name, p.ty),
            ),
        }
    }

    /// The names in a loop: the parameters and variables as they are now.
    fn inside<'c>(
        &mut self,
        l: &'c Loop,
        program: &'c Program,
        head: usize,
        params: Scope<'c>,
    ) -> Result<Scope<'c>> {
        let next = graph::successors(program);
        let body = graph::loop_body(&next, &graph::in_order(&next), head);
        let mentioned: Vec<String> =
            body.iter().map(|b| format!("{:?}", program.blocks[*b])).collect();
        let locals = |name: &str| {
            let all: Vec<_> =
                program.locals.iter().filter(|v| v.source_name.as_deref() == Some(name)).collect();
            // Different variables can have one name.
            let quoted = |v: &str| format!("{v:?}");
            let used: Vec<_> = all
                .iter()
                .copied()
                .filter(|v| mentioned.iter().any(|b| b.contains(&quoted(&v.name))))
                .collect();
            if used.is_empty() { all } else { used }
        };
        let mut scope = Scope::default();
        for (p, (name, given)) in l.params.iter().zip(&params.names) {
            let own = program.params[scope.names.len()].source_name.as_deref().unwrap_or(name);
            let now = match (&locals(own)[..], &given.kind) {
                ([], _) => given.clone(),
                ([v], Kind::Record { name, .. }) if v.ty == Type::Ptr => {
                    let value = Value::Held(v.name.clone(), name.clone());
                    Typed { kind: Kind::Record { name: name.clone(), value }, size: ONE }
                }
                ([v], _) => {
                    let ty = match v.ty {
                        Type::Ptr => Ty::Pointer,
                        _ => self.written(p)?,
                    };
                    self.typed(Value::Local(v.name.clone()), &ty)
                }
                _ => return error(p.at, format!("the code has several variables `{own}`")),
            };
            scope.add(p.at, name, now, self.definitions)?;
        }
        for v in &program.locals {
            let Some(name) = v.source_name.as_deref() else { continue };
            let taken = scope.names.iter().any(|(n, _)| *n == name)
                || self.definitions.get(name).is_some_and(|d| d.params.is_empty());
            let [one] = locals(name)[..] else { continue };
            if taken || one.name != v.name {
                continue;
            }
            let value = Value::Local(v.name.clone());
            let kind = match &v.ty {
                Type::Bool => Kind::Truth(Truth::Of(value.into())),
                Type::Bv(width) => Kind::Bits { width: *width, value },
                Type::Int => Kind::Number(Number::Unbounded(value.into())),
                Type::Ptr => Kind::Pointer(value),
                _ => continue,
            };
            scope.names.push((name, Typed { kind, size: ONE }));
        }
        scope.old = Some(params.names);
        for one in &l.lets {
            let value = self.expr(&one.value, &scope)?;
            scope.add(one.at, &one.name, value, self.definitions)?;
        }
        Ok(scope)
    }

    fn contract<'c>(
        &mut self,
        c: &'c Contract,
        mut scope: Scope<'c>,
        instance: &str,
        params: &[(Option<&str>, &Type)],
        returns: &Type,
    ) -> Result<checked::Contract> {
        for l in &c.lets {
            let value = self.expr(&l.value, &scope)?;
            scope.add(l.at, &l.name, value, self.definitions)?;
        }
        let mut requires: Vec<(Place, Truth)> = vec![];
        for e in &c.requires {
            let truth = self.truth(e, &scope)?;
            if no_readable(e.at, &truth).is_ok() {
                requires.push((e.at, truth));
                continue;
            }
            // What is joined by `and` is required one by one.
            let mut waiting = vec![truth];
            while let Some(t) = waiting.pop() {
                match t {
                    Truth::And(a, b) => waiting.extend([(*b).clone(), (*a).clone()]),
                    Truth::Of(v) if matches!(&*v, Value::Truth(_)) => {
                        let Value::Truth(t) = &*v else { unreachable!() };
                        waiting.push(t.clone());
                    }
                    t @ Truth::Readable(..) => requires.push((e.at, t)),
                    t => {
                        no_readable(e.at, &t)?;
                        requires.push((e.at, t));
                    }
                }
            }
        }
        let mut cases: Vec<checked::Case> = vec![];
        for case in &c.cases {
            let when = match &case.when {
                When::Always => Truth::Constant(true),
                When::If(e) => {
                    let when = self.truth(e, &scope)?;
                    no_readable(e.at, &when)?;
                    when
                }
                When::Otherwise => {
                    let earlier = cases.iter().map(|c| c.when.clone());
                    let any = earlier.reduce(|a, b| Truth::Or(a.into(), b.into()));
                    Truth::Not(any.expect("parsed").into())
                }
            };
            let outcome = match &case.outcome {
                Outcome::Unspecified => checked::Outcome::Unspecified,
                Outcome::Raises(kind) => self.raises(case.at, kind, instance)?,
                Outcome::Returns(e) => {
                    let value = self.expr(e, &scope)?;
                    let value = self.result(e.at, value, returns)?;
                    no_readable(e.at, &Truth::Of(value.clone().into()))?;
                    checked::Outcome::Returns(value)
                }
                Outcome::Such(name, e) => {
                    let kind = match returns {
                        Type::Bool => Kind::Truth(Truth::Of(Value::Result.into())),
                        Type::Bv(width) => Kind::Bits { width: *width, value: Value::Result },
                        Type::Int => Kind::Number(Number::Unbounded(Value::Result.into())),
                        Type::Rec(name) => {
                            Kind::Record { name: name.clone(), value: Value::Result }
                        }
                        ty => {
                            let message = format!("the function returns {}", self.show(ty));
                            return error(case.at, message);
                        }
                    };
                    let given = scope.names.len();
                    scope.add(case.at, name, Typed { kind, size: ONE }, self.definitions)?;
                    let truth = self.truth(e, &scope)?;
                    scope.names.truncate(given);
                    no_readable(e.at, &truth)?;
                    checked::Outcome::Such(truth)
                }
            };
            cases.push(checked::Case { at: case.at, when, outcome });
        }
        let names = c.params.iter().zip(params);
        Ok(checked::Contract {
            instance: instance.into(),
            function: c.function.clone(),
            at: c.at,
            params: names
                .map(|(p, (_, ty))| checked::Param { name: p.name.clone(), ty: (*ty).clone() })
                .collect(),
            returns: returns.clone(),
            requires,
            cases,
            assumed: c.assumed.clone(),
        })
    }

    fn raises(&self, at: Place, kind: &str, instance: &str) -> Result<checked::Outcome> {
        let programs = self.package.programs.iter().filter(|p| p.instance == instance);
        let mut declared: Vec<&str> =
            programs.flat_map(|p| &p.raises).map(|r| r.kind.as_str()).collect();
        for d in self.package.declarations.iter().filter(|d| d.instance == instance) {
            declared.extend(d.raises.iter().map(|r| r.kind.as_str()));
        }
        if declared.contains(&kind) {
            return Ok(checked::Outcome::Raises(kind.into()));
        }
        let known = match declared.is_empty() {
            true => "it never raises anything".to_string(),
            false => format!("it can raise `{}`", declared.join("`, `")),
        };
        error(at, format!("the function does not raise `{kind}`: {known}"))
    }

    fn result(&self, at: Place, value: Typed, ty: &Type) -> Result<Value> {
        let shown = value.kind.describe();
        let wrong =
            || error(at, format!("the function returns {}, but this is {shown}", self.show(ty)));
        Ok(match (value.kind, ty) {
            (Kind::Truth(t), Type::Bool) => Value::Truth(t),
            (Kind::Fixed { width, value, .. } | Kind::Bits { width, value }, Type::Bv(w))
                if width == *w =>
            {
                value
            }
            // A plain number fits if some reading of the bits gives it.
            (Kind::Number(Number::Constant(n)), Type::Bv(w)) => {
                let (low, high) = (range(true, *w).0, range(false, *w).1);
                if n < low || n > high {
                    return error(at, format!("{n} does not fit {}", self.show(ty)));
                }
                Value::Wrap(*w, Number::Constant(n))
            }
            (Kind::Number(_), Type::Bv(w)) => {
                let message = format!(
                    "this number can have any size; write `uint{w}(…)` or `int{w}(…)` to say \
                     how it becomes the function's result"
                );
                return error(at, message);
            }
            (Kind::Number(n), Type::Int) => Value::Whole(n),
            (Kind::Fixed { signed, width, value }, Type::Int) => {
                Value::Whole(Number::Of { signed, width, value: value.into() })
            }
            (Kind::Record { name, value }, Type::Rec(wanted)) if name == *wanted => value,
            _ => return wrong(),
        })
    }

    // Types

    /// The type a spec writes for a parameter.
    fn written(&self, p: &Param) -> Result<Ty> {
        if let Some((signed, width)) = fixed_width(&p.ty) {
            return Ok(Ty::Fixed { signed, width });
        }
        match p.ty.as_str() {
            "bool" => return Ok(Ty::Bool),
            "int" => return Ok(Ty::Number),
            _ => {}
        }
        if let ["sequence", "of", element] = p.ty.split_whitespace().collect::<Vec<_>>()[..] {
            return match element {
                "uint8" => Ok(Ty::Sequence),
                _ => error(p.at, "only a `sequence of uint8` can be used so far"),
            };
        }
        let types = || self.package.types.iter().filter(|t| !t.is_object);
        let exact: Vec<&TypeDef> = types().filter(|t| t.source_name == p.ty).collect();
        let found: Vec<&TypeDef> = match exact.is_empty() {
            true => types().filter(|t| ends_with_name(&t.source_name, &p.ty)).collect(),
            false => exact,
        };
        match found[..] {
            [one] => Ok(Ty::Record(one.name.clone())),
            [] => error(p.at, format!("there is no type `{}`", p.ty)),
            [a, b, ..] => {
                let (a, b) = (&a.source_name, &b.source_name);
                error(p.at, format!("`{}` can mean `{a}` or `{b}`", p.ty))
            }
        }
    }

    fn show(&self, ty: &Type) -> String {
        match ty {
            Type::Unit => "nothing".into(),
            Type::Bool => "a `bool`".into(),
            Type::Bv(width) => format!("an integer of {width} bits"),
            Type::Int => "an unbounded integer".into(),
            Type::Rec(name) => {
                let def = self.package.types.iter().find(|t| t.name == *name);
                format!("a `{}`", def.map_or(name, |t| &t.source_name))
            }
            Type::Ptr => "a pointer".into(),
            _ => "a value that specs cannot describe yet".into(),
        }
    }

    fn typed(&self, value: Value, ty: &Ty) -> Typed {
        let kind = match ty {
            Ty::Bool => Kind::Truth(Truth::Of(value.into())),
            Ty::Number => Kind::Number(Number::Unbounded(value.into())),
            Ty::Fixed { signed, width } => Kind::Fixed { signed: *signed, width: *width, value },
            Ty::Record(name) => Kind::Record { name: name.clone(), value },
            Ty::Pointer => Kind::Pointer(value),
            // Only while a definition is looked at by itself.
            Ty::Sequence => Kind::Sequence(
                Sequence { pointer: value.clone(), size: Number::Unbounded(value.into()) }.into(),
            ),
        };
        Typed { kind, size: ONE }
    }

    /// An argument as the type its parameter was given.
    fn convert(&self, at: Place, value: Typed, p: &Param) -> Result<Typed> {
        let ty = self.written(p)?;
        let size = value.size;
        let shown = value.kind.describe();
        let kind = match (value.kind, &ty) {
            (kind @ Kind::Truth(_), Ty::Bool) => kind,
            (kind @ Kind::Number(_), Ty::Number) => kind,
            (Kind::Fixed { signed, width, value }, Ty::Number) => {
                Kind::Number(Number::Of { signed, width, value: value.into() })
            }
            (Kind::Fixed { signed: s, width: w, value }, Ty::Fixed { signed, width })
                if s == *signed && w == *width =>
            {
                Kind::Fixed { signed: s, width: w, value }
            }
            (Kind::Bits { width: w, value }, Ty::Fixed { signed, width }) if w == *width => {
                Kind::Fixed { signed: *signed, width: w, value }
            }
            (Kind::Number(Number::Constant(n)), Ty::Fixed { signed, width }) => {
                let (low, high) = range(*signed, *width);
                if n < low || n > high {
                    return error(at, format!("{n} is not a `{}`", p.ty));
                }
                let value = Value::Wrap(*width, Number::Constant(n));
                Kind::Fixed { signed: *signed, width: *width, value }
            }
            (Kind::Record { name, value }, Ty::Record(wanted)) if name == *wanted => {
                Kind::Record { name, value }
            }
            (kind @ Kind::Sequence(_), Ty::Sequence) => kind,
            _ => {
                return error(
                    at,
                    format!("`{}` has to be a `{}`, but this is {shown}", p.name, p.ty),
                );
            }
        };
        Ok(Typed { kind, size })
    }

    // Expressions

    fn truth(&mut self, e: &Expr, scope: &Scope) -> Result<Truth> {
        Ok(self.sized_truth(e, scope)?.0)
    }

    fn sized_truth(&mut self, e: &Expr, scope: &Scope) -> Result<(Truth, Size)> {
        let value = self.expr(e, scope)?;
        match value.kind {
            Kind::Truth(t) => Ok((t, value.size)),
            other => {
                error(e.at, format!("this has to be true or false, but is {}", other.describe()))
            }
        }
    }

    fn number(&mut self, e: &Expr, scope: &Scope) -> Result<(Number, Size)> {
        let value = self.expr(e, scope)?;
        number(e.at, value)
    }

    fn expr(&mut self, e: &Expr, scope: &Scope) -> Result<Typed> {
        let result = self.unlimited(e, scope)?;
        let size = &result.size;
        if size.parts > limits::PARTS || size.depth > limits::DEPTH {
            return error(e.at, "this is too large once its definitions are filled in");
        }
        if size.bits > limits::BITS {
            return error(e.at, "this number can get too large");
        }
        Ok(result)
    }

    fn unlimited(&mut self, e: &Expr, scope: &Scope) -> Result<Typed> {
        Ok(match &e.kind {
            ExprKind::Number(n) => constant(n.clone()),
            ExprKind::Bool(b) => Typed { kind: Kind::Truth(Truth::Constant(*b)), size: ONE },
            ExprKind::Name(name) => match scope.names.iter().find(|(n, _)| n == name) {
                Some((_, value)) => value.clone(),
                None => match self.definitions.get(name) {
                    Some(d) => self.apply(e.at, d, vec![])?,
                    None => return error(e.at, format!("nothing here is called `{name}`")),
                },
            },
            ExprKind::Field(record, field) => self.field(e.at, record, field, scope)?,
            ExprKind::Call(name, args) => {
                if let Some((signed, width)) = fixed_width(name) {
                    let [arg] = &args[..] else {
                        return error(e.at, format!("`{name}` converts one value"));
                    };
                    return self.wrap(arg, signed, width, scope);
                }
                let Some(d) = self.definitions.get(name) else {
                    if let Some(found) = self.built_in(e.at, name, args, scope)? {
                        return Ok(found);
                    }
                    return error(e.at, format!("there is no definition `{name}`"));
                };
                let mut values = vec![];
                for arg in args {
                    values.push((arg.at, self.expr(arg, scope)?));
                }
                self.apply(e.at, d, values)?
            }
            ExprKind::Not(a) => {
                let (a, size) = self.sized_truth(a, scope)?;
                Typed { kind: Kind::Truth(Truth::Not(a.into())), size: inside(&[size], 0) }
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                let (a, m) = self.sized_truth(a, scope)?;
                let (b, n) = self.sized_truth(b, scope)?;
                let both = match &e.kind {
                    ExprKind::And(..) => Truth::And(a.into(), b.into()),
                    _ => Truth::Or(a.into(), b.into()),
                };
                Typed { kind: Kind::Truth(both), size: inside(&[m, n], 0) }
            }
            ExprKind::Compare(first, rest) => self.comparisons(first, rest, scope)?,
            ExprKind::Negate(a) => {
                let (a, size) = self.number(a, scope)?;
                match a {
                    Number::Constant(n) => constant(-n),
                    a => Typed {
                        kind: Kind::Number(Number::Subtract(
                            Number::Constant(0.into()).into(),
                            a.into(),
                        )),
                        size: inside(&[size], size.bits.saturating_add(1)),
                    },
                }
            }
            ExprKind::Calculate(how, a, b) => self.calculate(e.at, *how, a, b, scope)?,
            ExprKind::Element(data, index) => {
                let (data, m) = self.sequence(data, scope)?;
                let (index, n) = self.number(index, scope)?;
                let value = Value::Element(data, index.into());
                let kind = Kind::Fixed { signed: false, width: 8, value };
                Typed { kind, size: inside(&[m, n], 0) }
            }
            ExprKind::If(condition, then, otherwise) => {
                let (condition, m) = self.sized_truth(condition, scope)?;
                let then = self.expr(then, scope)?;
                let otherwise_at = otherwise.at;
                let otherwise = self.expr(otherwise, scope)?;
                let condition = Arc::new(condition);
                if let (Kind::Truth(a), Kind::Truth(b)) = (&then.kind, &otherwise.kind) {
                    let yes = Truth::And(condition.clone(), a.clone().into());
                    let no = Truth::And(Truth::Not(condition).into(), b.clone().into());
                    let size = inside(&[m, m, then.size, otherwise.size], 0);
                    let size = Size { depth: size.depth.saturating_add(2), ..size };
                    return Ok(Typed { kind: Kind::Truth(Truth::Or(yes.into(), no.into())), size });
                }
                let (a, n) = number(e.at, then)?;
                let (b, o) = number(otherwise_at, otherwise)?;
                let kind = Kind::Number(Number::If(condition, a.into(), b.into()));
                Typed { kind, size: inside(&[m, n, o], n.bits.max(o.bits)) }
            }
            ExprKind::Sum(sum) => self.sum(sum, scope)?,
            ExprKind::Old(name) => {
                let Some(old) = &scope.old else {
                    return error(e.at, "`old` only has a meaning in what a loop keeps");
                };
                match old.iter().find(|(n, _)| n == name) {
                    Some((_, value)) => value.clone(),
                    None => return error(e.at, format!("`{name}` is not a parameter")),
                }
            }
        })
    }

    fn sequence(&mut self, e: &Expr, scope: &Scope) -> Result<(Arc<Sequence>, Size)> {
        let value = self.expr(e, scope)?;
        match value.kind {
            Kind::Sequence(s) => Ok((s, value.size)),
            other => error(e.at, format!("this has to be a sequence, but is {}", other.describe())),
        }
    }

    /// `memory(p, n)`, `readable(p, n)` and `size(data)`.
    fn built_in(
        &mut self,
        at: Place,
        name: &str,
        args: &[Expr],
        scope: &Scope,
    ) -> Result<Option<Typed>> {
        Ok(Some(match (name, args) {
            ("size", [data]) => {
                let (data, size) = self.sequence(data, scope)?;
                // What it was made from is known no more, so a wide number.
                Typed { kind: Kind::Number(data.size.clone()), size: inside(&[size], 128) }
            }
            ("memory" | "readable", [pointer, count]) => {
                let value = self.expr(pointer, scope)?;
                let Kind::Pointer(place) = value.kind else {
                    let shown = value.kind.describe();
                    let message = format!("this has to be a pointer, but is {shown}");
                    return error(pointer.at, message);
                };
                let mut bytes = self.expr(count, scope)?;
                // There is only one way to read a number of bytes.
                if let Kind::Bits { width, value } = bytes.kind {
                    bytes.kind = Kind::Fixed { signed: false, width, value };
                }
                let (count, n) = number(count.at, bytes)?;
                if n.bits > 128 {
                    return error(at, "this number of bytes can get too large");
                }
                let kind = match name {
                    "memory" => Kind::Sequence(Sequence { pointer: place, size: count }.into()),
                    _ => Kind::Truth(Truth::Readable(place.into(), count.into())),
                };
                Typed { kind, size: inside(&[value.size, n], 0) }
            }
            ("size", _) => return error(at, "`size` takes one sequence"),
            ("memory" | "readable", _) => {
                return error(at, format!("`{name}` takes a pointer and a number of bytes"));
            }
            _ => return Ok(None),
        }))
    }

    fn sum(&mut self, sum: &Sum, scope: &Scope) -> Result<Typed> {
        let (low, m) = self.number(&sum.low, scope)?;
        let (high, n) = self.number(&sum.high, scope)?;
        let plus = |a: Number, by: i32| match (a, by) {
            (a, 0) => a,
            (Number::Constant(c), _) => Number::Constant(c + by),
            (a, _) => Number::Add(a.into(), Number::Constant(by.into()).into()),
        };
        let low = plus(low, i32::from(!sum.from_low));
        let high = plus(high, i32::from(sum.to_high));
        let zero = low == Number::Constant(0.into());
        let count = match (&low, high) {
            (Number::Constant(a), Number::Constant(b)) => Number::Constant(b - a),
            (_, high) if zero => high,
            (_, high) => Number::Subtract(high.into(), low.clone().into()),
        };
        let name = self.sums;
        self.sums += 1;
        let bound = Number::Bound(name);
        let value = if zero { bound } else { Number::Add(low.into(), bound.into()) };
        let bits = m.bits.max(n.bits).saturating_add(3);
        let mut inner = Scope { names: scope.names.clone(), old: scope.old.clone() };
        let size = Size { bits, ..inside(&[m, n], 0) };
        inner.add(
            sum.value.at,
            &sum.name,
            Typed { kind: Kind::Number(value), size },
            self.definitions,
        )?;
        let (value, o) = self.number(&sum.value, &inner)?;
        let kind = Number::Sum { name, count: count.into(), value: value.into() };
        Ok(Typed {
            kind: Kind::Number(kind),
            size: inside(&[size, o], bits.saturating_add(o.bits)),
        })
    }

    fn calculate(
        &mut self,
        at: Place,
        how: Arithmetic,
        a: &Expr,
        b: &Expr,
        scope: &Scope,
    ) -> Result<Typed> {
        let (x, m) = self.number(a, scope)?;
        let (y, n) = self.number(b, scope)?;
        let bits = match how {
            Arithmetic::Multiply => m.bits.saturating_add(n.bits),
            Arithmetic::Divide | Arithmetic::Remainder => m.bits,
            _ => m.bits.max(n.bits).saturating_add(1),
        };
        if matches!(how, Arithmetic::Divide | Arithmetic::Remainder) {
            let Number::Constant(by) = y else {
                return error(at, "the divisor has to be a constant");
            };
            if by <= 0.into() {
                return error(at, "the divisor has to be greater than 0");
            }
            // Rounds down, since the divisor is positive.
            if let Number::Constant(x) = &x {
                let rest = ((x % &by) + &by) % &by;
                return Ok(constant(match how {
                    Arithmetic::Divide => (x - rest) / by,
                    _ => rest,
                }));
            }
            let kind = match how {
                Arithmetic::Divide => Number::Divide(x.into(), by),
                _ => Number::Remainder(x.into(), by),
            };
            return Ok(Typed { kind: Kind::Number(kind), size: inside(&[m, n], bits) });
        }
        if let (Number::Constant(x), Number::Constant(y)) = (&x, &y) {
            return Ok(constant(match how {
                Arithmetic::Add => x + y,
                Arithmetic::Subtract => x - y,
                Arithmetic::Multiply => x * y,
                Arithmetic::Divide | Arithmetic::Remainder => unreachable!("see above"),
                Arithmetic::Power => {
                    let exponent = u32::try_from(y).ok();
                    let bits = |e: &u32| x.bits().max(1).saturating_mul(u64::from(*e));
                    match exponent.filter(|e| bits(e) <= limits::BITS) {
                        Some(exponent) => x.pow(exponent),
                        None => return error(at, "this power is negative or too large"),
                    }
                }
            }));
        }
        let (x, y) = (Arc::new(x), Arc::new(y));
        let kind = match how {
            Arithmetic::Add => Number::Add(x, y),
            Arithmetic::Subtract => Number::Subtract(x, y),
            Arithmetic::Multiply => Number::Multiply(x, y),
            Arithmetic::Divide | Arithmetic::Remainder => unreachable!("see above"),
            Arithmetic::Power => return error(at, "both parts of a power have to be constant"),
        };
        Ok(Typed { kind: Kind::Number(kind), size: inside(&[m, n], bits) })
    }

    fn field(&mut self, at: Place, e: &Expr, field: &str, scope: &Scope) -> Result<Typed> {
        let record = self.expr(e, scope)?;
        let size = inside(&[record.size], 0);
        let Kind::Record { name, value } = record.kind else {
            return error(
                at,
                format!("this has no field `{field}`: it is {}", record.kind.describe()),
            );
        };
        let def = self.package.types.iter().find(|t| t.name == name).expect("found before");
        let Some(found) = def.fields.iter().find(|f| f.name == field) else {
            return error(at, format!("`{}` has no field `{field}`", def.source_name));
        };
        let value = Value::Field(value.into(), field.into());
        let kind = match &found.ty {
            Type::Bool => Kind::Truth(Truth::Of(value.into())),
            Type::Bv(width) => Kind::Bits { width: *width, value },
            Type::Int => Kind::Number(Number::Unbounded(value.into())),
            Type::Rec(name) => Kind::Record { name: name.clone(), value },
            Type::Ptr => Kind::Pointer(value),
            _ => return error(at, format!("specs cannot use the field `{field}` yet")),
        };
        Ok(Typed { kind, size })
    }

    /// `uint32(…)`: the lowest bits of a number.
    fn wrap(&mut self, e: &Expr, signed: bool, width: u32, scope: &Scope) -> Result<Typed> {
        let value = self.expr(e, scope)?;
        if let Kind::Bits { width: w, value: bits } = &value.kind
            && *w == width
        {
            let kind = Kind::Fixed { signed, width, value: bits.clone() };
            return Ok(Typed { kind, size: value.size });
        }
        let (n, size) = number(e.at, value)?;
        let kind = Kind::Fixed { signed, width, value: Value::Wrap(width, n) };
        Ok(Typed { kind, size: inside(&[size], 0) })
    }

    fn apply(&mut self, at: Place, d: &'a Define, args: Vec<(Place, Typed)>) -> Result<Typed> {
        if d.params.len() != args.len() {
            let message =
                format!("`{}` takes {} values, not {}", d.name, d.params.len(), args.len());
            return error(at, message);
        }
        if self.active.contains(&d.name.as_str()) {
            return error(at, format!("the definition of `{}` leads back to itself", d.name));
        }
        // Each level of definitions uses some of the stack.
        if self.active.len() as u32 >= limits::NESTING {
            return error(at, "definitions are nested too deeply");
        }
        let mut scope = Scope::default();
        for (p, (at, value)) in d.params.iter().zip(args) {
            scope.add(p.at, &p.name, self.convert(at, value, p)?, self.definitions)?;
        }
        self.active.push(&d.name);
        let result = self.expr(&d.value, &scope);
        self.active.pop();
        // Its own text may be in another chapter, so the place is given here.
        result.or_else(|e| match e.at == at {
            true => Err(e),
            false => error(at, format!("in the definition of `{}`, {}", d.name, e.message)),
        })
    }

    fn comparisons(
        &mut self,
        first: &Expr,
        rest: &[(Comparison, Expr)],
        scope: &Scope,
    ) -> Result<Typed> {
        let mut left = self.expr(first, scope)?;
        let mut all: Option<(Truth, Size)> = None;
        for (how, e) in rest {
            let right = self.expr(e, scope)?;
            let size = inside(&[left.size, right.size], 0);
            let one = self.compare(e.at, *how, left, right.clone())?;
            all = Some(match all {
                None => (one, size),
                Some((before, m)) => (Truth::And(before.into(), one.into()), inside(&[m, size], 0)),
            });
            left = right;
        }
        let (truth, size) = all.expect("parsed");
        Ok(Typed { kind: Kind::Truth(truth), size })
    }

    fn compare(&self, at: Place, how: Comparison, a: Typed, b: Typed) -> Result<Truth> {
        let (x, y) = (a.kind.describe(), b.kind.describe());
        let equality = matches!(how, Comparison::Equal | Comparison::NotEqual);
        let same = match (&a.kind, &b.kind) {
            (Kind::Truth(a), Kind::Truth(b)) => {
                Some((Value::Truth(a.clone()), Value::Truth(b.clone())))
            }
            (Kind::Bits { width: m, value: a }, Kind::Bits { width: n, value: b }) if m == n => {
                Some((a.clone(), b.clone()))
            }
            (Kind::Record { name: m, value: a }, Kind::Record { name: n, value: b }) if m == n => {
                if !self.comparable(m) {
                    return error(at, "objects of this type cannot be compared yet");
                }
                Some((a.clone(), b.clone()))
            }
            (Kind::Number(_) | Kind::Fixed { .. }, Kind::Number(_) | Kind::Fixed { .. }) => None,
            _ => return error(at, format!("{x} cannot be compared with {y}")),
        };
        let Some((a, b)) = same else {
            return Ok(Truth::Compare(how, number(at, a)?.0, number(at, b)?.0));
        };
        if !equality {
            return error(at, format!("this is neither less nor greater than anything: it is {x}"));
        }
        let same = Truth::Same(a.into(), b.into());
        Ok(if how == Comparison::Equal { same } else { Truth::Not(same.into()) })
    }

    /// Whether `==` works on every part of a record.
    fn comparable(&self, name: &str) -> bool {
        let def = self.package.types.iter().find(|t| t.name == name).expect("found before");
        def.fields.iter().all(|f| match &f.ty {
            Type::Bool | Type::Bv(_) | Type::Int | Type::Unit => true,
            Type::Rec(inner) => self.comparable(inner),
            _ => false,
        })
    }
}

/// The smallest and largest value of a fixed-width type.
pub fn range(signed: bool, width: u32) -> (BigInt, BigInt) {
    let one = BigInt::from(1);
    match signed {
        true => (-(&one << (width - 1)), (&one << (width - 1)) - 1),
        false => (0.into(), (&one << width) - 1),
    }
}

fn number(at: Place, value: Typed) -> Result<(Number, Size)> {
    let size = value.size;
    match value.kind {
        Kind::Number(n) => Ok((n, size)),
        Kind::Fixed { signed, width, value } => {
            let read = Number::Of { signed, width, value: value.into() };
            Ok((read, inside(&[size], u64::from(width) + 1)))
        }
        other => error(at, format!("this has to be a number, but is {}", other.describe())),
    }
}

fn constant(n: BigInt) -> Typed {
    let size = Size { bits: n.bits() + 1, ..ONE };
    Typed { kind: Kind::Number(Number::Constant(n)), size }
}

fn inside(parts: &[Size], bits: u64) -> Size {
    let all = parts.iter().fold(1u64, |n, s| n.saturating_add(s.parts));
    let deepest = parts.iter().map(|s| s.depth).max().unwrap_or(0);
    Size { parts: all, depth: deepest.saturating_add(1), bits }
}
