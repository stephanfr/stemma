//! Gives names their meaning and checks types.
//!
//! Core's fixed-width integers have no sign. A parameter gets one from the type
//! in the contract. A field has none, so a contract has to say how to read it,
//! by passing it to a typed parameter or writing `uint32(…)`.

use std::collections::HashMap;
use std::sync::Arc;

use num_bigint::BigInt;
use stemma_core::ast::{Package, SymbolKind, Type, TypeDef, View};

use crate::checked::{self, Number, Truth, Value};
use crate::parse::fixed_width;
use crate::syntax::{
    Arithmetic, Comparison, Contract, Define, Expr, ExprKind, Item, Outcome, Param, When,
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
    let mut resolver = Resolver { definitions, package, active: vec![&d.name] };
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
    let symbols: Vec<&str> = package
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Function && s.name == c.function)
        .map(|s| s.id.as_str())
        .collect();
    if symbols.is_empty() {
        let near = package.symbols.iter().find(|s| {
            s.kind == SymbolKind::Function
                && (ends_with_name(&s.name, &c.function) || ends_with_name(&c.function, &s.name))
        });
        let hint = near.map(|s| format!("; did you mean `{}`?", s.name)).unwrap_or_default();
        return error(c.at, format!("the code has no function `{}`{hint}", c.function));
    }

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
        let mut resolver = Resolver { definitions, package, active: vec![] };
        match resolver.params(c, params) {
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
    Fixed { signed: bool, width: u32 },
    Record(String),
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
        }
    }
}

#[derive(Default)]
struct Scope<'s>(Vec<(&'s str, Typed)>);

impl<'s> Scope<'s> {
    fn add(&mut self, at: Place, name: &'s str, value: Typed, all: &Definitions) -> Result<()> {
        if self.0.iter().any(|(n, _)| *n == name) {
            return error(at, format!("`{name}` has a meaning here already"));
        }
        if all.get(name).is_some_and(|d| d.params.is_empty()) {
            return error(at, format!("`{name}` is also the name of a definition"));
        }
        self.0.push((name, value));
        Ok(())
    }
}

struct Resolver<'a, 'd> {
    definitions: &'d Definitions<'a>,
    package: &'d Package,
    /// The definitions being filled in, to find circles.
    active: Vec<&'d str>,
}

impl<'a: 'd, 'd> Resolver<'a, 'd> {
    // Contracts

    fn params<'c>(&self, c: &'c Contract, params: &[(Option<&str>, &Type)]) -> Result<Scope<'c>> {
        if c.params.len() != params.len() {
            let message = format!(
                "`{}` has {} parameters, but the contract names {}",
                c.function,
                params.len(),
                c.params.len()
            );
            return error(c.at, message);
        }
        let mut scope = Scope::default();
        for (i, (p, (name, ty))) in c.params.iter().zip(params).enumerate() {
            // Other names are fine, but not the names of other parameters.
            if *name != Some(&p.name) && params.iter().any(|(n, _)| *n == Some(&p.name)) {
                return error(p.at, format!("`{}` is a different parameter in the code", p.name));
            }
            let written = self.written(p)?;
            let fits = match (&written, ty) {
                (Ty::Bool, Type::Bool) | (Ty::Number, Type::Int) => true,
                (Ty::Fixed { width, .. }, Type::Bv(actual)) => width == actual,
                (Ty::Record(name), Type::Rec(actual)) => name == actual,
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
        let requires = c.requires.iter().map(|e| Ok((e.at, self.truth(e, &scope)?)));
        let requires = requires.collect::<Result<Vec<_>>>()?;
        let mut cases: Vec<checked::Case> = vec![];
        for case in &c.cases {
            let when = match &case.when {
                When::Always => Truth::Constant(true),
                When::If(e) => self.truth(e, &scope)?,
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
                    checked::Outcome::Returns(self.result(e.at, value, returns)?)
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
            _ => "a value that specs cannot describe yet".into(),
        }
    }

    fn typed(&self, value: Value, ty: &Ty) -> Typed {
        let kind = match ty {
            Ty::Bool => Kind::Truth(Truth::Of(value.into())),
            Ty::Number => Kind::Number(Number::Unbounded(value.into())),
            Ty::Fixed { signed, width } => Kind::Fixed { signed: *signed, width: *width, value },
            Ty::Record(name) => Kind::Record { name: name.clone(), value },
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
            ExprKind::Name(name) => match scope.0.iter().find(|(n, _)| n == name) {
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
            _ => m.bits.max(n.bits).saturating_add(1),
        };
        if let (Number::Constant(x), Number::Constant(y)) = (&x, &y) {
            return Ok(constant(match how {
                Arithmetic::Add => x + y,
                Arithmetic::Subtract => x - y,
                Arithmetic::Multiply => x * y,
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
