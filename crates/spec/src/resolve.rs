//! Gives names their meaning and checks types.
//!
//! Core's fixed-width integers have no sign. A parameter gets one from the type
//! in the contract. A field has none, so a contract has to say how to read it,
//! by passing it to a typed parameter or writing `uint32(…)`.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::BigInt;
use stemma_core::ast::{
    self, Callee, Package, Program, Referred, Refers, StatementKind, SymbolKind, Type, TypeDef,
    Variable, View,
};
use stemma_core::graph;

use crate::checked::{
    self, Applied, Argument, Body, Bytes, Count, Holds, Load, Moment, Number, Object, Recursive,
    Rule, Shared, Slot, Truth, Value,
};
use crate::parse::fixed_width;
use crate::syntax::{
    Arithmetic, Comparison, Contract, Define, Expr, ExprKind, Item, Loop, Outcome, Param, Sum, When,
};
use crate::{Place, Result, error, limits, syntax};

/// The definitions that contracts can use, by name, and what types say about
/// their objects.
#[derive(Default)]
pub struct Definitions<'a> {
    defines: HashMap<&'a str, &'a Define>,
    types: Vec<&'a syntax::Type>,
    requirements: HashSet<&'a str>,
}

impl<'a> Definitions<'a> {
    pub fn new(items: impl IntoIterator<Item = &'a Item>) -> Result<Self> {
        let mut all = Definitions::default();
        for item in items {
            match item {
                Item::Define(d) => {
                    if all.defines.insert(d.name.as_str(), d).is_some() {
                        return error(d.at, format!("`{}` is defined twice", d.name));
                    }
                }
                Item::Type(t) => {
                    if all.types.iter().any(|o| o.name == t.name) {
                        return error(t.at, format!("`{}` has rules in two places", t.name));
                    }
                    all.types.push(t);
                }
                Item::Requirement(r) => {
                    if !all.requirements.insert(&r.name) {
                        return error(r.at, format!("{:?} is here twice", r.name));
                    }
                }
                Item::Contract(_) | Item::Loop(_) => {}
            }
        }
        Ok(all)
    }

    pub fn get(&self, name: &str) -> Option<&'a Define> {
        self.defines.get(name).copied()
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
    let mut resolver = Resolver::new(definitions, package);
    if d.decreases.is_some() {
        let sequences = d.params.iter().filter(|p| resolver.written(p) == Ok(Ty::Sequence));
        let moments = vec![Moment::Before; sequences.count()];
        let own = definitions.get(&d.name).filter(|own| std::ptr::eq(*own, d));
        return resolver.recursive(own.expect("one of them"), moments).map(|_| ());
    }
    resolver.active.push(&d.name);
    let mut read = |in_memory: bool| {
        let mut scope = Scope::default();
        for (i, p) in d.params.iter().enumerate() {
            let value = match resolver.written(p)? {
                Ty::Record(name) if in_memory => {
                    let (pointer, when) = (Value::Param(i), Moment::Before);
                    let spot = Spot { pointer, offset: 0, when };
                    Typed { kind: Kind::Object { name, spot }, size: ONE }
                }
                ty => resolver.typed(Value::Param(i), &ty),
            };
            scope.add(p.at, &p.name, value, definitions)?;
        }
        resolver.expr(&d.value, &scope).map(|_| ())
    };
    // One may need the address of a part, which only objects in memory have.
    read(false).or_else(|e| read(true).or(Err(e)))
}

/// Whether the package has a function of this name.
pub fn knows(package: &Package, function: &str) -> bool {
    symbols(Place { line: 0, column: 0 }, function, package).is_ok()
}

/// Whether the package has a type of this name.
pub fn knows_type(package: &Package, name: &str) -> bool {
    !types_named(package, name).is_empty()
}

/// Checks what a type says about its objects. Returns its name in the source.
pub fn type_rules(
    t: &syntax::Type,
    definitions: &Definitions,
    package: &Package,
) -> Result<String> {
    let mut resolver = Resolver::new(definitions, package);
    let ty = resolver.named(t.at, &t.name)?;
    let Ty::Record(name) = &ty else {
        return error(t.at, format!("`{}` has no fields to say something about", t.name));
    };
    let spot = Spot { pointer: Value::Param(0), offset: 0, when: Moment::Before };
    let object = Kind::Object { name: name.clone(), spot };
    resolver.rules_of(name, &object, "it", Around::default(), &mut vec![])?;
    resolver.shared(name, t)?;
    let def = package.types.iter().find(|d| d.name == *name).expect("validated");
    Ok(def.source_name.clone())
}

/// The programs that a contract is about, each with the contract in its terms.
/// None if the package has the function but could not translate it.
pub fn contract(
    c: &Contract,
    definitions: &Definitions,
    package: &Package,
) -> Result<Vec<checked::Contract>> {
    let (symbols, of) = symbols(c.at, &c.function, package)?;

    // What is known of each function: its parameters and result.
    type Signature<'a> = (&'a str, &'a str, Vec<Given<'a>>, &'a Type);
    let mut functions: Vec<Signature> = vec![];
    for p in &package.programs {
        // Two views of one function have the same signature.
        let twice = p.view == View::Safety
            && package
                .programs
                .iter()
                .any(|o| o.instance == p.instance && o.view == View::Contract);
        if symbols.contains(&p.symbol.as_str()) && !twice {
            let params: Vec<Given> = p.params.iter().map(Given::of).collect();
            if of.is_some_and(|of| !Given::belongs(&params, of)) {
                continue;
            }
            functions.push((&p.instance, &p.symbol, params, &p.returns));
        }
    }
    for d in &package.declarations {
        if symbols.contains(&d.symbol.as_str()) {
            let params = d.params.iter().map(|ty| Given { name: None, ty, refers: None }).collect();
            functions.push((&d.instance, &d.symbol, params, &d.returns));
        }
    }

    let mut found: Vec<(&str, checked::Contract)> = vec![];
    let mut mismatch = None;
    for (instance, symbol, params, returns) in &functions {
        let mut resolver = Resolver::new(definitions, package);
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

/// A parameter in the code.
#[derive(Clone, Copy)]
struct Given<'p> {
    name: Option<&'p str>,
    ty: &'p Type,
    refers: Option<&'p Refers>,
}

impl<'p> Given<'p> {
    fn of(v: &'p Variable) -> Given<'p> {
        Given { name: v.source_name.as_deref(), ty: &v.ty, refers: v.refers.as_ref() }
    }

    fn is_result(&self) -> bool {
        self.refers.is_some_and(|r| r.what == Referred::Result)
    }

    /// Whether they are those of a method of this type.
    fn belongs(params: &[Given], of: &str) -> bool {
        let first = params.iter().find(|p| !p.is_result()).and_then(|p| p.refers);
        first.is_some_and(|r| r.ty == Type::Rec(of.into()))
    }
}

/// A name without what stands in angle brackets.
fn plain(name: &str) -> String {
    let (mut open, mut kept) = (0u32, String::new());
    for c in name.chars() {
        match c {
            '<' => open += 1,
            '>' if open > 0 => open -= 1,
            _ if open == 0 => kept.push(c),
            _ => {}
        }
    }
    if open == 0 { kept } else { name.into() }
}

/// The IDs of the functions with this name. If it is a method of a type that is
/// one of many made from a pattern, such as `list<int>::size`, also that type.
fn symbols<'p>(
    at: Place,
    function: &str,
    package: &'p Package,
) -> Result<(Vec<&'p str>, Option<&'p str>)> {
    let functions = || package.symbols.iter().filter(|s| s.kind == SymbolKind::Function);
    let found: Vec<&str> =
        functions().filter(|s| s.name == function).map(|s| s.id.as_str()).collect();
    if found.is_empty() {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let owner = package.types.iter().filter(|t| {
            let rest = function.strip_prefix(&t.source_name);
            t.source_name.ends_with('>')
                && rest.is_some_and(|r| !r.is_empty() && !r.starts_with(word))
        });
        if let Some(owner) = owner.max_by_key(|t| t.source_name.len()) {
            let name = plain(function);
            let methods = functions().filter(|s| plain(&s.name) == name);
            let methods: Vec<&str> = methods.map(|s| s.id.as_str()).collect();
            if !methods.is_empty() {
                return Ok((methods, Some(&owner.name)));
            }
        }
    }
    if found.is_empty() {
        let near = functions()
            .find(|s| ends_with_name(&s.name, function) || ends_with_name(function, &s.name));
        let hint = near.map(|s| format!("; did you mean `{}`?", s.name)).unwrap_or_default();
        return error(at, format!("the code has no function `{function}`{hint}"));
    }
    Ok((found, None))
}

/// What the rules of the types say about each object of a type, by its name in
/// the package. The object is `Value::Param(0)`.
pub fn objects(definitions: &Definitions, package: &Package) -> Result<HashMap<String, Vec<Rule>>> {
    let mut resolver = Resolver::new(definitions, package);
    let mut ruled: HashSet<String> = HashSet::new();
    for t in &definitions.types {
        if let Ok(Ty::Record(name)) = resolver.named(t.at, &t.name) {
            ruled.insert(name);
        }
    }
    // Those that such an object is in, however deep.
    loop {
        let has = |ty: &Type| matches!(ty, Type::Rec(name) if ruled.contains(name));
        let more = package.types.iter().filter(|t| !ruled.contains(&t.name));
        let more: Vec<String> =
            more.filter(|t| t.fields.iter().any(|f| has(&f.ty))).map(|t| t.name.clone()).collect();
        if more.is_empty() {
            break;
        }
        ruled.extend(more);
    }
    let mut all = HashMap::new();
    for name in ruled {
        let spot = Spot { pointer: Value::Param(0), offset: 0, when: Moment::Before };
        let mut rules = vec![];
        let object = Kind::Object { name: name.clone(), spot };
        resolver.rules_of(&name, &object, "it", Around::default(), &mut rules)?;
        all.insert(name, rules);
    }
    Ok(all)
}

/// How several tasks use the objects of each type, by its name in the package.
pub fn shared(definitions: &Definitions, package: &Package) -> Result<HashMap<String, Shared>> {
    let mut resolver = Resolver::new(definitions, package);
    let mut all = HashMap::new();
    for t in &definitions.types {
        if let Ok(Ty::Record(name)) = resolver.named(t.at, &t.name)
            && let Some(shared) = resolver.shared(&name, t)?
        {
            all.insert(name, shared);
        }
    }
    Ok(all)
}

/// The type of an object that a program makes for itself. Core only has its
/// size, but the functions that it is passed to say what they refer to.
pub fn local_object(package: &Package, program: &Program, variable: &str) -> Option<Type> {
    let statements = || program.blocks.iter().flat_map(|b| &b.statements).map(|s| &s.kind);
    let mut targets = statements().filter(|s| s.target() == Some(variable));
    let (Some(StatementKind::Alloc { size, .. }), None) = (targets.next(), targets.next()) else {
        return None;
    };
    let ast::Expr::Bv { value: size, .. } = size else { return None };
    let mut found: Option<&Type> = None;
    for s in statements() {
        let StatementKind::Call { callee: Callee::Direct(callee), args, .. } = s else {
            continue;
        };
        let Some(place) = args.iter().position(|a| *a == ast::Expr::Var(variable.into())) else {
            continue;
        };
        let called = package.programs.iter().filter(|p| p.instance == *callee);
        for refers in called.filter_map(|p| p.params.get(place)?.refers.as_ref()) {
            let fits = refers.ty.size(package).is_some_and(|n| *size == n.into());
            match found {
                _ if !fits => {}
                None => found = Some(&refers.ty),
                Some(other) if *other == refers.ty => {}
                Some(_) => return None,
            }
        }
    }
    found.filter(|ty| matches!(ty, Type::Rec(_) | Type::Bv(_) | Type::Bool)).cloned()
}

/// The contracts that programs have without one of their own: their arguments
/// are what their types promise, and so is what they return and change. `Err`
/// says why that is not enough. Only for programs that are given pointers.
pub fn valid<'d, 'a: 'd>(
    definitions: &'d Definitions<'a>,
    package: &'d Package,
) -> impl Fn(&Program) -> std::result::Result<checked::Contract, String> + 'd {
    let ruled: Rc<Ruled> = Rc::default();
    move |program| {
        let resolver = Resolver::new(definitions, package);
        valid_program(program, Resolver { ruled: ruled.clone(), ..resolver })
    }
}

fn valid_program(
    program: &Program,
    mut resolver: Resolver,
) -> std::result::Result<checked::Contract, String> {
    for p in &program.params {
        let ty = p.refers.as_ref().map_or(&p.ty, |r| &r.ty);
        let new = p.refers.as_ref().is_some_and(|r| r.what != Referred::Object);
        let unknown = if new { None } else { resolver.unruled(ty) };
        if let Some(ty) = unknown {
            return Err(match ty {
                None => {
                    "it is given a pointer, so it needs a contract that says what is there".into()
                }
                Some(ty) => format!(
                    "it is given a `{ty}`, which holds a pointer, so it needs a contract, or a \
                     rule for the type (`always`) that says what is there"
                ),
            });
        }
    }
    let nowhere = Place { line: 0, column: 0 };
    let params: Vec<Given> = program.params.iter().map(Given::of).collect();
    let names: Vec<String> = params
        .iter()
        .zip(&program.params)
        .map(|(g, p)| g.name.unwrap_or(&p.name).to_string())
        .collect();
    let whole = |param| Changed { param, from: 0, to: u64::MAX };
    let every: Vec<Changed> = (0..params.len()).map(whole).collect();
    let rules = resolver.rules(&params, &names, &program.returns, &every);
    let (given, kept) = rules.map_err(|e| e.message)?;
    let shared = resolver.all_shared(&params).map_err(|e| e.message)?;
    Ok(checked::Contract {
        instance: program.instance.clone(),
        function: program.instance.clone(),
        at: nowhere,
        params: checked_params(&names, &params),
        by: vec![],
        shared,
        returns: program.returns.clone(),
        requires: vec![],
        given,
        kept,
        changes: vec![],
        cases: vec![checked::Case {
            at: nowhere,
            when: Truth::Constant(true),
            outcome: checked::Outcome::Unspecified,
        }],
        assumed: None,
    })
}

fn checked_params(names: &[String], params: &[Given]) -> Vec<checked::Param> {
    let one = |(name, p): (&String, &Given)| checked::Param {
        name: name.clone(),
        ty: p.ty.clone(),
        refers: p.refers.cloned(),
    };
    names.iter().zip(params).map(one).collect()
}

fn types_named<'p>(package: &'p Package, name: &str) -> Vec<&'p TypeDef> {
    let types = || package.types.iter().filter(|t| !t.is_object);
    let exact: Vec<&TypeDef> = types().filter(|t| t.source_name == name).collect();
    match exact.is_empty() {
        true => types().filter(|t| ends_with_name(&t.source_name, name)).collect(),
        false => exact,
    }
}

/// The loops that these claims are about: one for each program made from the
/// function. None if the package could not translate it.
pub fn loops(l: &Loop, definitions: &Definitions, package: &Package) -> Result<Vec<checked::Loop>> {
    let (symbols, of) = symbols(l.at, &l.function, package)?;
    let mut found: Vec<(&str, checked::Loop)> = vec![];
    let mut mismatch = None;
    for p in package.programs.iter().filter(|p| symbols.contains(&p.symbol.as_str())) {
        // Claims are about the program that the contract is proved of too.
        let views = package.programs.iter().filter(|o| o.instance == p.instance);
        if p.view == View::Safety && views.count() > 1 {
            continue;
        }
        let params: Vec<Given> = p.params.iter().map(Given::of).collect();
        if of.is_some_and(|of| !Given::belongs(&params, of)) {
            continue;
        }
        let mut resolver = Resolver::new(definitions, package);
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
        // Without `old`, all of it is about each time the loop begins.
        resolver.when = Moment::After;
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

/// A caller can be asked to have written some bytes, or those of a stream, but
/// no code can test it.
fn no_readable(at: Place, t: &Truth) -> Result<()> {
    fn number(n: &Number) -> bool {
        match n {
            Number::Constant(_) | Number::Bound(_) => false,
            Number::Position(p) => value(&p.of.pointer),
            Number::Of { value: v, .. } | Number::Unbounded(v) => value(v),
            Number::Add(a, b) | Number::Subtract(a, b) | Number::Multiply(a, b) => {
                number(a) || number(b)
            }
            Number::Divide(a, _) | Number::Remainder(a, _) => number(a),
            Number::If(t, a, b) => truth(t) || number(a) || number(b),
            Number::Sum { count, value, .. } => number(count) || number(value),
            Number::Applied(a) => a.args.iter().any(argument),
            Number::Again(args) => args.iter().any(argument),
        }
    }
    fn argument(a: &Argument) -> bool {
        match a {
            Argument::Number(n) => number(n),
            Argument::Truth(t) => truth(t),
            Argument::Value(v) => value(v),
        }
    }
    fn bytes(b: &Bytes) -> bool {
        value(&b.pointer) || number(&b.size)
    }
    fn value(v: &Value) -> bool {
        match v {
            Value::Param(_)
            | Value::Result
            | Value::Local(_)
            | Value::Held(..)
            | Value::Slot(_) => false,
            Value::Element(s, n) => bytes(s) || number(n),
            Value::Load(l) => value(&l.pointer),
            Value::Moved(v, n) => value(v) || number(n),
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
            Truth::Apart(a, b) => bytes(a) || bytes(b),
            Truth::Readable(..) | Truth::Writable(..) | Truth::Holds(..) | Truth::Waits(..) => true,
            Truth::Applied(a) => a.args.iter().any(argument),
            Truth::Again(args) => args.iter().any(argument),
        }
    }
    let shown = format!("{t:?}");
    match truth(t) {
        true if shown.contains("Waits(") => error(
            at,
            "`waits` and `nobody_waits` can only stand after `leaves` and `returns some … where`, \
             by themselves or joined to others with `and` and `or`",
        ),
        true if shown.contains("Writable(") => error(
            at,
            "`writable` can only stand after `requires` or `always`, by itself or joined to others \
             with `and`",
        ),
        true if !shown.contains("Readable(") => error(
            at,
            "that memory is a part of a stream can only be said by itself or joined to others with \
             `and`, and not in a condition",
        ),
        true => error(
            at,
            "`readable` can only stand after `requires` or `always`, by itself or joined to others \
             with `and`",
        ),
        false => Ok(()),
    }
}

/// What is joined by `and`, one by one, if `readable` is in it.
fn joined(at: Place, truth: Truth) -> Result<Vec<Truth>> {
    if no_readable(at, &truth).is_ok() {
        return Ok(vec![truth]);
    }
    let (mut waiting, mut all) = (vec![truth], vec![]);
    while let Some(t) = waiting.pop() {
        match t {
            Truth::And(a, b) => waiting.extend([(*b).clone(), (*a).clone()]),
            Truth::Of(v) if matches!(&*v, Value::Truth(_)) => {
                let Value::Truth(t) = &*v else { unreachable!() };
                waiting.push(t.clone());
            }
            t @ (Truth::Readable(..) | Truth::Writable(..) | Truth::Holds(..)) => all.push(t),
            t => {
                no_readable(at, &t)?;
                all.push(t);
            }
        }
    }
    Ok(all)
}

/// Checks what is true after a function. Only bytes of a stream need to have
/// been written then.
fn after(at: Place, truth: &Truth) -> Result<()> {
    // What a function did about a wake-up can be claimed, but not denied.
    fn rest(t: &Truth) -> Truth {
        match t {
            Truth::Waits(_) => Truth::Constant(true),
            Truth::And(a, b) => Truth::And(rest(a).into(), rest(b).into()),
            Truth::Or(a, b) => Truth::Or(rest(a).into(), rest(b).into()),
            Truth::Of(v) if let Value::Truth(t) = &**v => rest(t),
            other => other.clone(),
        }
    }
    for t in joined(at, rest(truth))? {
        if !matches!(t, Truth::Holds(..)) {
            no_readable(at, &t)?;
        }
    }
    Ok(())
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
    /// In memory, unlike `Record`.
    Object {
        name: String,
        spot: Spot,
    },
    Sequence(Arc<Bytes>),
    Pointer(Value),
    /// All bytes that will ever pass through an object.
    Stream(Object),
    /// Some of these, from one number up to but not including another.
    Part(Object, Number, Number),
}

/// Where an object is.
#[derive(Debug, Clone)]
struct Spot {
    pointer: Value,
    offset: u64,
    when: Moment,
}

impl Spot {
    fn field(&self, offset: u64) -> Spot {
        Spot { offset: self.offset + offset, ..self.clone() }
    }

    fn address(&self) -> Value {
        match self.offset {
            0 => self.pointer.clone(),
            n => Value::Moved(self.pointer.clone().into(), Number::Constant(n.into()).into()),
        }
    }

    fn load(&self, ty: &Type) -> Value {
        let Spot { pointer, offset, when } = self.clone();
        Value::Load(Load { pointer, offset, ty: ty.clone(), when }.into())
    }
}

/// Bytes of an object that a function may change.
struct Changed {
    param: usize,
    from: u64,
    to: u64,
}

impl Changed {
    /// None if it is not part of what a reference refers to.
    fn of(place: &Value, ty: &Type, package: &Package) -> Option<Changed> {
        let (param, from) = match place {
            Value::Param(i) => (*i, 0),
            Value::Moved(base, by) => match (&**base, &**by) {
                (Value::Param(i), Number::Constant(by)) => (*i, u64::try_from(by).ok()?),
                _ => return None,
            },
            _ => return None,
        };
        let size = ty.size(package).unwrap_or(u64::MAX);
        Some(Changed { param, from, to: from.saturating_add(size) })
    }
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
            Kind::Record { .. } | Kind::Object { .. } => "an object".into(),
            Kind::Sequence(_) => "a sequence".into(),
            Kind::Pointer(_) => "a pointer".into(),
            Kind::Stream(_) => "a stream".into(),
            Kind::Part(..) => "a part of a stream".into(),
        }
    }
}

#[derive(Default)]
struct Scope<'s> {
    names: Vec<(&'s str, Typed)>,
    /// The parameters as they were at the start, where that can differ.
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

/// A definition that uses itself, while its text is read.
struct Filling {
    name: String,
    used: bool,
    truth: bool,
    /// How many sums this is inside of.
    sums: u32,
    /// In its line `decreases`.
    measured: bool,
}

/// A definition that uses itself, by name and by when its sequences are looked at.
type Filled<'d> = (&'d str, Vec<Moment>);

struct Resolver<'a, 'd> {
    definitions: &'d Definitions<'a>,
    package: &'d Package,
    /// The definitions being filled in, to find circles.
    active: Vec<&'d str>,
    /// How many definitions this is inside of.
    level: u32,
    /// Those that use themselves, and that this is inside of.
    filling: Vec<Filling>,
    /// Those that are done.
    done: HashMap<Filled<'d>, (Arc<Recursive>, Size)>,
    /// How many sums have got a number so far.
    sums: u32,
    /// Which memory is looked at.
    when: Moment,
    ruled: Rc<Ruled>,
    /// How several tasks use the types that were asked about so far.
    uses: HashMap<String, Shared>,
}

/// Where an object is whose rules are looked for.
#[derive(Default, Clone, Copy)]
struct Around<'r> {
    /// Only what is about these bytes.
    only: Option<&'r [(u64, u64)]>,
    /// The whole object that it is a part of.
    inside: Option<&'r Bytes>,
    /// The innermost one that several tasks use.
    within: Option<&'r Inside<'r>>,
}

/// An object that several tasks use, with a part of it in mind.
struct Inside<'r> {
    param: usize,
    offset: u64,
    ty: &'r str,
    shared: Rc<Shared>,
    /// Who owns the part.
    owner: Option<usize>,
}

impl<'r> Inside<'r> {
    fn for_part(&self, it: &Kind, ty: &str, package: &Package) -> Inside<'r> {
        let mut owner = self.owner;
        if let Kind::Object { spot, .. } = it {
            let from = spot.offset - self.offset;
            let to = from + Type::Rec(ty.into()).size(package).unwrap_or(0);
            let around = |o: &&checked::Owned| o.offset <= from && to <= o.offset + o.size;
            owner = owner.or(self.shared.owns.iter().find(around).map(|o| o.task));
        }
        Inside { ty: self.ty, shared: self.shared.clone(), owner, ..*self }
    }
}

/// Which `type` items are about each type of the package. Looking them up by
/// name takes a while.
type Ruled = OnceCell<HashMap<String, Vec<usize>>>;

impl<'a: 'd, 'd> Resolver<'a, 'd> {
    fn new(definitions: &'d Definitions<'a>, package: &'d Package) -> Self {
        Resolver {
            definitions,
            package,
            active: vec![],
            level: 0,
            filling: vec![],
            done: HashMap::new(),
            sums: 0,
            when: Moment::Before,
            ruled: Rc::default(),
            uses: HashMap::new(),
        }
    }

    /// The numbers of the items with rules for a type.
    fn items_about(&self, ty: &str) -> &[usize] {
        let find = || {
            let mut found: HashMap<String, Vec<usize>> = HashMap::new();
            for (i, t) in self.definitions.types.iter().enumerate() {
                if let Ok(Ty::Record(name)) = self.named(t.at, &t.name) {
                    found.entry(name).or_default().push(i);
                }
            }
            found
        };
        self.ruled.get_or_init(find).get(ty).map_or(&[], Vec::as_slice)
    }

    // Contracts

    fn params<'c>(
        &self,
        at: Place,
        function: &str,
        named: &'c [Param],
        symbol: &str,
        params: &[Given],
    ) -> Result<Scope<'c>> {
        // The place for a result is no parameter that anyone writes.
        let params: Vec<(usize, &Given)> =
            params.iter().enumerate().filter(|(_, p)| !p.is_result()).collect();
        if named.len() != params.len() {
            let message = format!(
                "`{function}` has {} parameters, but the contract names {}",
                params.len(),
                named.len()
            );
            return error(at, message);
        }
        let mut scope = Scope::default();
        for (p, (i, Given { name, ty, refers })) in named.iter().zip(&params) {
            // Other names are fine, but not the names of other parameters.
            if *name != Some(&p.name) && params.iter().any(|(_, o)| o.name == Some(&p.name)) {
                return error(p.at, format!("`{}` is a different parameter in the code", p.name));
            }
            // Only `this` is written without a type.
            if p.ty.is_empty() && (refers.is_none() || name.is_some_and(|n| n != "this")) {
                return error(p.at, format!("`{function}` has no `this` in the code"));
            }
            if let Some(refers) = refers {
                let kind = self.referred(p, *i, refers)?;
                scope.add(p.at, &p.name, Typed { kind, size: ONE }, self.definitions)?;
                continue;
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
            let value = self.typed(Value::Param(*i), &written);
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

    /// What a reference refers to. How that is written is up to the source
    /// language too, so it only has to have the type's name in it.
    fn referred(&self, p: &Param, number: usize, refers: &Refers) -> Result<Kind> {
        let spot = Spot { pointer: Value::Param(number), offset: 0, when: Moment::Before };
        let found = self.object(&refers.ty, spot.clone());
        if p.ty.is_empty() {
            return found
                .ok_or(())
                .or_else(|()| error(p.at, "specs cannot describe such an object yet"));
        }
        let inside = p.ty.trim_end_matches(|c: char| c == '&' || c == '*' || c.is_whitespace());
        let starts = std::iter::once(0).chain(inside.match_indices(' ').map(|(i, _)| i + 1));
        let mut names = starts.filter_map(|i| self.named(p.at, inside[i..].trim()).ok());
        let fits = names.find(|ty| match (ty, &refers.ty) {
            (Ty::Record(name), Type::Rec(actual)) => name == actual,
            (Ty::Fixed { width, .. }, Type::Bv(actual)) => width == actual,
            (Ty::Bool, Type::Bool) => true,
            _ => false,
        });
        match (fits, found) {
            (Some(Ty::Fixed { signed, width }), _) => {
                Ok(Kind::Fixed { signed, width, value: spot.load(&refers.ty) })
            }
            (Some(_), Some(found)) => Ok(found),
            _ => {
                let actual = self.show(&refers.ty);
                error(p.at, format!("`{}` refers to {actual} in the code, not `{}`", p.name, p.ty))
            }
        }
    }

    /// What a contract makes of something in memory.
    fn object(&self, ty: &Type, spot: Spot) -> Option<Kind> {
        Some(match ty {
            Type::Rec(name) => Kind::Object { name: name.clone(), spot },
            Type::Bool => Kind::Truth(Truth::Of(spot.load(ty).into())),
            Type::Bv(width) => Kind::Bits { width: *width, value: spot.load(ty) },
            Type::Ptr => Kind::Pointer(spot.load(ty)),
            // Such as an array: where it starts.
            Type::Mem(_) => Kind::Pointer(spot.address()),
            _ => return None,
        })
    }

    /// The names that a condition has for the time after the call. What `let`
    /// names stays what it was.
    fn afterwards<'c>(
        &self,
        before: &Scope<'c>,
        c: &'c Contract,
        params: &[Given],
    ) -> Result<Scope<'c>> {
        let mut after = Scope { names: before.names.clone(), old: Some(vec![]) };
        let given = params.iter().enumerate().filter(|(_, p)| !p.is_result());
        for ((i, g), p) in given.zip(&c.params) {
            let (_, now) = after.names.iter_mut().find(|(n, _)| *n == p.name).expect("added");
            after.old.as_mut().expect("just made").push((&p.name, now.clone()));
            if g.refers.is_some() {
                now.kind = later(&now.kind, i);
            }
        }
        Ok(after)
    }

    /// The parts of a type that are for sure there: not those that share their
    /// bytes with others.
    fn parts(&self, name: &str) -> Vec<&'d stemma_core::ast::Field> {
        let def = self.package.types.iter().find(|t| t.name == name).expect("validated");
        def.sole_fields(self.package)
    }

    /// A type inside this one that holds a pointer about which nothing is said.
    /// `Some(None)` if it is a pointer itself.
    fn unruled(&self, ty: &Type) -> Option<Option<String>> {
        match ty {
            Type::Ptr => Some(None),
            Type::Rec(name) => {
                let def = self.package.types.iter().find(|t| t.name == *name)?;
                let ruled = !self.items_about(name).is_empty();
                let found = def.fields.iter().find_map(|f| self.unruled(&f.ty))?;
                match found {
                    None if ruled => None,
                    None => Some(Some(def.source_name.clone())),
                    inner => Some(inner),
                }
            }
            _ => None,
        }
    }

    /// What the types say about the arguments, and about what comes out.
    fn rules(
        &mut self,
        params: &[Given],
        names: &[String],
        returns: &Type,
        changed: &[Changed],
    ) -> Result<(Vec<Rule>, Vec<Rule>)> {
        let (mut given, mut kept) = (vec![], vec![]);
        for (i, (p, name)) in params.iter().zip(names).enumerate() {
            let what = p.refers.map(|r| r.what);
            if let Some(refers) = p.refers {
                let spot = |when| Spot { pointer: Value::Param(i), offset: 0, when };
                let Type::Rec(ty) = &refers.ty else { continue };
                if what == Some(Referred::Object) {
                    let object = Kind::Object { name: ty.clone(), spot: spot(Moment::Before) };
                    self.rules_of(ty, &object, name, Around::default(), &mut given)?;
                }
                let here = changed.iter().filter(|c| c.param == i);
                let parts: Vec<(u64, u64)> = here.map(|c| (c.from, c.to)).collect();
                if what == Some(Referred::Result) || !parts.is_empty() {
                    let name = if what == Some(Referred::Result) { "the result" } else { name };
                    let object = Kind::Object { name: ty.clone(), spot: spot(Moment::After) };
                    let only = (what != Some(Referred::Result)).then_some(&parts[..]);
                    let around = Around { only, ..Around::default() };
                    self.rules_of(ty, &object, name, around, &mut kept)?;
                }
            } else if let Type::Rec(ty) = p.ty {
                let record = Kind::Record { name: ty.clone(), value: Value::Param(i) };
                self.rules_of(ty, &record, name, Around::default(), &mut given)?;
            }
        }
        if let Type::Rec(ty) = returns {
            let record = Kind::Record { name: ty.clone(), value: Value::Result };
            self.rules_of(ty, &record, "the result", Around::default(), &mut kept)?;
        }
        Ok((given, kept))
    }

    /// Adds what the type of an object and those of its fields say about it.
    fn rules_of(
        &mut self,
        ty: &str,
        it: &Kind,
        about: &str,
        around: Around,
        all: &mut Vec<Rule>,
    ) -> Result<()> {
        let itself = match it {
            Kind::Object { spot, .. } => {
                let size = Type::Rec(ty.into()).size(self.package).unwrap_or(0);
                let size = Number::Constant(size.into());
                Some(Bytes { pointer: spot.address(), size, when: spot.when })
            }
            _ => None,
        };
        let inside = around.inside.or(itself.as_ref());
        if let (Kind::Object { spot, .. }, Some(parts)) = (it, around.only) {
            let size = Type::Rec(ty.into()).size(self.package).unwrap_or(u64::MAX);
            let end = spot.offset.saturating_add(size);
            if !parts.iter().any(|(from, to)| *from < end && spot.offset < *to) {
                return Ok(());
            }
        }
        let before = std::mem::replace(
            &mut self.when,
            match it {
                Kind::Object { spot, .. } => spot.when,
                // A pointer in it is looked at when it is given or returned.
                Kind::Record { value: Value::Result, .. } => Moment::After,
                _ => Moment::Before,
            },
        );
        let mut within = around.within.map(|w| w.for_part(it, ty, self.package));
        for i in self.items_about(ty).to_vec() {
            let t = self.definitions.types[i];
            let def = self.package.types.iter().find(|d| d.name == ty).expect("validated");
            if let Kind::Object { spot, .. } = it
                && let Some(shared) = self.shared(ty, t)?
            {
                let Value::Param(param) = spot.pointer else {
                    unreachable!("a rule is about these")
                };
                within = Some(Inside {
                    param,
                    offset: spot.offset,
                    ty,
                    shared: shared.into(),
                    owner: None,
                });
            }
            let mut scope = self.fields(t.at, def, it);
            let mut found = vec![];
            let mut owners = HashMap::new();
            for (i, p) in t.positions.iter().enumerate() {
                let (rest, every) = self.position(p, &scope)?;
                let zero = Number::Constant(0.into());
                let low = Truth::Compare(Comparison::LessEqual, zero, rest.clone());
                let high = Truth::Compare(Comparison::Less, rest, every);
                found.push((t.always.len() + i, Truth::And(low.into(), high.into())));
            }
            for name in t.positions.iter().map(|p| &p.name).chain(t.stream.iter().map(|s| &s.name))
            {
                let kind = self.part(t.at, it, name)?;
                let size = Size { bits: 128, ..ONE };
                scope.names.push((name, Typed { kind, size }));
            }
            for (number, e) in t.always.iter().enumerate() {
                let truths = joined(e.at, self.truth(e, &scope)?)?;
                if let Some(w) = &within
                    && w.ty == ty
                {
                    owners.insert(number, self.owner(e, def, &w.shared)?);
                }
                found.extend(truths.into_iter().map(|truth| (number, truth)));
            }
            if let Some(ring) = &t.ring {
                let (memory, of, from, to) = self.ring(ring, &scope)?;
                let number = t.always.len() + t.positions.len();
                // It is no part of anything else.
                if let Some(inside) = inside {
                    let apart = Truth::Apart(inside.clone().into(), memory.clone().into());
                    found.push((number, apart));
                }
                let holds = Holds { bytes: memory, of, from, to, ring: true };
                found.push((number, Truth::Holds(holds.into())));
            }
            let new = |(number, truth)| Rule {
                ty: def.source_name.clone(),
                number,
                about: about.into(),
                truth,
                within: within.as_ref().map(|w| checked::Within {
                    param: w.param,
                    offset: w.offset,
                    ty: w.ty.into(),
                    owner: w.owner.or(owners.get(&number).copied().flatten()),
                }),
            };
            all.extend(found.into_iter().map(new));
        }
        for f in self.parts(ty) {
            if let Type::Rec(inner) = &f.ty {
                let field = self.part(Place { line: 0, column: 0 }, it, &f.name)?;
                let around = Around { only: around.only, inside, within: within.as_ref() };
                self.rules_of(inner, &field, &format!("{about}.{}", f.name), around, all)?;
            }
        }
        self.when = before;
        Ok(())
    }

    /// The task that owns what a rule is about, if one does.
    fn owner(&self, e: &Expr, def: &TypeDef, shared: &Shared) -> Result<Option<usize>> {
        let mut names = vec![];
        e.uses(&mut names);
        let mut found = None;
        for (name, _) in names {
            let Some(f) = def.fields.iter().find(|f| f.name == name) else { continue };
            let Some(from) = f.offset else { continue };
            let to = from.saturating_add(f.ty.size(self.package).unwrap_or(0));
            for own in shared.owns.iter().filter(|o| o.offset < to && from < o.offset + o.size) {
                if found.is_some_and(|task| task != own.task) {
                    return error(e.at, "this is about fields that belong to different tasks");
                }
                found = Some(own.task);
            }
        }
        Ok(found)
    }

    /// What the rules of a type can call by name.
    fn fields(&mut self, at: Place, def: &'d TypeDef, it: &Kind) -> Scope<'d> {
        let mut scope = Scope::default();
        for f in &def.fields {
            // Fields that specs cannot use have no name there.
            if let Ok(field) = self.part(at, it, &f.name) {
                scope.names.push((&f.name, Typed { kind: field, size: ONE }));
            }
        }
        scope
    }

    /// What the code keeps of a position, and when that starts over.
    fn position(&mut self, p: &syntax::Position, fields: &Scope) -> Result<(Number, Number)> {
        let rest = self.number(&p.rest, fields)?.0;
        Ok((rest, self.number(&p.every, fields)?.0))
    }

    /// The same for any object of the type.
    fn counted(
        &mut self,
        ty: &str,
        t: &'d syntax::Type,
        p: &syntax::Position,
    ) -> Result<checked::Position> {
        let def = self.package.types.iter().find(|d| d.name == ty).expect("validated");
        let spot = Spot { pointer: Value::Param(0), offset: 0, when: Moment::Before };
        let fields = self.fields(t.at, def, &Kind::Object { name: ty.into(), spot });
        let before = std::mem::replace(&mut self.when, Moment::Before);
        let found = self.position(p, &fields);
        self.when = before;
        let (rest, every) = found?;
        Ok(checked::Position { name: p.name.clone(), rest, every })
    }

    fn ring(
        &mut self,
        ring: &syntax::Ring,
        scope: &Scope,
    ) -> Result<(Bytes, Object, Number, Number)> {
        let memory = self.sequence(&ring.memory, scope)?.0;
        let held = self.expr(&ring.holds, scope)?;
        let Kind::Part(of, from, to) = held.kind else {
            let message = "a ring holds a part of the stream, such as `data[start .. end]`";
            return error(ring.holds.at, message);
        };
        Ok(((*memory).clone(), of, from, to))
    }

    /// The memory of the ring that an object has, as it is now.
    fn memory_of(&mut self, at: Place, of: &Object) -> Result<Bytes> {
        let mut items = self.items_about(&of.ty).iter().map(|i| self.definitions.types[*i]);
        let Some(ring) = items.find_map(|t| t.ring.as_ref()) else {
            return error(at, "nothing says that a ring holds a part of this stream");
        };
        let def = self.package.types.iter().find(|d| d.name == of.ty).expect("validated");
        let spot = Spot { pointer: of.pointer.clone(), offset: of.offset, when: self.when };
        let fields = self.fields(at, def, &Kind::Object { name: of.ty.clone(), spot });
        Ok((*self.sequence(&ring.memory, &fields)?.0).clone())
    }

    /// The tasks that use an object of this type. If it says nothing about them,
    /// those of the objects inside of it.
    fn tasks_of(&self, ty: &Type) -> Vec<&'d str> {
        let Type::Rec(name) = ty else { return vec![] };
        let items = self.items_about(name).iter().map(|i| self.definitions.types[*i]);
        let own = items.flat_map(|t| t.tasks.iter().map(|task| task.name.as_str()));
        let mut all: Vec<&str> = own.collect();
        if !all.is_empty() {
            return all;
        }
        all.extend(self.parts(name).iter().flat_map(|f| self.tasks_of(&f.ty)));
        all
    }

    /// How several tasks use what parameters refer to, and the objects in there.
    fn all_shared(&mut self, params: &[Given]) -> Result<Vec<Shared>> {
        let mut waiting: Vec<&Type> = params.iter().filter_map(|p| Some(&p.refers?.ty)).collect();
        let mut seen = vec![];
        let mut found = vec![];
        while let Some(ty) = waiting.pop() {
            let Type::Rec(name) = ty else { continue };
            if seen.contains(&name) {
                continue;
            }
            seen.push(name);
            for i in self.items_about(name).to_vec() {
                found.extend(self.shared(name, self.definitions.types[i])?);
            }
            waiting.extend(self.parts(name).iter().map(|f| &f.ty));
        }
        Ok(found)
    }

    /// How several tasks use the objects of a type, if they do.
    fn shared(&mut self, name: &str, t: &'d syntax::Type) -> Result<Option<Shared>> {
        if let Some(known) = self.uses.get(name) {
            return Ok(Some(known.clone()));
        }
        // It is the same for whoever asks first, such as the rules that hold
        // at the end of a constructor.
        let before = std::mem::replace(&mut self.when, Moment::Before);
        let found = self.shared_anew(name, t);
        self.when = before;
        found
    }

    fn shared_anew(&mut self, name: &str, t: &'d syntax::Type) -> Result<Option<Shared>> {
        let extra = t.stream.is_some() || !t.positions.is_empty() || t.ring.is_some();
        if t.tasks.is_empty() {
            return match extra {
                true => error(t.at, "this needs `tasks`, to say who uses such an object"),
                false => Ok(None),
            };
        }
        let def = self.package.types.iter().find(|d| d.name == name).expect("validated");
        let mut names: Vec<&str> = def.fields.iter().map(|f| f.name.as_str()).collect();
        for one in t
            .positions
            .iter()
            .map(|p| (p.at, &p.name))
            .chain(t.stream.iter().map(|s| (s.at, &s.name)))
        {
            if names.contains(&one.1.as_str()) {
                return error(one.0, format!("`{}` has a meaning here already", one.1));
            }
            names.push(one.1);
        }
        let object = |when| {
            let spot = Spot { pointer: Value::Param(0), offset: 0, when };
            Kind::Object { name: name.into(), spot }
        };
        let before = self.fields(t.at, def, &object(Moment::Before));
        let mut full = Scope { names: before.names.clone(), old: None };
        for name in &names[def.fields.len()..] {
            let kind = self.part(t.at, &object(Moment::Before), name)?;
            full.names.push((name, Typed { kind, size: ONE }));
        }
        let mut positions = vec![];
        for p in &t.positions {
            positions.push(self.counted(name, t, p)?);
        }
        let ring = match &t.ring {
            Some(ring) => {
                let (memory, _, from, to) = self.ring(ring, &full)?;
                Some(checked::Ring { memory, from, to })
            }
            None => None,
        };
        let mut steps: Vec<checked::Step> = vec![];
        let mut later = self.fields(t.at, def, &object(Moment::After));
        later.old = Some(before.names.clone());
        for step in &t.changes {
            let task = t.tasks.iter().position(|one| one.name == step.task).expect("parsed");
            let only = match &step.only {
                Some(e) => {
                    self.only_about(e, step, t)?;
                    self.when = Moment::After;
                    let truth = self.truth(e, &later);
                    self.when = Moment::Before;
                    let truth = truth?;
                    no_readable(e.at, &truth)?;
                    Some(truth)
                }
                None => None,
            };
            for e in &step.fields {
                let (place, ty) = self.changed(e, &before)?;
                let Some(Changed { from: offset, .. }) = Changed::of(&place, &ty, self.package)
                else {
                    return error(e.at, "this is not a part of the object");
                };
                // What the rest is measured by has to stay.
                let mut fixed = vec![];
                t.positions.iter().for_each(|p| p.every.uses(&mut fixed));
                t.ring.iter().for_each(|r| r.memory.uses(&mut fixed));
                let mut root = e;
                while let ExprKind::Field(inner, _) = &root.kind {
                    root = inner;
                }
                let ExprKind::Name(root) = &root.kind else {
                    return error(e.at, "this is not a field");
                };
                if fixed.iter().any(|(name, _)| name == root) {
                    let message = format!(
                        "`{root}` cannot change, since a position or the ring is measured by it"
                    );
                    return error(e.at, message);
                }
                if steps.iter().any(|s| s.task == task && s.offset == offset) {
                    let message = format!("this says twice how `{}` changes it", step.task);
                    return error(e.at, message);
                }
                steps.push(checked::Step { task, offset, ty, only: only.clone() });
            }
        }
        let inner = self.inner(name, t, &before)?;
        let mut owns: Vec<checked::Owned> = vec![];
        for own in &t.owns {
            let task = t.tasks.iter().position(|one| one.name == own.task).expect("parsed");
            for e in &own.fields {
                let (place, ty) = self.changed(e, &before)?;
                let found = Changed::of(&place, &ty, self.package);
                let (Some(Changed { from: offset, .. }), Some(size)) =
                    (found, ty.size(self.package))
                else {
                    return error(e.at, "this is not a part of the object");
                };
                let meets = |at: u64, n: u64| at < offset + size && offset < at + n;
                let extent = |ty: &Type| ty.size(self.package).unwrap_or(0);
                if inner.iter().any(|i| meets(i.offset, extent(&Type::Rec(i.ty.clone())))) {
                    let message = "several tasks use an object in there, so this belongs in the \
                                   rules of its type";
                    return error(e.at, message);
                }
                if steps.iter().any(|s| meets(s.offset, extent(&s.ty)))
                    || owns.iter().any(|o| meets(o.offset, o.size))
                {
                    let message = "something else is said about who uses this";
                    return error(e.at, message);
                }
                let mut fixed = vec![];
                t.positions.iter().for_each(|p| p.every.uses(&mut fixed));
                t.ring.iter().for_each(|r| r.memory.uses(&mut fixed));
                let mut names = vec![];
                e.uses(&mut names);
                if let Some((name, _)) = names.iter().find(|n| fixed.contains(n)) {
                    let message = format!(
                        "`{name}` cannot change, since a position or the ring is measured by it"
                    );
                    return error(e.at, message);
                }
                owns.push(checked::Owned { task, offset, size });
            }
        }
        let tasks = t.tasks.iter().map(|task| task.name.clone()).collect();
        let (ty, stream) = (def.source_name.clone(), t.stream.is_some());
        let shared = Shared { ty, tasks, stream, positions, ring, steps, owns, inner };
        self.uses.insert(name.into(), shared.clone());
        Ok(Some(shared))
    }

    /// The objects inside of one that several tasks use too, and which of its
    /// tasks is which one there. A task that nothing is said about has the role
    /// with its own name, if there is one.
    fn inner(
        &mut self,
        name: &str,
        t: &'d syntax::Type,
        fields: &Scope,
    ) -> Result<Vec<checked::Inner>> {
        let mut said = vec![];
        for p in &t.plays {
            let task = t.tasks.iter().position(|one| one.name == p.task).expect("parsed");
            let Kind::Object { spot, name } = self.expr(&p.of, fields)?.kind else {
                return error(p.of.at, "only an object inside of this one has roles");
            };
            said.push((p, task, spot.offset, name));
        }
        let mut found = vec![];
        let mut waiting = vec![(0, name.to_string())];
        while let Some((at, name)) = waiting.pop() {
            for f in self.parts(&name) {
                let (Type::Rec(ty), Some(offset)) = (&f.ty, f.offset) else { continue };
                let offset = at + offset;
                let mut uses = None;
                for i in self.items_about(ty).to_vec() {
                    uses = uses.or(self.shared(ty, self.definitions.types[i])?);
                }
                let Some(uses) = uses else {
                    waiting.push((offset, ty.clone()));
                    continue;
                };
                let same = |task: &syntax::Name| uses.tasks.iter().position(|r| *r == task.name);
                let mut roles: Vec<Option<usize>> = t.tasks.iter().map(same).collect();
                for (task, role) in roles.iter_mut().enumerate() {
                    let mut own =
                        said.iter().filter(|(_, n, o, k)| (*n, *o, k) == (task, offset, ty));
                    let Some((p, ..)) = own.next() else { continue };
                    if let Some((p, ..)) = own.next() {
                        return error(p.at, "a task has only one role for each object");
                    }
                    *role = uses.tasks.iter().position(|r| *r == p.role);
                    if role.is_none() {
                        let all = uses.tasks.join("`, `");
                        let message = format!("there is no task `{}`, only `{all}`", p.role);
                        return error(p.at, message);
                    }
                }
                for (a, role) in roles.iter().enumerate() {
                    if let Some(role) = role
                        && let Some(b) = roles[..a].iter().position(|r| *r == Some(*role))
                    {
                        let message = format!(
                            "`{}` and `{}` cannot both be the `{}` of the same object",
                            t.tasks[b].name, t.tasks[a].name, uses.tasks[*role]
                        );
                        return error(t.at, message);
                    }
                }
                found.push(checked::Inner { offset, ty: ty.clone(), roles: roles.clone() });
                for deeper in &uses.inner {
                    let role = |r: &Option<usize>| r.and_then(|r| deeper.roles[r]);
                    let roles = roles.iter().map(role).collect();
                    let offset = offset + deeper.offset;
                    found.push(checked::Inner { offset, ty: deeper.ty.clone(), roles });
                }
                said.retain(|(_, _, o, k)| (*o, k) != (offset, ty));
            }
        }
        if let Some((p, ..)) = said.first() {
            let message = "several tasks use this only if the rules of its type say so, and an \
                           object around it can have no roles of its own";
            return error(p.of.at, message);
        }
        found.sort_by_key(|i| i.offset);
        Ok(found)
    }

    /// What a task keeps to can only be about what it changes there, and what
    /// never changes: anything else may be different by then.
    fn only_about(&self, e: &Expr, step: &syntax::Step, t: &syntax::Type) -> Result<()> {
        let root = |mut e: &Expr| loop {
            match &e.kind {
                ExprKind::Field(inner, _) => e = inner,
                ExprKind::Name(name) | ExprKind::Old(name) => return Some(name.clone()),
                _ => return None,
            }
        };
        let own: Vec<_> = step.fields.iter().filter_map(root).collect();
        let changed: Vec<_> = t.changes.iter().flat_map(|s| &s.fields).filter_map(root).collect();
        let mut waiting = vec![e];
        while let Some(e) = waiting.pop() {
            if let ExprKind::Name(name) | ExprKind::Old(name) = &e.kind
                && changed.contains(name)
                && !own.contains(name)
            {
                let message =
                    format!("`{name}` can change at any time, so this cannot be about it");
                return error(e.at, message);
            }
            waiting.extend(e.children());
        }
        Ok(())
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
        let mut own = program.params.iter().filter(|p| !Given::of(p).is_result());
        for (i, (p, (name, given))) in l.params.iter().zip(&params.names).enumerate() {
            let own = own.next().expect("as many as there are names");
            if own.refers.is_some() {
                // It always refers to the same thing.
                let skipped = program.params.len() - l.params.len();
                let kind = later(&given.kind, i + skipped);
                scope.add(p.at, name, Typed { kind, size: ONE }, self.definitions)?;
                continue;
            }
            let own = own.source_name.as_deref().unwrap_or(name);
            let now = match (&locals(own)[..], &given.kind) {
                ([], _) => given.clone(),
                ([v], Kind::Record { name, .. }) if v.ty == Type::Ptr => {
                    let value = Value::Held(v.name.clone(), name.clone());
                    Typed { kind: Kind::Record { name: name.clone(), value }, size: ONE }
                }
                // One whose address the code needs is in memory.
                ([v], Kind::Fixed { signed, width, .. }) if v.ty == Type::Ptr => {
                    let pointer = Value::Local(v.name.clone());
                    let value = Spot { pointer, offset: 0, when: Moment::After };
                    let value = value.load(&Type::Bv(*width));
                    let kind = Kind::Fixed { signed: *signed, width: *width, value };
                    Typed { kind, size: ONE }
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
                Type::Ptr => {
                    let spot = Spot { pointer: value.clone(), offset: 0, when: Moment::After };
                    let ty = local_object(self.package, program, &v.name);
                    ty.and_then(|ty| self.object(&ty, spot)).unwrap_or(Kind::Pointer(value))
                }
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
        params: &[Given],
        returns: &Type,
    ) -> Result<checked::Contract> {
        let place = params.iter().position(Given::is_result);
        let place = place.map(|i| (i, params[i].refers.expect("a result")));
        for l in &c.lets {
            let value = self.expr(&l.value, &scope)?;
            scope.add(l.at, &l.name, value, self.definitions)?;
        }
        for by in &c.by {
            let refers = params.iter().filter_map(|p| p.refers);
            let mut tasks: Vec<&str> = refers.flat_map(|r| self.tasks_of(&r.ty)).collect();
            tasks.sort();
            tasks.dedup();
            if !tasks.contains(&by.name.as_str()) {
                let message = match tasks.is_empty() {
                    true => {
                        "nothing says that several tasks use what this function is given; that \
                             takes `tasks` in the rules of a type"
                            .into()
                    }
                    false => {
                        format!("there is no task `{}`, only `{}`", by.name, tasks.join("`, `"))
                    }
                };
                return error(by.at, message);
            }
        }
        let mut requires = vec![];
        for e in &c.requires {
            let all = joined(e.at, self.truth(e, &scope)?)?;
            requires.extend(all.into_iter().map(|t| (e.at, t)));
        }
        let mut changes = vec![];
        let mut changed = vec![];
        for e in &c.changes {
            let (value, ty) = self.changed(e, &scope)?;
            changed.extend(Changed::of(&value, &ty, self.package));
            changes.push((value, ty));
        }
        let mut scope_after = self.afterwards(&scope, c, params)?;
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
            self.when = Moment::After;
            let outcome = match &case.outcome {
                Outcome::Unspecified => checked::Outcome::Unspecified,
                Outcome::Raises(kind) => self.raises(case.at, kind, instance)?,
                Outcome::Leaves(e) => {
                    if *returns != Type::Unit || place.is_some() {
                        let message = "the function returns something, so write `returns …`";
                        return error(case.at, message);
                    }
                    let truth = self.truth(e, &scope_after)?;
                    after(e.at, &truth)?;
                    checked::Outcome::Such(truth)
                }
                Outcome::Returns(e) if place.is_some() => {
                    let message = "describe this result with `returns some … where …`";
                    return error(e.at, message);
                }
                Outcome::Returns(e) => {
                    let value = self.expr(e, &scope_after)?;
                    let value = self.result(e.at, value, returns)?;
                    no_readable(e.at, &Truth::Of(value.clone().into()))?;
                    checked::Outcome::Returns(value)
                }
                Outcome::Such(name, e) => {
                    let kind = match returns {
                        Type::Unit if let Some((i, refers)) = place => {
                            let (pointer, when) = (Value::Param(i), Moment::After);
                            let spot = Spot { pointer, offset: 0, when };
                            self.object(&refers.ty, spot).expect("an object")
                        }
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
                    let given = scope_after.names.len();
                    let kind = Typed { kind, size: ONE };
                    scope_after.add(case.at, name, kind, self.definitions)?;
                    let truth = self.truth(e, &scope_after)?;
                    scope_after.names.truncate(given);
                    after(e.at, &truth)?;
                    checked::Outcome::Such(truth)
                }
            };
            self.when = Moment::Before;
            cases.push(checked::Case { at: case.at, when, outcome });
        }
        let mut written = c.params.iter();
        let names: Vec<String> = params
            .iter()
            .map(|p| match p.is_result() {
                true => "(result)".into(),
                false => written.next().expect("as many as there are").name.clone(),
            })
            .collect();
        let (given, kept) = self.rules(params, &names, returns, &changed)?;
        let shared = self.all_shared(params)?;
        Ok(checked::Contract {
            instance: instance.into(),
            function: c.function.clone(),
            at: c.at,
            params: checked_params(&names, params),
            by: c.by.iter().map(|by| by.name.clone()).collect(),
            shared,
            returns: returns.clone(),
            requires,
            given,
            kept,
            changes,
            cases,
            assumed: c.assumed.clone(),
        })
    }

    /// An object that a function may change: where it is, and its type.
    fn changed(&mut self, e: &Expr, scope: &Scope) -> Result<(Value, Type)> {
        let value = self.expr(e, scope)?;
        let held = match &value.kind {
            Kind::Truth(Truth::Of(v)) => Some(&**v),
            Kind::Fixed { value: v, .. } | Kind::Bits { value: v, .. } | Kind::Pointer(v) => {
                Some(v)
            }
            _ => None,
        };
        let place = match (&value.kind, held) {
            (Kind::Object { name, spot }, _) => Some((spot.address(), Type::Rec(name.clone()))),
            (_, Some(Value::Load(load))) => {
                let Load { pointer, offset, ty, .. } = (**load).clone();
                Some((Spot { pointer, offset, when: Moment::Before }.address(), ty))
            }
            _ => None,
        };
        place.ok_or(()).or_else(|()| {
            error(e.at, "only an object that the function is given a reference to can be changed")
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
            (Kind::Pointer(v), Type::Ptr) => v,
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
        self.named(p.at, &p.ty)
    }

    fn named(&self, at: Place, name: &str) -> Result<Ty> {
        if let Some((signed, width)) = fixed_width(name) {
            return Ok(Ty::Fixed { signed, width });
        }
        match name {
            "bool" => return Ok(Ty::Bool),
            "int" => return Ok(Ty::Number),
            "pointer" => return Ok(Ty::Pointer),
            _ => {}
        }
        if let ["sequence", "of", element] = name.split_whitespace().collect::<Vec<_>>()[..] {
            return match element {
                "uint8" => Ok(Ty::Sequence),
                _ => error(at, "only a `sequence of uint8` can be used so far"),
            };
        }
        match types_named(self.package, name)[..] {
            [one] => Ok(Ty::Record(one.name.clone())),
            [] => error(at, format!("there is no type `{name}`")),
            [a, b, ..] => {
                let (a, b) = (&a.source_name, &b.source_name);
                error(at, format!("`{name}` can mean `{a}` or `{b}`"))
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
            Ty::Sequence => {
                let (size, when) = (Number::Unbounded(value.clone().into()), Moment::Before);
                Kind::Sequence(Bytes { pointer: value, size, when }.into())
            }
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
            (Kind::Object { name, spot }, Ty::Record(wanted)) if name == *wanted => {
                Kind::Object { name, spot }
            }
            (kind @ Kind::Pointer(_), Ty::Pointer) => kind,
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
            ExprKind::Slice(data, from, to) => {
                let data = self.expr(data, scope)?;
                let Kind::Stream(of) = data.kind else {
                    let shown = data.kind.describe();
                    return error(e.at, format!("this has to be a stream, but is {shown}"));
                };
                let (from, m) = self.number(from, scope)?;
                let (to, n) = self.number(to, scope)?;
                Typed { kind: Kind::Part(of, from, to), size: inside(&[data.size, m, n], 0) }
            }
            ExprKind::If(condition, then, otherwise) => {
                let (condition, m) = self.sized_truth(condition, scope)?;
                let then = self.expr(then, scope)?;
                let otherwise_at = otherwise.at;
                let otherwise = self.expr(otherwise, scope)?;
                let condition = Arc::new(condition);
                let whole = |k: &Kind| match k {
                    Kind::Fixed { signed, width, .. } => Some((*signed, *width)),
                    _ => None,
                };
                let same = whole(&then.kind).filter(|one| whole(&otherwise.kind) == Some(*one));
                if let (Kind::Truth(a), Kind::Truth(b)) = (&then.kind, &otherwise.kind) {
                    let yes = Truth::And(condition.clone(), a.clone().into());
                    let no = Truth::And(Truth::Not(condition).into(), b.clone().into());
                    let size = inside(&[m, m, then.size, otherwise.size], 0);
                    let size = Size { depth: size.depth.saturating_add(2), ..size };
                    return Ok(Typed { kind: Kind::Truth(Truth::Or(yes.into(), no.into())), size });
                }
                let (a, n) = number(e.at, then)?;
                let (b, o) = number(otherwise_at, otherwise)?;
                let either = Number::If(condition, a.into(), b.into());
                let kind = match same {
                    // It has the type of both.
                    Some((signed, width)) => {
                        Kind::Fixed { signed, width, value: Value::Wrap(width, either) }
                    }
                    None => Kind::Number(either),
                };
                Typed { kind, size: inside(&[m, n, o], n.bits.max(o.bits)) }
            }
            ExprKind::Sum(sum) => self.sum(sum, scope)?,
            ExprKind::Old(name) => {
                let Some(old) = &scope.old else {
                    let message = "`old` only has a meaning in what a loop keeps, and in what \
                                   a function returns or leaves";
                    return error(e.at, message);
                };
                match old.iter().find(|(n, _)| n == name) {
                    Some((_, value)) => value.clone(),
                    None => return error(e.at, format!("`{name}` is not a parameter")),
                }
            }
        })
    }

    fn sequence(&mut self, e: &Expr, scope: &Scope) -> Result<(Arc<Bytes>, Size)> {
        let value = self.expr(e, scope)?;
        match value.kind {
            Kind::Sequence(s) => Ok((s, value.size)),
            other => error(e.at, format!("this has to be a sequence, but is {}", other.describe())),
        }
    }

    /// A pointer and a number of bytes.
    fn bytes(
        &mut self,
        at: Place,
        pointer: &Expr,
        count: &Expr,
        scope: &Scope,
    ) -> Result<(Bytes, Size)> {
        let value = self.expr(pointer, scope)?;
        let Kind::Pointer(place) = value.kind else {
            let shown = value.kind.describe();
            return error(pointer.at, format!("this has to be a pointer, but is {shown}"));
        };
        let mut bytes = self.expr(count, scope)?;
        // There is only one way to read a number of bytes.
        if let Kind::Bits { width, value } = bytes.kind {
            bytes.kind = Kind::Fixed { signed: false, width, value };
        }
        let (size, n) = number(count.at, bytes)?;
        if n.bits > 128 {
            return error(at, "this number of bytes can get too large");
        }
        let found = Bytes { pointer: place, size, when: self.when };
        Ok((found, inside(&[value.size, n], 0)))
    }

    /// The bytes that an object in memory takes up: its own, and those of the
    /// rings in it.
    fn occupied(&mut self, object: &Expr, scope: &Scope) -> Result<Vec<Bytes>> {
        let value = self.expr(object, scope)?;
        let Kind::Object { name, spot } = &value.kind else {
            let shown = value.kind.describe();
            return error(
                object.at,
                match value.kind {
                    Kind::Record { .. } => "this object is not in memory".into(),
                    Kind::Pointer(_) => "this is a pointer: `apart` also needs to know how many \
                                         bytes there are, as in `apart(p, m, q, n)`"
                        .into(),
                    _ => format!("this has to be an object, but is {shown}"),
                },
            );
        };
        let Some(size) = Type::Rec(name.clone()).size(self.package) else {
            return error(object.at, "how many bytes this object takes up is not known");
        };
        let size = Number::Constant(size.into());
        let mut all = vec![Bytes { pointer: spot.address(), size, when: spot.when }];
        self.rings_of(name, &value.kind, &mut all)?;
        Ok(all)
    }

    fn rings_of(&mut self, name: &str, it: &Kind, all: &mut Vec<Bytes>) -> Result<()> {
        for i in self.items_about(name).to_vec() {
            let t = self.definitions.types[i];
            if let Some(ring) = &t.ring {
                let def = self.package.types.iter().find(|d| d.name == name).expect("validated");
                let fields = self.fields(t.at, def, it);
                let Kind::Object { spot, .. } = it else { unreachable!("in memory") };
                let before = std::mem::replace(&mut self.when, spot.when);
                let memory = self.sequence(&ring.memory, &fields);
                self.when = before;
                all.push((*memory?.0).clone());
            }
        }
        for f in self.parts(name) {
            if let Type::Rec(inner) = &f.ty {
                let field = self.part(Place { line: 0, column: 0 }, it, &f.name)?;
                self.rings_of(inner, &field, all)?;
            }
        }
        Ok(())
    }

    /// `memory(p, n)`, `readable(p, n)`, `apart(p, n, q, m)`, `apart(a, b)` and
    /// `size(data)`.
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
            ("holds", [part]) => {
                let held = self.expr(part, scope)?;
                let Kind::Part(of, from, to) = held.kind else {
                    let shown = held.kind.describe();
                    let message = format!(
                        "`holds` takes a part of a stream, such as `data[a .. b]`, but this is {shown}"
                    );
                    return error(part.at, message);
                };
                let bytes = self.memory_of(at, &of)?;
                let holds = Holds { bytes, of, from, to, ring: true };
                let size = inside(&[held.size], 0);
                Typed { kind: Kind::Truth(Truth::Holds(holds.into())), size }
            }
            ("waits" | "nobody_waits", [flag, condition]) => {
                let earlier = "this is about a moment during the call, not before it";
                let mut waiting = vec![condition];
                while let Some(e) = waiting.pop() {
                    if let ExprKind::Old(_) = &e.kind {
                        return error(e.at, earlier);
                    }
                    waiting.extend(e.children());
                }
                let mut set = self.expr(flag, scope)?;
                self.unwrap(flag.at, &mut set.kind)?;
                let load = match &set.kind {
                    Kind::Bits { value: Value::Load(l), .. }
                    | Kind::Fixed { value: Value::Load(l), .. } => (**l).clone(),
                    other => {
                        let shown = other.describe();
                        let message = format!("a flag is an integer in an object, not {shown}");
                        return error(flag.at, message);
                    }
                };
                // It is about a moment during the call.
                let now = |v: &Typed| {
                    let shown = format!("{:?}", v.kind);
                    !shown.contains("Before") && !shown.contains("Result")
                };
                let names = scope.names.iter().filter(|(_, v)| now(v)).cloned().collect();
                let during = Scope { names, old: None };
                let truth = self.sized_truth(condition, &during)?;
                no_readable(condition.at, &truth.0)?;
                if load.when != Moment::After {
                    return error(flag.at, earlier);
                }
                let nobody = name == "nobody_waits";
                let waits = checked::Waits { flag: load, condition: truth.0, nobody };
                let size = inside(&[set.size, truth.1], 0);
                Typed { kind: Kind::Truth(Truth::Waits(waits.into())), size }
            }
            ("waits" | "nobody_waits", _) => {
                return error(at, format!("`{name}` takes a flag and a condition"));
            }
            ("holds", _) => {
                return error(at, "`holds` takes a part of a stream, such as `data[a .. b]`");
            }
            ("memory" | "readable" | "writable", [pointer, count]) => {
                let (bytes, size) = self.bytes(at, pointer, count, scope)?;
                let kind = match name {
                    "memory" => Kind::Sequence(bytes.into()),
                    "writable" => Kind::Truth(Truth::Writable(bytes.into())),
                    _ => Kind::Truth(Truth::Readable(bytes.into())),
                };
                Typed { kind, size }
            }
            ("apart", [p, m, q, n]) => {
                let (a, m) = self.bytes(at, p, m, scope)?;
                let (b, n) = self.bytes(at, q, n, scope)?;
                let kind = Kind::Truth(Truth::Apart(a.into(), b.into()));
                Typed { kind, size: inside(&[m, n], 0) }
            }
            ("apart", [a, b]) => {
                let (a, b) = (self.occupied(a, scope)?, self.occupied(b, scope)?);
                Typed { kind: Kind::Truth(all_apart(&a, &b)), size: ONE }
            }
            ("apart", [a, p, n]) => {
                let a = self.occupied(a, scope)?;
                let (b, size) = self.bytes(at, p, n, scope)?;
                let kind = Kind::Truth(all_apart(&a, &[b]));
                Typed { kind, size: inside(&[size], 0) }
            }
            ("apart", _) => {
                return error(
                    at,
                    "`apart` takes two objects, two pairs of a pointer and a number of bytes, or \
                     an object and such a pair",
                );
            }
            ("size", _) => return error(at, "`size` takes one sequence"),
            ("memory" | "readable" | "writable", _) => {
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
        let inside_of = |all: &mut Vec<Filling>, by: i32| {
            if let Some(f) = all.last_mut() {
                f.sums = f.sums.saturating_add_signed(by);
            }
        };
        inside_of(&mut self.filling, 1);
        let value = self.number(&sum.value, &inner);
        inside_of(&mut self.filling, -1);
        let (value, o) = value?;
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
        let first = self.expr(a, scope)?;
        if let Kind::Pointer(pointer) = first.kind {
            let (by, n) = self.number(b, scope)?;
            let by = match how {
                Arithmetic::Add => by,
                Arithmetic::Subtract => {
                    Number::Subtract(Number::Constant(0.into()).into(), by.into())
                }
                _ => return error(at, "a pointer can only be moved, with `+` and `-`"),
            };
            let kind = Kind::Pointer(Value::Moved(pointer.into(), by.into()));
            return Ok(Typed { kind, size: inside(&[first.size, n], 0) });
        }
        let (x, m) = number(a.at, first)?;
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
        Ok(Typed { kind: self.part(at, &record.kind, field)?, size })
    }

    /// A field of an object.
    fn part(&mut self, at: Place, of: &Kind, field: &str) -> Result<Kind> {
        let (Kind::Record { name, .. } | Kind::Object { name, .. }) = of else {
            return error(at, format!("this has no field `{field}`: it is {}", of.describe()));
        };
        let def = self.package.types.iter().find(|t| t.name == *name).expect("found before");
        let Some(found) = def.fields.iter().find(|f| f.name == field) else {
            if let Some(kind) = self.beside(at, of, field)? {
                return Ok(kind);
            }
            return error(at, format!("`{}` has no field `{field}`", def.source_name));
        };
        let unusable = || format!("specs cannot use the field `{field}` yet");
        let value = match of {
            Kind::Record { value, .. } => Value::Field(value.clone().into(), field.into()),
            Kind::Object { spot, .. } => {
                let spot = found.offset.map(|offset| spot.field(offset));
                let part = spot.and_then(|spot| self.object(&found.ty, spot));
                return part.ok_or(()).or_else(|()| error(at, unusable()));
            }
            _ => unreachable!("see above"),
        };
        Ok(match &found.ty {
            Type::Bool => Kind::Truth(Truth::Of(value.into())),
            Type::Bv(width) => Kind::Bits { width: *width, value },
            Type::Int => Kind::Number(Number::Unbounded(value.into())),
            Type::Rec(name) => Kind::Record { name: name.clone(), value },
            Type::Ptr => Kind::Pointer(value),
            _ => return error(at, unusable()),
        })
    }

    /// What a type says that its objects have besides their fields.
    fn beside(&mut self, at: Place, of: &Kind, wanted: &str) -> Result<Option<Kind>> {
        let (Kind::Record { name, .. } | Kind::Object { name, .. }) = of else {
            return Ok(None);
        };
        let mut items = self.items_about(name).iter().map(|i| self.definitions.types[*i]);
        let found = items.find_map(|t| {
            let index = t.positions.iter().position(|p| p.name == wanted);
            let stream = t.stream.as_ref().is_some_and(|s| s.name == wanted);
            (stream || index.is_some()).then_some(index)
        });
        let Some(index) = found else { return Ok(None) };
        let Kind::Object { name, spot } = of else {
            return error(at, format!("only an object in memory has `{wanted}`"));
        };
        let Spot { pointer, offset, when } = spot.clone();
        let of = Object { ty: name.clone(), pointer, offset };
        Ok(Some(match index {
            Some(index) => {
                let mut items = self.items_about(name).iter().map(|i| self.definitions.types[*i]);
                let t = items.find(|t| !t.positions.is_empty()).expect("just found");
                let is = self.counted(name, t, &t.positions[index])?.into();
                Kind::Number(Number::Position(Count { of, index, is, when }.into()))
            }
            None => Kind::Stream(of),
        }))
    }

    /// An object that only wraps a number stands for it.
    fn unwrap(&mut self, at: Place, kind: &mut Kind) -> Result<()> {
        while let Kind::Record { name, .. } | Kind::Object { name, .. } = &*kind {
            let def = self.package.types.iter().find(|t| t.name == *name).expect("validated");
            let [field] = &def.fields[..] else { break };
            *kind = self.part(at, kind, &field.name)?;
        }
        Ok(())
    }

    /// `uint32(…)`: the lowest bits of a number.
    fn wrap(&mut self, e: &Expr, signed: bool, width: u32, scope: &Scope) -> Result<Typed> {
        let mut value = self.expr(e, scope)?;
        self.unwrap(e.at, &mut value.kind)?;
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
        if d.decreases.is_some() {
            return self.apply_recursive(at, d, args);
        }
        if self.active.contains(&d.name.as_str()) {
            let hint = match self.active.last() == Some(&d.name.as_str()) {
                true => "; if it gets closer to an end each time, say how with `decreases …`",
                false => "",
            };
            return error(at, format!("the definition of `{}` leads back to itself{hint}", d.name));
        }
        // Each level of definitions uses some of the stack.
        if self.level >= limits::NESTING {
            return error(at, "definitions are nested too deeply");
        }
        let mut scope = Scope::default();
        for (p, (at, value)) in d.params.iter().zip(args) {
            scope.add(p.at, &p.name, self.convert(at, value, p)?, self.definitions)?;
        }
        self.active.push(&d.name);
        self.level += 1;
        let result = self.expr(&d.value, &scope);
        self.level -= 1;
        self.active.pop();
        // Its own text may be in another chapter, so the place is given here.
        result.or_else(|e| match e.at == at {
            true => Err(e),
            false => error(at, format!("in the definition of `{}`, {}", d.name, e.message)),
        })
    }

    /// A definition that uses itself is not filled in.
    fn apply_recursive(
        &mut self,
        at: Place,
        d: &'a Define,
        args: Vec<(Place, Typed)>,
    ) -> Result<Typed> {
        let own = self.filling.iter().position(|f| f.name == d.name);
        if own.is_some_and(|n| n + 1 < self.filling.len()) {
            return error(at, format!("the definition of `{}` leads back to itself", d.name));
        }
        if let Some(f) = self.filling.last_mut().filter(|_| own.is_some()) {
            if f.measured {
                return error(at, "`decreases` cannot use the definition itself");
            }
            if f.sums > 0 {
                return error(at, format!("`{}` cannot use itself in a sum yet", d.name));
            }
            f.used = true;
        }
        let (mut given, mut moments, mut sizes) = (vec![], vec![], vec![]);
        let mut slot = 0;
        for (p, (at, value)) in d.params.iter().zip(args) {
            let value = self.convert(at, value, p)?;
            sizes.push(value.size);
            slot += 1;
            given.push(match value.kind {
                Kind::Number(n) => Argument::Number(n),
                Kind::Truth(t) => Argument::Truth(t),
                Kind::Fixed { value, .. } => Argument::Value(value),
                Kind::Sequence(bytes) => {
                    slot += 1;
                    if own.is_none() {
                        moments.push(bytes.when);
                        given.push(Argument::Value(bytes.pointer.clone()));
                        given.push(Argument::Number(bytes.size.clone()));
                    } else if bytes.pointer != Value::Slot(slot - 2) {
                        let message = format!(
                            "where `{}` uses itself, it has to pass on `{}` as it is",
                            d.name, p.name
                        );
                        return error(at, message);
                    }
                    continue;
                }
                // Such a parameter is refused where it is defined.
                _ => return self.recursive(d, moments).and(error(at, "this cannot be passed on")),
            });
        }
        // What it can be is not known, so a wide number.
        let truth = |truth, a, b, size| Typed {
            kind: if truth { Kind::Truth(a) } else { Kind::Number(b) },
            size: inside(size, 128),
        };
        if own.is_some() {
            let given = Arc::new(given);
            let f = self.filling.last().expect("it is the last one");
            return Ok(truth(f.truth, Truth::Again(given.clone()), Number::Again(given), &sizes));
        }
        let (of, size) = self.recursive(d, moments).or_else(|e| match e.at == at {
            true => Err(e),
            false => error(at, format!("in the definition of `{}`, {}", d.name, e.message)),
        })?;
        sizes.push(size);
        let is_truth = matches!(of.body, Body::Truth(_));
        let it = Arc::new(Applied { of, args: given });
        Ok(truth(is_truth, Truth::Applied(it.clone()), Number::Applied(it), &sizes))
    }

    /// Reads a definition that uses itself.
    fn recursive(&mut self, d: &'a Define, moments: Vec<Moment>) -> Result<(Arc<Recursive>, Size)> {
        let key = (d.name.as_str(), moments);
        if let Some(done) = self.done.get(&key) {
            return Ok(done.clone());
        }
        if self.level >= limits::NESTING {
            return error(d.at, "definitions are nested too deeply");
        }
        let (mut scope, mut slots) = (Scope::default(), vec![]);
        let mut when = key.1.iter().copied();
        for p in &d.params {
            let ty = self.written(p)?;
            let value = Value::Slot(slots.len());
            let kind = match &ty {
                Ty::Sequence => {
                    let when = when.next().expect("one for each sequence");
                    slots.extend([Slot::Pointer(when), Slot::Size]);
                    let size = Number::Unbounded(Value::Slot(slots.len() - 1).into());
                    Kind::Sequence(Bytes { pointer: value, size, when }.into())
                }
                Ty::Number | Ty::Bool | Ty::Fixed { .. } => {
                    slots.push(match ty {
                        Ty::Number => Slot::Number,
                        Ty::Bool => Slot::Truth,
                        Ty::Fixed { width, .. } => Slot::Fixed(width),
                        _ => unreachable!("see above"),
                    });
                    self.typed(value, &ty).kind
                }
                _ => {
                    let message = format!(
                        "`{}` uses itself, so it can only be given numbers, truth values and \
                         sequences",
                        d.name
                    );
                    return error(p.at, message);
                }
            };
            let size = Size { bits: 128, ..ONE };
            scope.add(p.at, &p.name, Typed { kind, size }, self.definitions)?;
        }
        let truth = self.says_truth(&d.value, d, 100) == Some(true);
        let new = Filling { name: d.name.clone(), used: false, truth, sums: 0, measured: true };
        self.filling.push(new);
        // Definitions that it uses may well use it in turn, but only once.
        let active = std::mem::take(&mut self.active);
        self.level += 1;
        let read = self.recursive_parts(d, &scope);
        self.level -= 1;
        self.active = active;
        let used = self.filling.pop().expect("just added").used;
        let (decreases, body, size) = read?;
        if !used {
            let message = format!("`{}` does not use itself, so nothing `decreases`", d.name);
            return error(d.at, message);
        }
        let done = (
            Arc::new(Recursive { name: d.name.clone(), slots, decreases, body, depth: size.depth }),
            size,
        );
        self.done.insert(key, done.clone());
        Ok(done)
    }

    fn recursive_parts(&mut self, d: &'a Define, scope: &Scope) -> Result<(Number, Body, Size)> {
        let measure = d.decreases.as_ref().expect("it uses itself");
        let (decreases, m) = self.number(measure, scope)?;
        let f = self.filling.last_mut().expect("just added");
        f.measured = false;
        let (body, n) = match f.truth {
            true => {
                let (truth, size) = self.sized_truth(&d.value, scope)?;
                (Body::Truth(truth), size)
            }
            false => {
                let (number, size) = self.number(&d.value, scope)?;
                (Body::Number(number), size)
            }
        };
        Ok((decreases, body, inside(&[m, n], 0)))
    }

    /// Whether a definition that uses itself is true or false, as far as its
    /// form shows. Where it uses itself, nothing can be seen.
    fn says_truth(&self, e: &Expr, of: &Define, left: u32) -> Option<bool> {
        let left = left.checked_sub(1)?;
        match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Not(_)
            | ExprKind::And(..)
            | ExprKind::Or(..)
            | ExprKind::Compare(..) => Some(true),
            ExprKind::If(_, a, b) => {
                self.says_truth(a, of, left / 2).or_else(|| self.says_truth(b, of, left / 2))
            }
            ExprKind::Call(name, _) | ExprKind::Name(name) => {
                if let Some(p) = of.params.iter().find(|p| p.name == *name) {
                    return Some(p.ty.trim() == "bool");
                }
                match self.definitions.get(name) {
                    Some(d) if d.name == of.name => None,
                    Some(d) => self.says_truth(&d.value, d, left),
                    None => Some(false),
                }
            }
            _ => Some(false),
        }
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

    fn compare(&mut self, at: Place, how: Comparison, a: Typed, b: Typed) -> Result<Truth> {
        let (x, y) = (a.kind.describe(), b.kind.describe());
        let equality = matches!(how, Comparison::Equal | Comparison::NotEqual);
        if let (Kind::Sequence(bytes), Kind::Part(of, from, to))
        | (Kind::Part(of, from, to), Kind::Sequence(bytes)) = (&a.kind, &b.kind)
        {
            if how != Comparison::Equal {
                return error(at, "memory and a part of a stream can only be compared with `==`");
            }
            let (from, to) = (from.clone(), to.clone());
            let bytes = (**bytes).clone();
            return Ok(Truth::Holds(Holds { bytes, of: of.clone(), from, to, ring: false }.into()));
        }
        let same = match (&a.kind, &b.kind) {
            (Kind::Truth(a), Kind::Truth(b)) => {
                Some((Value::Truth(a.clone()), Value::Truth(b.clone())))
            }
            (Kind::Bits { width: m, value: a }, Kind::Bits { width: n, value: b }) if m == n => {
                Some((a.clone(), b.clone()))
            }
            (Kind::Pointer(a), Kind::Pointer(b)) => Some((a.clone(), b.clone())),
            (
                Kind::Object { name: m, .. } | Kind::Record { name: m, .. },
                Kind::Object { name: n, .. } | Kind::Record { name: n, .. },
            ) if m == n
                && equality
                && !matches!((&a.kind, &b.kind), (Kind::Record { .. }, Kind::Record { .. })) =>
            {
                let same = self.same_object(at, m, &a.kind, &b.kind)?;
                return Ok(match how {
                    Comparison::Equal => same,
                    _ => Truth::Not(same.into()),
                });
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

    /// Two objects are the same if all their fields are.
    fn same_object(&mut self, at: Place, name: &str, a: &Kind, b: &Kind) -> Result<Truth> {
        let def = self.package.types.iter().find(|t| t.name == *name).expect("found before");
        if self.parts(name).len() < def.fields.len() || !self.comparable(name) {
            return error(at, "objects of this type cannot be compared yet");
        }
        let mut all = Truth::Constant(true);
        for f in &def.fields {
            let (x, y) = (self.part(at, a, &f.name)?, self.part(at, b, &f.name)?);
            let same = match (x, y) {
                (x @ (Kind::Object { .. } | Kind::Record { .. }), y) => {
                    let Type::Rec(inner) = &f.ty else { unreachable!("an object") };
                    self.same_object(at, inner, &x, &y)?
                }
                (Kind::Truth(x), Kind::Truth(y)) => {
                    Truth::Same(Value::Truth(x).into(), Value::Truth(y).into())
                }
                (Kind::Bits { value: x, .. }, Kind::Bits { value: y, .. })
                | (Kind::Pointer(x), Kind::Pointer(y)) => Truth::Same(x.into(), y.into()),
                _ => return error(at, "objects of this type cannot be compared yet"),
            };
            all = match all {
                Truth::Constant(true) => same,
                all => Truth::And(all.into(), same.into()),
            };
        }
        Ok(all)
    }

    /// Whether `==` works on every part of a record.
    fn comparable(&self, name: &str) -> bool {
        let def = self.package.types.iter().find(|t| t.name == name).expect("found before");
        def.fields.iter().all(|f| match &f.ty {
            Type::Bool | Type::Bv(_) | Type::Int | Type::Unit | Type::Ptr => true,
            Type::Rec(inner) => self.comparable(inner),
            _ => false,
        })
    }
}

/// None of these has a byte in common with any of those.
fn all_apart(a: &[Bytes], b: &[Bytes]) -> Truth {
    let pairs = a.iter().flat_map(|a| b.iter().map(move |b| (a.clone(), b.clone())));
    let mut each = pairs.map(|(a, b)| Truth::Apart(a.into(), b.into()));
    let first = each.next().expect("at least the objects");
    each.fold(first, |all, one| Truth::And(all.into(), one.into()))
}

/// The same object at the end, given the number of its parameter.
fn later(kind: &Kind, param: usize) -> Kind {
    let load = |v: &Value| match v {
        Value::Load(load) => Value::Load(Load { when: Moment::After, ..(**load).clone() }.into()),
        other => other.clone(),
    };
    match kind {
        Kind::Object { name, spot } => {
            let spot = Spot { when: Moment::After, ..spot.clone() };
            Kind::Object { name: name.clone(), spot }
        }
        Kind::Truth(Truth::Of(v)) => Kind::Truth(Truth::Of(load(v).into())),
        Kind::Fixed { signed, width, value } => {
            Kind::Fixed { signed: *signed, width: *width, value: load(value) }
        }
        Kind::Bits { width, value } => Kind::Bits { width: *width, value: load(value) },
        Kind::Pointer(v) => Kind::Pointer(load(v)),
        other => {
            debug_assert!(false, "parameter {param} is no object");
            other.clone()
        }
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
