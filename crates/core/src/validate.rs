//! The rules a package must follow before anything uses it. They are listed
//! under *Validation* in `docs/CORE.md`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::ops::Op;
use crate::{Error, FORMAT_VERSION, limits};

/// A failed rule, before it is known where in the package it happened.
type Check<T = ()> = Result<T, String>;

fn ensure(condition: bool, message: impl FnOnce() -> String) -> Check {
    if condition { Ok(()) } else { Err(message()) }
}

/// Checks every rule. The first one that fails is reported.
pub fn validate(package: &Package) -> Result<(), Error> {
    let at = |place: String| move |message| Error::Invalid { place, message };
    header(&package.header).map_err(at("header".into()))?;
    let context = Context::new(package).map_err(at("tables".into()))?;
    for (i, entry) in package.source_map.iter().enumerate() {
        location(&entry.location).map_err(at(format!("source {}", i + 1)))?;
    }
    for t in &package.types {
        context.type_def(t).map_err(at(format!("type {:?}", t.name)))?;
    }
    context.record_nesting().map_err(at("types".into()))?;
    let kinds: HashMap<_, _> = package.symbols.iter().map(|s| (s.id.as_str(), s.kind)).collect();
    for s in &package.symbols {
        let check = name(&s.id)
            .and(text(&s.name))
            .and(text(&s.signature))
            .and(location(&s.location))
            .and(owner(s, &kinds));
        check.map_err(at(format!("symbol {:?}", s.id)))?;
    }
    for g in &package.globals {
        global(g).map_err(at(format!("global {:?}", g.name)))?;
    }
    for d in &package.declarations {
        let signature = Signature::of_declaration(d);
        let check = context.signature(&d.instance, &d.symbol, &signature);
        check.map_err(at(format!("declaration {:?}", d.instance)))?;
    }
    for (i, g) in package.gaps.iter().enumerate() {
        context.gap(g).map_err(at(format!("gap {}", i + 1)))?;
    }
    for p in &package.programs {
        Checker::new(&context, p)
            .and_then(|checker| checker.program())
            .map_err(at(format!("program {:?}", p.instance)))?;
    }
    Ok(())
}

fn text(value: &str) -> Check {
    ensure(value.len() <= limits::STRING_BYTES, || "a string is too long".into())
}

fn name(value: &str) -> Check {
    ensure(!value.is_empty(), || "a name is empty".into())?;
    ensure(!value.contains(char::is_control), || "a name has control characters".into())?;
    text(value)
}

fn header(h: &Header) -> Check {
    ensure(h.format_version == FORMAT_VERSION, || "unsupported format version".into())?;
    for value in [&h.adapter_name, &h.adapter_version, &h.language, &h.target] {
        name(value)?;
    }
    text(&h.revision)?;
    ensure(matches!(h.pointer_width, 32 | 64), || "the pointer width is not 32 or 64".into())?;
    unique(h.build_config.iter().map(|(key, _)| key), "build setting")?;
    h.build_config.iter().try_for_each(|(key, value)| name(key).and(text(value)))
}

fn location(l: &Location) -> Check {
    name(&l.file)?;
    let counted = l.begin.line >= 1 && l.begin.column >= 1 && l.end.column >= 1;
    ensure(counted, || "lines and columns are counted from 1".into())?;
    ensure(l.begin <= l.end, || "a location ends before it begins".into())
}

/// Anchors follow a loop or a field through its owner.
fn owner(s: &Symbol, kinds: &HashMap<&str, SymbolKind>) -> Check {
    let (wanted, what) = match s.kind {
        SymbolKind::Loop => (SymbolKind::Function, "function"),
        SymbolKind::Field => (SymbolKind::Type, "type"),
        _ => return ensure(s.owner.is_none(), || "only loops and fields have an owner".into()),
    };
    let found = s.owner.as_deref().and_then(|owner| kinds.get(owner));
    ensure(found == Some(&wanted), || format!("its owner is not a {what} symbol"))
}

fn global(g: &Global) -> Check {
    name(&g.name)?;
    text(&g.source_type)?;
    alignment(g.align)?;
    match &g.constant {
        Some(bytes) => ensure(bytes.len() as u64 == g.size, || {
            format!("it has size {} but {} bytes", g.size, bytes.len())
        }),
        None => Ok(()),
    }
}

fn alignment(align: u64) -> Check {
    ensure(align.is_power_of_two(), || format!("alignment {align} is not a power of two"))
}

fn unique<'a>(names: impl Iterator<Item = &'a String>, what: &str) -> Check {
    let mut seen = HashSet::new();
    for item in names {
        ensure(seen.insert(item), || format!("{what} {item:?} appears twice"))?;
    }
    Ok(())
}

struct Signature<'a> {
    params: Vec<&'a Type>,
    returns: &'a Type,
    raises: &'a [Raise],
}

impl<'a> Signature<'a> {
    fn of_declaration(d: &'a Declaration) -> Self {
        Signature { params: d.params.iter().collect(), returns: &d.returns, raises: &d.raises }
    }

    fn of_program(p: &'a Program) -> Self {
        let params = p.params.iter().map(|v| &v.ty).collect();
        Signature { params, returns: &p.returns, raises: &p.raises }
    }

    fn payloads(&self) -> HashMap<&'a str, &'a Type> {
        self.raises.iter().map(|r| (r.kind.as_str(), &r.payload)).collect()
    }

    fn agrees(&self, other: &Signature) -> bool {
        self.params == other.params
            && self.returns == other.returns
            && self.payloads() == other.payloads()
    }
}

/// What the parts of a package can refer to.
struct Context<'a> {
    package: &'a Package,
    checks: HashSet<&'a str>,
    types: HashMap<&'a str, &'a TypeDef>,
    functions: HashSet<&'a str>,
    globals: HashSet<&'a str>,
    /// By instance ID. The views of one function have equal signatures.
    callees: HashMap<&'a str, (&'a str, Signature<'a>)>,
    /// The payload of each exception kind, the same in the whole package.
    payloads: HashMap<&'a str, &'a Type>,
    /// The records looked at so far, and whether `==` works on them.
    comparable: RefCell<HashMap<String, bool>>,
}

impl<'a> Context<'a> {
    fn new(package: &'a Package) -> Check<Self> {
        unique(package.checks.iter().map(|c| &c.id), "check")?;
        unique(package.types.iter().map(|t| &t.name), "type")?;
        unique(package.symbols.iter().map(|s| &s.id), "symbol")?;
        unique(package.globals.iter().map(|g| &g.name), "global")?;
        unique(package.declarations.iter().map(|d| &d.instance), "declaration")?;
        for c in &package.checks {
            name(&c.id).and(text(&c.description))?;
        }

        let functions = package.symbols.iter().filter(|s| s.kind == SymbolKind::Function);
        let mut context = Context {
            package,
            checks: package.checks.iter().map(|c| c.id.as_str()).collect(),
            types: package.types.iter().map(|t| (t.name.as_str(), t)).collect(),
            functions: functions.map(|s| s.id.as_str()).collect(),
            globals: package.globals.iter().map(|g| g.name.as_str()).collect(),
            callees: HashMap::new(),
            payloads: HashMap::new(),
            comparable: RefCell::default(),
        };

        let mut views: HashMap<&str, Vec<View>> = HashMap::new();
        for p in &package.programs {
            let seen = views.entry(&p.instance).or_default();
            // One program for both views, or at most one for each.
            let clash = |v: &View| *v == p.view || *v == View::Both || p.view == View::Both;
            ensure(!seen.iter().any(clash), || {
                format!("program {:?} appears twice for one view", p.instance)
            })?;
            seen.push(p.view);
            context.callee(&p.instance, &p.symbol, Signature::of_program(p))?;
        }
        for d in &package.declarations {
            ensure(!views.contains_key(d.instance.as_str()), || {
                format!("{:?} has both a program and a declaration", d.instance)
            })?;
            context.callee(&d.instance, &d.symbol, Signature::of_declaration(d))?;
        }
        Ok(context)
    }

    fn callee(&mut self, instance: &'a str, symbol: &'a str, signature: Signature<'a>) -> Check {
        for raise in signature.raises {
            let payload = *self.payloads.entry(&raise.kind).or_insert(&raise.payload);
            ensure(*payload == raise.payload, || {
                format!("exception {:?} has two different payload types", raise.kind)
            })?;
        }
        if let Some((other_symbol, other)) = self.callees.get(instance) {
            return ensure(*other_symbol == symbol && other.agrees(&signature), || {
                format!("the views of {instance:?} have different signatures")
            });
        }
        self.callees.insert(instance, (symbol, signature));
        Ok(())
    }

    fn signature(&self, instance: &str, symbol: &str, s: &Signature) -> Check {
        name(instance)?;
        ensure(self.functions.contains(symbol), || {
            format!("there is no function symbol {symbol:?}")
        })?;
        s.params.iter().try_for_each(|t| self.ty(t))?;
        self.ty(s.returns)?;
        unique(s.raises.iter().map(|r| &r.kind), "exception")?;
        s.raises.iter().try_for_each(|r| name(&r.kind).and(self.ty(&r.payload)))
    }

    fn ty(&self, t: &Type) -> Check {
        match t {
            Type::Unit | Type::Bool | Type::Int | Type::Ptr | Type::Ref => Ok(()),
            Type::Bv(width) => bv_width(*width),
            Type::Mem(bytes) => ensure((1..=limits::MEM_BYTES).contains(bytes), || {
                format!("mem{bytes} is not a valid size")
            }),
            Type::Seq(element) => self.ty(element),
            Type::Rec(name) => self.record(name).map(|_| ()),
        }
    }

    fn record(&self, name: &str) -> Check<&'a TypeDef> {
        match self.types.get(name) {
            Some(t) if !t.is_object => Ok(t),
            Some(_) => Err(format!("{name:?} is an object, not a record")),
            None => Err(format!("there is no record {name:?}")),
        }
    }

    fn object(&self, name: &str) -> Check<&'a TypeDef> {
        match self.types.get(name) {
            Some(t) if t.is_object => Ok(t),
            Some(_) => Err(format!("{name:?} is a record, not an object")),
            None => Err(format!("there is no object {name:?}")),
        }
    }

    /// Whether it is known how many bytes such a value takes.
    fn has_size(&self, ty: &Type) -> bool {
        match ty {
            Type::Bool | Type::Ptr | Type::Mem(_) => true,
            Type::Bv(width) => width % 8 == 0,
            Type::Rec(name) => self.types.get(name.as_str()).is_some_and(|t| t.layout.is_some()),
            _ => false,
        }
    }

    fn type_def(&self, t: &TypeDef) -> Check {
        name(&t.name).and(text(&t.source_name))?;
        unique(t.fields.iter().map(|f| &f.name), "field")?;
        if let Some(layout) = t.layout {
            ensure(!t.is_object, || "an object has no layout".into())?;
            alignment(layout.align)?;
        }
        for field in &t.fields {
            name(&field.name)?;
            self.ty(&field.ty)?;
            let fits = match (t.layout, field.offset) {
                (None, None) => true,
                (Some(layout), Some(offset)) => offset <= layout.size,
                _ => return Err("offsets are needed exactly when there is a layout".into()),
            };
            ensure(fits, || format!("field {:?} lies outside its record", field.name))?;
        }
        Ok(())
    }

    /// Rejects records that contain themselves or nest too deeply.
    fn record_nesting(&self) -> Check {
        // How deep each finished record nests.
        let mut heights: HashMap<&str, usize> = HashMap::new();
        fn visit<'a>(
            context: &Context<'a>,
            t: &'a TypeDef,
            above: usize,
            heights: &mut HashMap<&'a str, usize>,
        ) -> Check<usize> {
            if let Some(height) = heights.get(t.name.as_str()) {
                return Ok(*height);
            }
            // A record that contains itself runs into this limit too.
            ensure(above < limits::RECORD_DEPTH, || {
                format!("record {:?} contains itself or nests too deeply", t.name)
            })?;
            let mut height = 0;
            for field in &t.fields {
                let mut ty = &field.ty;
                while let Type::Seq(element) = ty {
                    ty = element;
                }
                if let Type::Rec(name) = ty {
                    height = height.max(visit(context, context.record(name)?, above + 1, heights)?);
                }
            }
            heights.insert(&t.name, height + 1);
            Ok(height + 1)
        }
        for t in &self.package.types {
            let height = visit(self, t, 0, &mut heights)?;
            ensure(height <= limits::RECORD_DEPTH, || {
                format!("record {:?} nests too deeply", t.name)
            })?;
        }
        Ok(())
    }

    fn gap(&self, g: &Gap) -> Check {
        name(&g.reason).and(text(&g.explanation)).and(location(&g.location))?;
        ensure(self.functions.contains(g.symbol.as_str()), || {
            format!("there is no function symbol {:?}", g.symbol)
        })?;
        let Some(instance) = &g.instance else { return Ok(()) };
        let known = self.package.programs.iter().any(|p| p.instance == *instance);
        ensure(known, || format!("there is no program {instance:?}"))?;
        ensure(self.callees[instance.as_str()].0 == g.symbol, || {
            "its program belongs to another symbol".into()
        })
    }

    /// Whether `==` is allowed. Memory bytes may be uninitialized, so whether
    /// two are equal has no single answer.
    fn comparable(&self, t: &Type) -> bool {
        match t {
            Type::Mem(_) => false,
            Type::Seq(element) => self.comparable(element),
            // Nesting is limited, and checked before any program.
            // Remembered, since records can share parts many times over.
            Type::Rec(name) => {
                if let Some(known) = self.comparable.borrow().get(name) {
                    return *known;
                }
                let fields = &self.types[name.as_str()].fields;
                let result = fields.iter().all(|f| self.comparable(&f.ty));
                self.comparable.borrow_mut().insert(name.clone(), result);
                result
            }
            _ => true,
        }
    }
}

fn bv_width(width: u32) -> Check {
    ensure((1..=limits::BV_WIDTH).contains(&width), || format!("bv{width} is not a valid width"))
}

/// What `load` and `store` can move.
fn storable(t: &Type) -> bool {
    match t {
        Type::Bv(width) => width % 8 == 0,
        Type::Ptr | Type::Mem(_) => true,
        _ => false,
    }
}

/// The blocks that control can continue at, including handlers.
fn successors(block: &Block) -> impl Iterator<Item = &str> {
    let handlers = block.statements.iter().filter_map(|s| match &s.kind {
        StatementKind::Call { raises_to, .. } => raises_to.as_deref(),
        _ => None,
    });
    handlers.chain(block.ending.kind.targets())
}

fn block_indexes(program: &Program) -> HashMap<&str, usize> {
    program.blocks.iter().enumerate().map(|(i, b)| (b.name.as_str(), i)).collect()
}

/// The blocks that can be reached, in reverse postorder. Every jump must
/// have an existing target.
pub fn reverse_postorder(program: &Program) -> Vec<usize> {
    let indexes = block_indexes(program);
    let next = |b: usize| -> Vec<usize> {
        successors(&program.blocks[b]).map(|name| indexes[name]).collect()
    };
    let mut seen = vec![false; program.blocks.len()];
    let mut order = Vec::new();
    seen[0] = true;
    let mut stack = vec![(0, next(0).into_iter())];
    while let Some((block, successors)) = stack.last_mut() {
        match successors.next() {
            Some(b) if !seen[b] => {
                seen[b] = true;
                stack.push((b, next(b).into_iter()));
            }
            Some(_) => {}
            None => {
                order.push(*block);
                stack.pop();
            }
        }
    }
    order.reverse();
    order
}

/// Checks one program.
struct Checker<'a> {
    context: &'a Context<'a>,
    program: &'a Program,
    params: HashMap<&'a str, &'a Type>,
    /// Position in `program.locals`, and type.
    locals: HashMap<&'a str, (usize, &'a Type)>,
    blocks: HashMap<&'a str, usize>,
}

/// The locals that are assigned at some point, one bit each. The last bit
/// says whether an exceptional exit is being handled.
#[derive(Clone, PartialEq)]
struct Assigned(Vec<u64>);

impl Assigned {
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    fn add(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    /// Keeps only what is assigned in both. Says whether that removed any.
    fn meet(&mut self, other: &Assigned) -> bool {
        let before = self.clone();
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a &= b);
        *self != before
    }
}

impl<'a> Checker<'a> {
    fn new(context: &'a Context<'a>, program: &'a Program) -> Check<Self> {
        unique(program.params.iter().chain(&program.locals).map(|v| &v.name), "variable")?;
        unique(program.blocks.iter().map(|b| &b.name), "block")?;
        let locals = program.locals.iter().enumerate();
        Ok(Checker {
            context,
            program,
            params: program.params.iter().map(|v| (v.name.as_str(), &v.ty)).collect(),
            locals: locals.map(|(i, v)| (v.name.as_str(), (i, &v.ty))).collect(),
            blocks: block_indexes(program),
        })
    }

    fn program(&self) -> Check {
        let p = self.program;
        self.context.signature(&p.instance, &p.symbol, &Signature::of_program(p))?;
        for v in p.params.iter().chain(&p.locals) {
            name(&v.name)?;
            self.context.ty(&v.ty)?;
            v.source_name.as_deref().map_or(Ok(()), name)?;
        }
        self.referred()?;
        ensure(!p.blocks.is_empty(), || "it has no blocks".into())?;
        ensure(
            p.blocks.len().saturating_mul(p.locals.len()) <= limits::BLOCKS_TIMES_LOCALS,
            || "it has too many blocks and locals".into(),
        )?;
        for block in &p.blocks {
            self.block(block).map_err(|message| format!("block {:?}: {message}", block.name))?;
        }
        self.control_flow()?;
        self.assignments()
    }

    fn referred(&self) -> Check {
        let p = self.program;
        ensure(p.locals.iter().all(|v| v.refers.is_none()), || {
            "only parameters say what they refer to".into()
        })?;
        for v in &p.params {
            let Some(refers) = &v.refers else { continue };
            ensure(v.ty == Type::Ptr, || {
                format!("{:?} refers to something, but is no pointer", v.name)
            })?;
            self.context.ty(&refers.ty)?;
            ensure(self.context.has_size(&refers.ty), || {
                format!("{:?} refers to something without a size in memory", v.name)
            })?;
        }
        let result =
            |v: &&Variable| matches!(v.refers, Some(Refers { what: Referred::Result, .. }));
        match p.params.iter().filter(result).count() {
            0 => Ok(()),
            1 => ensure(p.returns == Type::Unit, || "it has two results".into()),
            _ => Err("it has two places for its result".into()),
        }
    }

    fn block(&self, block: &Block) -> Check {
        name(&block.name)?;
        block.loop_id.as_deref().map_or(Ok(()), name)?;
        for (i, s) in block.statements.iter().enumerate() {
            self.source(s.source)
                .and_then(|()| self.statement(&s.kind))
                .map_err(|message| format!("statement {}: {message}", i + 1))?;
        }
        self.source(block.ending.source)
            .and_then(|()| self.ending(&block.ending.kind))
            .map_err(|message| format!("ending: {message}"))
    }

    fn source(&self, source: u32) -> Check {
        let known = (1..=self.context.package.source_map.len()).contains(&(source as usize));
        ensure(known, || format!("there is no source location @{source}"))
    }

    fn check_id(&self, check: &str) -> Check {
        ensure(self.context.checks.contains(check), || format!("check {check:?} is not declared"))
    }

    fn jump(&self, target: &str) -> Check {
        match self.blocks.get(target) {
            Some(0) => Err("the entry block cannot be jumped to".into()),
            Some(_) => Ok(()),
            None => Err(format!("there is no block {target:?}")),
        }
    }

    fn expect(&self, e: &Expr, wanted: &Type) -> Check {
        let found = self.expr(e)?;
        ensure(found == *wanted, || format!("`{e}` has type {found}, not {wanted}"))
    }

    fn assign(&self, target: &str, ty: &Type) -> Check {
        ensure(!self.params.contains_key(target), || {
            format!("parameter {target:?} cannot be assigned")
        })?;
        match self.locals.get(target) {
            Some((_, wanted)) => ensure(*wanted == ty, || {
                format!("{target:?} has type {wanted}, but the value has type {ty}")
            }),
            None => Err(format!("there is no local {target:?}")),
        }
    }

    fn statement(&self, s: &StatementKind) -> Check {
        const SIZE: Type = Type::Bv(64);
        match s {
            StatementKind::Assign { target, value } => self.assign(target, &self.expr(value)?),
            StatementKind::Havoc { target } => match self.locals.get(target.as_str()) {
                Some((_, ty)) => self.assign(target, ty),
                None => self.assign(target, &Type::Unit),
            },
            StatementKind::Assert { condition, check } => {
                self.check_id(check)?;
                self.expect(condition, &Type::Bool)
            }
            StatementKind::Assume { condition, .. } => self.expect(condition, &Type::Bool),
            StatementKind::Call { target, callee, args, raises_to } => {
                if let Some(block) = raises_to {
                    self.jump(block)?;
                }
                match callee {
                    Callee::Direct(callee) => {
                        self.direct_call(target.as_deref(), callee, args, raises_to.is_some())
                    }
                    // Only its arguments can be checked. The engine reports
                    // the caller as unsupported.
                    Callee::Indirect(pointer) => {
                        self.expect(pointer, &Type::Ptr)?;
                        args.iter().try_for_each(|e| self.expr(e).map(|_| ()))?;
                        target.as_ref().map_or(Ok(()), |target| {
                            self.statement(&StatementKind::Havoc { target: target.clone() })
                        })
                    }
                }
            }
            StatementKind::Load { target, ty, pointer } => {
                self.context.ty(ty)?;
                ensure(storable(ty), || format!("{ty} cannot be loaded from byte memory"))?;
                self.expect(pointer, &Type::Ptr)?;
                self.assign(target, ty)
            }
            StatementKind::Store { ty, pointer, value } => {
                self.context.ty(ty)?;
                ensure(storable(ty), || format!("{ty} cannot be stored in byte memory"))?;
                self.expect(pointer, &Type::Ptr)?;
                self.expect(value, ty)
            }
            StatementKind::Atomic(a) => self.atomic(a),
            StatementKind::Alloc { target, size, align, .. } => {
                alignment(*align)?;
                self.expect(size, &SIZE)?;
                self.assign(target, &Type::Ptr)
            }
            StatementKind::Copy { destination, source, count } => {
                self.expect(destination, &Type::Ptr)?;
                self.expect(source, &Type::Ptr)?;
                self.expect(count, &SIZE)
            }
            StatementKind::Fill { destination, byte, count } => {
                self.expect(destination, &Type::Ptr)?;
                self.expect(byte, &Type::Bv(8))?;
                self.expect(count, &SIZE)
            }
            StatementKind::Free { pointer } => self.expect(pointer, &Type::Ptr),
            StatementKind::Get { target, reference, object, field } => {
                self.expect(reference, &Type::Ref)?;
                self.assign(target, field_type(self.context.object(object)?, field)?)
            }
            StatementKind::Set { reference, object, field, value } => {
                self.expect(reference, &Type::Ref)?;
                self.expect(value, field_type(self.context.object(object)?, field)?)
            }
            StatementKind::New { target, object } => {
                self.context.object(object)?;
                self.assign(target, &Type::Ref)
            }
            StatementKind::Gap { gap } => {
                let index = (*gap as usize).wrapping_sub(1);
                match self.context.package.gaps.get(index) {
                    Some(g) if g.instance.as_ref() == Some(&self.program.instance) => Ok(()),
                    Some(_) => Err(format!("gap {gap} belongs to another program")),
                    None => Err(format!("there is no gap {gap}")),
                }
            }
        }
    }

    fn atomic(&self, a: &Atomic) -> Check {
        let Atomic { target, action, order, failure, ty, pointer, args } = a;
        self.context.ty(ty)?;
        let calculates = matches!(action, Action::Add | Action::Or | Action::CompareExchange);
        let fits = match ty {
            Type::Bv(width) => width % 8 == 0,
            Type::Ptr => !calculates,
            _ => false,
        };
        ensure(fits, || format!("{ty} cannot be used by an atomic {}", action.text()))?;
        let reads = matches!(order, Order::Acquire | Order::AcquireRelease);
        let writes = matches!(order, Order::Release | Order::AcquireRelease);
        let makes_sense = match action {
            Action::Load => !writes,
            Action::Store => !reads,
            _ => true,
        };
        let after_failure = match (action, failure) {
            (Action::CompareExchange, Some(failure)) => {
                !matches!(failure, Order::Release | Order::AcquireRelease)
            }
            (_, failure) => *action != Action::CompareExchange && failure.is_none(),
        };
        ensure(makes_sense && after_failure, || {
            format!("an atomic {} cannot have this order", action.text())
        })?;
        ensure(args.len() == action.args(), || {
            format!("an atomic {} takes {} values", action.text(), action.args())
        })?;
        self.expect(pointer, &Type::Ptr)?;
        args.iter().try_for_each(|e| self.expect(e, ty))?;
        match (action, target) {
            (Action::Store, None) => Ok(()),
            (Action::Store, Some(_)) => Err("an atomic store gives no value".into()),
            (_, Some(target)) => self.assign(target, ty),
            (_, None) => Err(format!("the value of an atomic {} is not assigned", action.text())),
        }
    }

    fn direct_call(
        &self,
        target: Option<&str>,
        callee: &str,
        args: &[Expr],
        handled: bool,
    ) -> Check {
        let Some((_, signature)) = self.context.callees.get(callee) else {
            return Err(format!("{callee:?} has neither a program nor a declaration"));
        };
        ensure(args.len() == signature.params.len(), || {
            format!("{callee:?} takes {} arguments, not {}", signature.params.len(), args.len())
        })?;
        args.iter().zip(&signature.params).try_for_each(|(arg, ty)| self.expect(arg, ty))?;
        if !handled {
            // What the callee raises leaves this program too.
            signature.raises.iter().try_for_each(|r| self.raises(&r.kind))?;
        }
        target.map_or(Ok(()), |target| self.assign(target, signature.returns))
    }

    /// Checks that this program declares an exception.
    fn raises(&self, kind: &str) -> Check {
        ensure(self.program.raises.iter().any(|r| r.kind == kind), || {
            format!("the program does not declare that it raises {kind:?}")
        })
    }

    fn ending(&self, e: &EndingKind) -> Check {
        e.targets().into_iter().try_for_each(|target| self.jump(target))?;
        match e {
            EndingKind::Goto(_) => Ok(()),
            EndingKind::If { condition, .. } => self.expect(condition, &Type::Bool),
            EndingKind::Switch { value, cases, .. } => {
                let width = self.bv(value)?;
                let mut seen = HashSet::new();
                cases.iter().try_for_each(|(case, _)| {
                    ensure(case.bits() <= u64::from(width), || {
                        format!("case {case} does not fit in bv{width}")
                    })?;
                    ensure(seen.insert(case), || format!("case {case} appears twice"))
                })
            }
            EndingKind::Return(value) => self.expect(value, &self.program.returns),
            EndingKind::Raise { kind, payload } => {
                self.raises(kind)?;
                self.expect(payload, self.context.payloads[kind.as_str()])
            }
            EndingKind::Unreachable { check } => self.check_id(check),
        }
    }

    fn bv(&self, e: &Expr) -> Check<u32> {
        match self.expr(e)? {
            Type::Bv(width) => Ok(width),
            other => Err(format!("`{e}` has type {other}, not a fixed width")),
        }
    }

    fn mem(&self, e: &Expr) -> Check<u32> {
        match self.expr(e)? {
            Type::Mem(bytes) => Ok(bytes),
            other => Err(format!("`{e}` has type {other}, not memory bytes")),
        }
    }

    fn seq(&self, e: &Expr) -> Check<Type> {
        match self.expr(e)? {
            Type::Seq(element) => Ok(*element),
            other => Err(format!("`{e}` has type {other}, not a sequence")),
        }
    }

    fn record(&self, e: &Expr) -> Check<&'a TypeDef> {
        match self.expr(e)? {
            Type::Rec(name) => self.context.record(&name),
            other => Err(format!("`{e}` has type {other}, not a record")),
        }
    }

    /// The type of an expression. Decoding and parsing limited its depth.
    fn expr(&self, e: &Expr) -> Check<Type> {
        match e {
            Expr::Var(name) => {
                let local = self.locals.get(name.as_str()).map(|(_, ty)| *ty);
                match local.or_else(|| self.params.get(name.as_str()).copied()) {
                    Some(ty) => Ok(ty.clone()),
                    None => Err(format!("there is no variable {name:?}")),
                }
            }
            Expr::Bool(_) => Ok(Type::Bool),
            Expr::Bv { width, value } => {
                bv_width(*width)?;
                ensure(value.bits() <= u64::from(*width), || {
                    format!("{value} does not fit in bv{width}")
                })?;
                Ok(Type::Bv(*width))
            }
            Expr::Int(_) => Ok(Type::Int),
            Expr::Unit => Ok(Type::Unit),
            Expr::NullPtr => Ok(Type::Ptr),
            Expr::NullRef => Ok(Type::Ref),
            Expr::Global(name) => {
                ensure(self.context.globals.contains(name.as_str()), || {
                    format!("there is no global {name:?}")
                })?;
                Ok(Type::Ptr)
            }
            Expr::Seq { element, items } => {
                self.context.ty(element)?;
                items.iter().try_for_each(|item| self.expect(item, element))?;
                Ok(Type::Seq(Box::new(element.clone())))
            }
            Expr::Record { name, fields } => {
                let wanted = &self.context.record(name)?.fields;
                let names = |(field, (given, _)): (&Field, &(String, Expr))| field.name == *given;
                ensure(
                    wanted.len() == fields.len() && wanted.iter().zip(fields).all(names),
                    || format!("record {name:?} needs each of its fields once, in order"),
                )?;
                wanted
                    .iter()
                    .zip(fields)
                    .try_for_each(|(f, (_, value))| self.expect(value, &f.ty))?;
                Ok(Type::Rec(name.clone()))
            }
            Expr::Field { record, field } => Ok(field_type(self.record(record)?, field)?.clone()),
            Expr::With { record, field, value } => {
                let def = self.record(record)?;
                self.expect(value, field_type(def, field)?)?;
                Ok(Type::Rec(def.name.clone()))
            }
            Expr::RaisedIs(kind) => self.payload(kind).map(|_| Type::Bool),
            Expr::RaisedValue(kind) => self.payload(kind).cloned(),
            Expr::Op { op, index, args } => self.op(*op, index, args).map_err(|message| {
                // Long expressions make messages unreadable, so name only the operation.
                match message.contains("in `") {
                    true => message,
                    false => format!("{message} (in `{}`)", op.text()),
                }
            }),
        }
    }

    fn payload(&self, kind: &str) -> Check<&'a Type> {
        let payload = self.context.payloads.get(kind).copied();
        payload.ok_or_else(|| format!("nothing in the package raises {kind:?}"))
    }

    fn op(&self, op: Op, index: &[u32], args: &[Expr]) -> Check<Type> {
        ensure(index.len() == op.indexes() && args.len() == op.args(), || {
            "wrong number of arguments".into()
        })?;
        /// Checks that all arguments have the same type as the first.
        fn same(checker: &Checker, args: &[Expr]) -> Check<Type> {
            let ty = checker.expr(&args[0])?;
            args[1..].iter().try_for_each(|e| checker.expect(e, &ty))?;
            Ok(ty)
        }
        let all = |ty: &Type| args.iter().try_for_each(|e| self.expect(e, ty));
        let total = |a: u32, b: u32| a.saturating_add(b);
        match op {
            Op::Bvadd
            | Op::Bvsub
            | Op::Bvmul
            | Op::Bvneg
            | Op::Udiv
            | Op::Urem
            | Op::Sdiv
            | Op::Srem
            | Op::Bvand
            | Op::Bvor
            | Op::Bvxor
            | Op::Bvnot
            | Op::Shl
            | Op::Lshr
            | Op::Ashr => {
                let width = self.bv(&args[0])?;
                all(&Type::Bv(width))?;
                Ok(Type::Bv(width))
            }
            Op::Ult
            | Op::Ule
            | Op::Slt
            | Op::Sle
            | Op::UaddOverflows
            | Op::SaddOverflows
            | Op::UsubOverflows
            | Op::SsubOverflows
            | Op::UmulOverflows
            | Op::SmulOverflows
            | Op::SdivOverflows => {
                let width = self.bv(&args[0])?;
                all(&Type::Bv(width))?;
                Ok(Type::Bool)
            }
            Op::Zext | Op::Sext | Op::Trunc => {
                let (from, to) = (self.bv(&args[0])?, index[0]);
                bv_width(to)?;
                let right_way = if op == Op::Trunc { to < from } else { to > from };
                ensure(right_way, || format!("cannot go from bv{from} to bv{to}"))?;
                Ok(Type::Bv(to))
            }
            Op::Concat => {
                let width = total(self.bv(&args[0])?, self.bv(&args[1])?);
                bv_width(width)?;
                Ok(Type::Bv(width))
            }
            Op::Extract => {
                let (width, high, low) = (self.bv(&args[0])?, index[0], index[1]);
                ensure(low <= high && high < width, || {
                    format!("bits {high} to {low} are not in bv{width}")
                })?;
                Ok(Type::Bv(high - low + 1))
            }
            Op::Uint | Op::Sint => self.bv(&args[0]).map(|_| Type::Int),
            Op::IntToBv => {
                bv_width(index[0])?;
                all(&Type::Int)?;
                Ok(Type::Bv(index[0]))
            }
            Op::Eq | Op::Ne => {
                let ty = same(self, args)?;
                ensure(self.context.comparable(&ty), || {
                    format!("values of type {ty} cannot be compared")
                })?;
                Ok(Type::Bool)
            }
            Op::Not | Op::And | Op::Or | Op::Implies => all(&Type::Bool).map(|()| Type::Bool),
            Op::Ite => {
                self.expect(&args[0], &Type::Bool)?;
                same(self, &args[1..])
            }
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod => all(&Type::Int).map(|()| Type::Int),
            Op::Lt | Op::Le | Op::Gt | Op::Ge => all(&Type::Int).map(|()| Type::Bool),
            Op::Len => self.seq(&args[0]).map(|_| Type::Int),
            Op::At => {
                let element = self.seq(&args[0])?;
                self.expect(&args[1], &Type::Int)?;
                Ok(element)
            }
            Op::Slice => {
                let element = self.seq(&args[0])?;
                self.expect(&args[1], &Type::Int)?;
                self.expect(&args[2], &Type::Int)?;
                Ok(Type::Seq(Box::new(element)))
            }
            Op::Append => {
                self.seq(&args[0])?;
                same(self, args)
            }
            Op::Update => {
                let element = self.seq(&args[0])?;
                self.expect(&args[1], &Type::Int)?;
                self.expect(&args[2], &element)?;
                Ok(Type::Seq(Box::new(element)))
            }
            Op::MemSlice => {
                let (bytes, first, count) = (self.mem(&args[0])?, index[0], index[1]);
                ensure(count >= 1 && total(first, count) <= bytes, || {
                    format!("{count} bytes from {first} are not in mem{bytes}")
                })?;
                Ok(Type::Mem(count))
            }
            Op::MemConcat => {
                let bytes = Type::Mem(total(self.mem(&args[0])?, self.mem(&args[1])?));
                self.context.ty(&bytes)?;
                Ok(bytes)
            }
            Op::MemInitialized => self.mem(&args[0]).map(|_| Type::Bool),
            Op::MemToBv => {
                let width = self.mem(&args[0])?.saturating_mul(8);
                bv_width(width)?;
                Ok(Type::Bv(width))
            }
            Op::BvToMem => {
                let width = self.bv(&args[0])?;
                ensure(width % 8 == 0, || format!("bv{width} is not a whole number of bytes"))?;
                Ok(Type::Mem(width / 8))
            }
            Op::MemToPtr => all(&self.pointer_bytes()).map(|()| Type::Ptr),
            Op::PtrToMem => all(&Type::Ptr).map(|()| self.pointer_bytes()),
            Op::PtrAdd => {
                self.expect(&args[0], &Type::Ptr)?;
                self.expect(&args[1], &Type::Bv(64))?;
                Ok(Type::Ptr)
            }
            Op::Region => all(&Type::Ptr).map(|()| Type::Int),
            Op::Offset | Op::Addr => all(&Type::Ptr).map(|()| Type::Bv(64)),
            Op::Live => all(&Type::Ptr).map(|()| Type::Bool),
            Op::InBounds | Op::Aligned | Op::Initialized => {
                self.expect(&args[0], &Type::Ptr)?;
                self.expect(&args[1], &Type::Bv(64))?;
                Ok(Type::Bool)
            }
        }
    }

    fn pointer_bytes(&self) -> Type {
        Type::Mem(self.context.package.header.pointer_width / 8)
    }

    /// Every block can be reached, and every loop has one entry and a mark.
    fn control_flow(&self) -> Check {
        let blocks = &self.program.blocks;
        let order = reverse_postorder(self.program);
        let mut position = vec![usize::MAX; blocks.len()];
        order.iter().enumerate().for_each(|(i, &b)| position[b] = i);
        if let Some(lost) = position.iter().position(|&p| p == usize::MAX) {
            return Err(format!("block {:?} can never be reached", blocks[lost].name));
        }
        // From here on, blocks go by their position in the order.
        let next = |b: usize| successors(&blocks[order[b]]).map(|name| position[self.blocks[name]]);
        let mut previous = vec![Vec::new(); order.len()];
        for b in 0..order.len() {
            next(b).for_each(|to| previous[to].push(b));
        }

        // Immediate dominators, after Cooper, Harvey and Kennedy.
        let mut above = vec![usize::MAX; order.len()];
        above[0] = 0;
        let mut changed = true;
        while changed {
            changed = false;
            for b in 1..order.len() {
                let known = previous[b].iter().copied().filter(|&p| above[p] != usize::MAX);
                let shared = known.reduce(|mut a, mut b| {
                    while a != b {
                        if a > b { a = above[a] } else { b = above[b] }
                    }
                    a
                });
                let shared = shared.expect("an earlier block in the order leads here");
                changed |= above[b] != shared;
                above[b] = shared;
            }
        }

        let mut heads = HashSet::new();
        for b in 0..order.len() {
            for to in next(b).filter(|&to| to <= b) {
                let mut walk = b;
                while walk > to {
                    walk = above[walk];
                }
                let name = &blocks[order[to]].name;
                ensure(walk == to, || format!("the loop through {name:?} has a second entry"))?;
                heads.insert(order[to]);
            }
        }
        for (b, block) in blocks.iter().enumerate() {
            match (heads.contains(&b), &block.loop_id) {
                (true, None) => {
                    return Err(format!("block {:?} starts a loop but is not marked", block.name));
                }
                (false, Some(_)) => {
                    return Err(format!("block {:?} is marked but starts no loop", block.name));
                }
                _ => {}
            }
        }
        unique(blocks.iter().filter_map(|b| b.loop_id.as_ref()), "loop")
    }

    /// Every local is assigned before it is read, on every path.
    fn assignments(&self) -> Check {
        let blocks = &self.program.blocks;
        let words = self.program.locals.len() / 64 + 1;
        // What is assigned at the start of each block; `None` until reached.
        let mut starts: Vec<Option<Assigned>> = vec![None; blocks.len()];
        starts[0] = Some(Assigned(vec![0; words]));
        let mut work = vec![0];
        while let Some(b) = work.pop() {
            let start = starts[b].clone().expect("only blocks that were reached are queued");
            self.flow(&blocks[b], start, false, &mut |to, state| {
                let changed = match &mut starts[to] {
                    Some(known) => known.meet(state),
                    unknown => {
                        *unknown = Some(state.clone());
                        true
                    }
                };
                if changed {
                    work.push(to);
                }
            })?;
        }
        for (block, start) in blocks.iter().zip(starts) {
            let start = start.expect("every block can be reached");
            self.flow(block, start, true, &mut |_, _| {})
                .map_err(|message| format!("block {:?}: {message}", block.name))?;
        }
        Ok(())
    }

    /// Follows one block, telling `leave` what is assigned at each way out.
    /// Reads are only checked at the end, once the starts are final.
    fn flow(
        &self,
        block: &Block,
        mut state: Assigned,
        check: bool,
        leave: &mut dyn FnMut(usize, &Assigned),
    ) -> Check {
        let handling = self.program.locals.len();
        for s in &block.statements {
            if check {
                s.kind.exprs().into_iter().try_for_each(|e| self.reads(e, &state))?;
            }
            if let StatementKind::Call { raises_to: Some(handler), .. } = &s.kind {
                // The call's target is not assigned if the call raises.
                let mut raised = state.clone();
                raised.add(handling);
                leave(self.blocks[handler.as_str()], &raised);
            }
            if let Some(target) = s.kind.target() {
                state.add(self.locals[target].0);
            }
        }
        if check && let Some(e) = block.ending.kind.expr() {
            self.reads(e, &state)?;
        }
        for target in block.ending.kind.targets() {
            leave(self.blocks[target], &state);
        }
        Ok(())
    }

    fn reads(&self, e: &Expr, state: &Assigned) -> Check {
        match e {
            Expr::Var(name) => {
                if let Some((i, _)) = self.locals.get(name.as_str()) {
                    ensure(state.has(*i), || {
                        format!("{name:?} may be read before it is assigned")
                    })?;
                }
            }
            Expr::RaisedIs(_) | Expr::RaisedValue(_) => {
                ensure(state.has(self.program.locals.len()), || {
                    format!("`{e}` is used where no exceptional exit is being handled")
                })?;
            }
            _ => {}
        }
        e.children().into_iter().try_for_each(|child| self.reads(child, state))
    }
}

fn field_type<'a>(t: &'a TypeDef, field: &str) -> Check<&'a Type> {
    match t.fields.iter().find(|f| f.name == field) {
        Some(f) => Ok(&f.ty),
        None => Err(format!("{:?} has no field {field:?}", t.name)),
    }
}
