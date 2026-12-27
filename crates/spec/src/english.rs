//! Says in plain English what a contract means. The text is made from the
//! formal block alone, so that a reader can compare it with the author's prose.

use num_bigint::BigInt;

use crate::parse::fixed_width;
use crate::resolve::{Definitions, range};
use crate::syntax::*;

/// Sentences in Markdown.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Restatement {
    /// What `let` names, what the caller must guarantee, and each case.
    pub contract: Vec<String>,
    /// The definitions it uses, directly or not.
    pub definitions: Vec<String>,
}

/// Says what a contract means. `used` are the definitions it reaches.
pub fn contract(c: &Contract, used: &[&Define], definitions: &Definitions) -> Restatement {
    let mut lines = vec![];
    if let Some(reason) = &c.assumed {
        lines.push(format!("Nothing proves this contract. It is assumed because: {reason}"));
    }
    match &c.by[..] {
        [] => {}
        [by] => lines.push(format!("Only the task `{}` calls it.", by.name)),
        [first @ .., last] => {
            let first: Vec<_> = first.iter().map(|by| by.name.as_str()).collect();
            lines.push(format!(
                "The tasks `{}` and `{}` may call it, also at the same time.",
                first.join("`, `"),
                last.name
            ));
        }
    }
    for l in &c.lets {
        lines.push(format!("Here `{}` stands for {}.", l.name, value(&l.value)));
    }
    for e in &c.requires {
        lines.push(format!("Whoever calls it must make sure that {}.", truth(e)));
    }
    if !c.changes.is_empty() {
        let these: Vec<_> = c.changes.iter().map(value).collect();
        lines.push(format!("It may change {}, and nothing else.", these.join(" and ")));
    }
    for case in &c.cases {
        let outcome = match &case.outcome {
            Outcome::Unspecified => "it returns, but the contract does not say what".to_string(),
            Outcome::Raises(kind) => format!("it does not return, but raises `{kind}`"),
            Outcome::Such(name, e) => {
                format!("it returns some `{name}`, and the contract only says that {}", truth(e))
            }
            Outcome::Leaves(e) => format!("once it is done, {}", truth(e)),
            Outcome::Returns(e) => match &e.kind {
                ExprKind::Bool(b) => format!("it returns {b}"),
                _ if is_truth(e, definitions) => {
                    format!("it returns whether {}", truth(e))
                }
                _ => format!("it returns {}", value(e)),
            },
        };
        lines.push(match &case.when {
            When::Always => format!("Always, {outcome}."),
            When::If(e) => format!("If {}, {outcome}.", truth(e)),
            When::Otherwise => format!("In all other cases, {outcome}."),
        });
    }
    Restatement {
        contract: lines,
        definitions: used.iter().map(|d| definition(d, definitions)).collect(),
    }
}

/// Says what a loop keeps.
pub fn a_loop(l: &Loop, used: &[&Define], definitions: &Definitions) -> Restatement {
    let mut lines = vec![];
    for one in &l.lets {
        lines.push(format!("Here `{}` stands for {}.", one.name, value(&one.value)));
    }
    for e in &l.keeps {
        lines.push(format!("Each time the loop begins or starts over, {}.", truth(e)));
    }
    Restatement {
        contract: lines,
        definitions: used.iter().map(|d| definition(d, definitions)).collect(),
    }
}

/// Says what always holds for the objects of a type.
pub fn a_type(t: &Type, used: &[&Define], definitions: &Definitions) -> Restatement {
    let line =
        |e| format!("For every `{}` that a function is given or returns, {}.", t.name, truth(e));
    let mut lines = vec![];
    let each = |all: &[crate::syntax::Name]| {
        let all: Vec<_> = all.iter().map(|one| format!("`{}`", one.name)).collect();
        all.join(" and ")
    };
    if !t.tasks.is_empty() {
        lines.push(format!(
            "Several tasks may use a `{}` at the same time, but only one as each of these: {}.",
            t.name,
            each(&t.tasks)
        ));
    }
    if let Some(s) = &t.stream {
        lines.push(format!(
            "`{}` stands for all bytes that will ever pass through it. Only proofs know them.",
            s.name
        ));
    }
    for p in &t.positions {
        lines.push(format!(
            "`{}` is a count that never wraps around and only moves forward. The code keeps {}, \
             the rest after dividing it by {}.",
            p.name,
            value(&p.rest),
            value(&p.every)
        ));
    }
    lines.extend(t.always.iter().map(line));
    if let Some(r) = &t.ring {
        let size = match &r.memory.kind {
            ExprKind::Call(name, args) if name == "memory" && args.len() == 2 => value(&args[1]),
            _ => "their number".into(),
        };
        lines.push(format!(
            "While it is in use, {} exist and hold {}: byte `i` of the stream is at `i` modulo \
             {size}.",
            value(&r.memory),
            value(&r.holds)
        ));
    }
    for s in &t.changes {
        let fields: Vec<_> = s.fields.iter().map(value).collect();
        let only = match &s.only {
            Some(e) => format!(", and only so that {}", truth(e)),
            None => String::new(),
        };
        lines.push(format!("The task `{}` may change {}{only}.", s.task, fields.join(" and ")));
    }
    for o in &t.owns {
        let fields: Vec<_> = o.fields.iter().map(value).collect();
        let fields = fields.join(" and ");
        lines.push(format!("Only the task `{}` reads or changes {fields}.", o.task));
    }
    for p in &t.plays {
        lines.push(format!("The task `{}` is the `{}` of {}.", p.task, p.role, value(&p.of)));
    }
    if !t.tasks.is_empty() {
        lines.push("While it is in use, nobody changes anything else in it.".into());
    }
    Restatement {
        contract: lines,
        definitions: used.iter().map(|d| definition(d, definitions)).collect(),
    }
}

/// Says what a requirement asks for, and what is claimed about it.
pub fn requirement(r: &Requirement) -> Restatement {
    let ending = if r.says.ends_with(['.', '!', '?']) { "" } else { "." };
    let met = match &r.met {
        Met::By(functions) => {
            let all: Vec<_> = functions.iter().map(|f| format!("`{f}`")).collect();
            let what = if all.len() == 1 { "The contract" } else { "The contracts" };
            let verb = if all.len() == 1 { "says" } else { "together say" };
            format!("{what} of {} {verb} this.", all.join(" and "))
        }
        Met::Not(reason) => format!("The code does not do this. The reason given: {reason}"),
    };
    Restatement {
        contract: vec![format!("{} asks for this: {}{ending}", r.name, r.says), met],
        definitions: vec![],
    }
}

pub fn definition(d: &Define, definitions: &Definitions) -> String {
    let params: Vec<_> = d.params.iter().map(|p| p.name.as_str()).collect();
    let head = match params.is_empty() {
        true => d.name.clone(),
        false => format!("{}({})", d.name, params.join(", ")),
    };
    let mut text = match is_truth(&d.value, definitions) {
        true => format!("`{head}` means that {}.", truth(&d.value)),
        false => format!("`{head}` is {}.", value(&d.value)),
    };
    if let Some(e) = &d.decreases {
        text += &format!(
            " It uses itself, and each time {} is smaller, but was not below 0.",
            value(e)
        );
    }
    text
}

/// `4,294,967,296`.
pub fn grouped(n: &BigInt) -> String {
    let digits = n.magnitude().to_string();
    let mut text = String::from(if n.sign() == num_bigint::Sign::Minus { "−" } else { "" });
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            text.push(',');
        }
        text.push(digit);
    }
    text
}

/// Whether it is true or false, as far as its form shows. Names of parameters
/// are not looked up, so a lone name counts as a value.
fn is_truth(e: &Expr, definitions: &Definitions) -> bool {
    // Definitions can form a circle here, since this runs without checking.
    fn look(e: &Expr, definitions: &Definitions, left: u32) -> bool {
        match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Not(_)
            | ExprKind::And(..)
            | ExprKind::Or(..)
            | ExprKind::Compare(..) => true,
            ExprKind::Call(name, _) | ExprKind::Name(name) => {
                left > 0
                    && definitions.get(name).is_some_and(|d| look(&d.value, definitions, left - 1))
            }
            // One of them may be the definition itself, which says nothing.
            ExprKind::If(_, then, otherwise) => {
                left > 0
                    && (look(then, definitions, left / 2) || look(otherwise, definitions, left / 2))
            }
            _ => false,
        }
    }
    look(e, definitions, 100)
}

/// A clause that can follow “if” or “that”.
fn truth(e: &Expr) -> String {
    let part = |inner: &Expr| {
        let text = truth(inner);
        // “a or b and c” would leave open what belongs together.
        match (&e.kind, &inner.kind) {
            (ExprKind::And(..), ExprKind::Or(..)) | (ExprKind::Or(..), ExprKind::And(..)) => {
                format!("({text})")
            }
            _ => text,
        }
    };
    match &e.kind {
        ExprKind::Bool(true) => "true is true, which it always is".into(),
        ExprKind::Bool(false) => "false is true, which it never is".into(),
        ExprKind::And(a, b) => format!("{} and {}", part(a), part(b)),
        ExprKind::Or(a, b) => format!("{} or {}", part(a), part(b)),
        ExprKind::Not(a) => format!("it is not so that ({})", truth(a)),
        ExprKind::Compare(first, rest) => comparison(first, rest),
        ExprKind::Call(name, args) if name == "readable" && args.len() == 2 => {
            let (exist, have) =
                if is_one(&args[1]) { ("exists", "has") } else { ("exist", "have") };
            format!("{} {exist} and {have} been written", bytes(&args[0], &args[1]))
        }
        ExprKind::Call(name, args) if name == "writable" && args.len() == 2 => {
            let exist = if is_one(&args[1]) { "exists" } else { "exist" };
            format!("{} {exist} but may never have been written", bytes(&args[0], &args[1]))
        }
        ExprKind::Call(name, args) if name == "holds" && args.len() == 1 => {
            format!("{} are at their places in its ring", value(&args[0]))
        }
        ExprKind::Call(name, args) if name == "waits" && args.len() == 2 => format!(
            "it set {} and, at some moment after that, it was not so that ({})",
            value(&args[0]),
            truth(&args[1])
        ),
        ExprKind::Call(name, args) if name == "nobody_waits" && args.len() == 2 => format!(
            "at some moment, {} was not set or it was not so that ({}), and since then the \
             function has done nothing that makes that true",
            value(&args[0]),
            truth(&args[1])
        ),
        ExprKind::Call(name, args) if name == "apart" && args.len() == 4 => format!(
            "{} and {} have none in common",
            bytes(&args[0], &args[1]),
            bytes(&args[2], &args[3])
        ),
        ExprKind::Call(name, args) if name == "apart" && args.len() == 3 => format!(
            "{} {} no part of {}",
            bytes(&args[1], &args[2]),
            if is_one(&args[2]) { "is" } else { "are" },
            value(&args[0])
        ),
        ExprKind::Call(name, args) if name == "apart" && args.len() == 2 => {
            format!("{} and {} have no bytes in common", value(&args[0]), value(&args[1]))
        }
        ExprKind::Call(..) => format!("`{}` holds", written(e)),
        _ => format!("`{}` is true", written(e)),
    }
}

fn is_one(e: &Expr) -> bool {
    constant(e).is_some_and(|n| n == BigInt::from(1))
}

/// The bytes at `at`, `count` of them.
fn bytes(at: &Expr, count: &Expr) -> String {
    match is_one(count) {
        true => format!("the byte at {}", value(at)),
        false => format!("the {} bytes at {}", value(count), value(at)),
    }
}

/// That memory holds a part of a stream.
fn holding(first: &Expr, rest: &[(Comparison, Expr)]) -> Option<String> {
    let [(Comparison::Equal, last)] = rest else { return None };
    let (memory, part) =
        if matches!(first.kind, ExprKind::Slice(..)) { (last, first) } else { (first, last) };
    let ExprKind::Slice(data, from, _) = &part.kind else { return None };
    Some(match &memory.kind {
        ExprKind::Call(name, args) if name == "memory" && args.len() == 2 && is_one(&args[1]) => {
            format!("{} is byte {} of {}", value(memory), value(from), value(data))
        }
        _ => format!("{} are {}", value(memory), value(part)),
    })
}

fn comparison(first: &Expr, rest: &[(Comparison, Expr)]) -> String {
    use Comparison::*;
    if let Some(text) = holding(first, rest) {
        return text;
    }
    // `0 < x < 10` is easier to read as a range.
    if let [(a, middle), (b, last)] = rest
        && let (Some(x), Some(y)) = (constant(first), constant(last))
    {
        let bounds = match (a, b) {
            (Less | LessEqual, Less | LessEqual) => {
                Some((if *a == Less { x + 1 } else { x }, if *b == Less { y - 1 } else { y }))
            }
            (Greater | GreaterEqual, Greater | GreaterEqual) => {
                Some((if *b == Greater { y + 1 } else { y }, if *a == Greater { x - 1 } else { x }))
            }
            _ => None,
        };
        if let Some((low, high)) = bounds
            && low < high
        {
            let middle = value(middle);
            return format!("{middle} is from {} to {}", grouped(&low), grouped(&high));
        }
    }
    let mut left = first;
    let mut clauses = vec![];
    for (how, right) in rest {
        let how = match how {
            Equal => "equals",
            NotEqual => "differs from",
            Less => "is less than",
            LessEqual => "is at most",
            Greater => "is greater than",
            GreaterEqual => "is at least",
        };
        clauses.push(format!("{} {how} {}", value(left), value(right)));
        left = right;
    }
    clauses.join(" and ")
}

/// A noun: a number, or the expression as code.
fn value(e: &Expr) -> String {
    if let Some(n) = constant(e) {
        return grouped(&n);
    }
    if let ExprKind::Call(name, args) = &e.kind
        && let (Some((signed, width)), [arg]) = (fixed_width(name), &args[..])
    {
        // Only a calculation can leave the range.
        if matches!(arg.kind, ExprKind::Calculate(..) | ExprKind::Negate(_)) {
            let (low, high) = range(signed, width);
            return format!(
                "`{}`, wrapped around to stay from {} to {}",
                written(arg),
                grouped(&low),
                grouped(&high)
            );
        }
    }
    match &e.kind {
        ExprKind::Sum(s) => {
            let from = match (s.from_low, constant(&s.low)) {
                (true, Some(n)) => format!("from {}", grouped(&n)),
                (false, Some(n)) => format!("from {}", grouped(&(n + 1))),
                (true, None) => format!("from {}", value(&s.low)),
                (false, None) => format!("after {}", value(&s.low)),
            };
            let to = if s.to_high { "up to and including" } else { "up to but not including" };
            format!(
                "the sum of `{}`, for `{}` {from} {to} {}",
                written(&s.value),
                s.name,
                value(&s.high)
            )
        }
        ExprKind::If(condition, a, b) => {
            format!("{} if {}, and {} otherwise", value(a), truth(condition), value(b))
        }
        ExprKind::Slice(data, from, to) => format!(
            "the bytes of {} from {} up to but not including {}",
            value(data),
            value(from),
            value(to)
        ),
        ExprKind::Call(name, args) if name == "memory" && args.len() == 2 => {
            bytes(&args[0], &args[1])
        }
        _ => format!("`{}`", written(e)),
    }
}

fn constant(e: &Expr) -> Option<BigInt> {
    match &e.kind {
        ExprKind::Number(n) => Some(n.clone()),
        ExprKind::Negate(a) => Some(-constant(a)?),
        ExprKind::Calculate(how, a, b) => {
            let (a, b) = (constant(a)?, constant(b)?);
            Some(match how {
                Arithmetic::Add => a + b,
                Arithmetic::Subtract => a - b,
                Arithmetic::Multiply => a * b,
                Arithmetic::Divide | Arithmetic::Remainder => return None,
                Arithmetic::Power => {
                    let exponent = u32::try_from(&b).ok()?;
                    let bits = a.bits().max(1).saturating_mul(u64::from(exponent));
                    if bits > crate::limits::BITS {
                        return None;
                    }
                    a.pow(exponent)
                }
            })
        }
        _ => None,
    }
}

/// An item in one fixed form, without comments. Two items with the same form
/// mean the same.
pub fn canonical(item: &Item) -> String {
    let params = |params: &[Param]| {
        let one = |p: &Param| match p.ty.is_empty() {
            true => p.name.clone(),
            false => format!("{}: {}", p.name, p.ty),
        };
        let all: Vec<_> = params.iter().map(one).collect();
        format!("({})", all.join(", "))
    };
    match item {
        Item::Define(d) => {
            let mut text =
                format!("define {}{} = {}\n", d.name, params(&d.params), written(&d.value));
            if let Some(e) = &d.decreases {
                text += &format!("decreases {}\n", written(e));
            }
            text
        }
        Item::Contract(c) => {
            let mut text = format!("contract {}{}\n", c.function, params(&c.params));
            if !c.by.is_empty() {
                let by: Vec<_> = c.by.iter().map(|by| by.name.as_str()).collect();
                text += &format!("by {}\n", by.join(", "));
            }
            for l in &c.lets {
                text += &format!("let {} = {}\n", l.name, written(&l.value));
            }
            c.requires.iter().for_each(|e| text += &format!("requires {}\n", written(e)));
            c.changes.iter().for_each(|e| text += &format!("changes {}\n", written(e)));
            for case in &c.cases {
                text += &match &case.when {
                    When::Always => String::new(),
                    When::If(e) => format!("when {}: ", written(e)),
                    When::Otherwise => "otherwise: ".into(),
                };
                text += &match &case.outcome {
                    Outcome::Returns(e) => format!("returns {}\n", written(e)),
                    Outcome::Such(name, e) => {
                        format!("returns some {name} where {}\n", written(e))
                    }
                    Outcome::Leaves(e) => format!("leaves {}\n", written(e)),
                    Outcome::Raises(kind) => format!("raises {kind}\n"),
                    Outcome::Unspecified => "unspecified\n".into(),
                };
            }
            if let Some(reason) = &c.assumed {
                text += &format!("assumed because \"{reason}\"\n");
            }
            text
        }
        Item::Loop(l) => {
            let mut text = format!("loop {} of {}{}\n", l.number, l.function, params(&l.params));
            for one in &l.lets {
                text += &format!("let {} = {}\n", one.name, written(&one.value));
            }
            l.keeps.iter().for_each(|e| text += &format!("keeps {}\n", written(e)));
            text
        }
        Item::Type(t) => {
            let mut text = format!("type {}\n", t.name);
            if !t.tasks.is_empty() {
                let tasks: Vec<_> = t.tasks.iter().map(|task| task.name.as_str()).collect();
                text += &format!("tasks {}\n", tasks.join(", "));
            }
            t.stream.iter().for_each(|s| text += &format!("stream {}\n", s.name));
            for p in &t.positions {
                let (rest, every) = (written(&p.rest), written(&p.every));
                text += &format!("position {} is {rest} every {every}\n", p.name);
            }
            t.always.iter().for_each(|e| text += &format!("always {}\n", written(e)));
            if let Some(r) = &t.ring {
                text += &format!("ring {} holds {}\n", written(&r.memory), written(&r.holds));
            }
            for s in &t.changes {
                let fields: Vec<_> = s.fields.iter().map(written).collect();
                text += &format!("{} changes {}", s.task, fields.join(", "));
                s.only.iter().for_each(|e| text += &format!(" where {}", written(e)));
                text.push('\n');
            }
            for o in &t.owns {
                let fields: Vec<_> = o.fields.iter().map(written).collect();
                text += &format!("{} owns {}\n", o.task, fields.join(", "));
            }
            for p in &t.plays {
                text += &format!("{} is {} of {}\n", p.task, p.role, written(&p.of));
            }
            text
        }
        Item::Requirement(r) => {
            let met = match &r.met {
                Met::By(functions) => format!("met by {}", functions.join(",\n")),
                Met::Not(reason) => format!("not met because \"{reason}\""),
            };
            format!("requirement \"{}\"\nsays \"{}\"\n{met}\n", r.name, r.says)
        }
    }
}

/// The expression in the spec language, with only the parentheses it needs.
pub fn written(e: &Expr) -> String {
    fn strength(e: &Expr) -> u32 {
        match &e.kind {
            ExprKind::Or(..) => 1,
            ExprKind::And(..) => 2,
            ExprKind::Not(_) => 3,
            ExprKind::Compare(..) => 4,
            ExprKind::Calculate(Arithmetic::Add | Arithmetic::Subtract, ..) => 5,
            // They reach as far to the right as they can.
            ExprKind::If(..) | ExprKind::Sum(_) => 0,
            ExprKind::Calculate(
                Arithmetic::Multiply | Arithmetic::Divide | Arithmetic::Remainder,
                ..,
            ) => 6,
            ExprKind::Negate(_) => 7,
            ExprKind::Calculate(Arithmetic::Power, ..) => 8,
            _ => 9,
        }
    }
    let part = |inner: &Expr, needed: u32| match strength(inner) >= needed {
        true => written(inner),
        false => format!("({})", written(inner)),
    };
    let own = strength(e);
    match &e.kind {
        ExprKind::Number(n) => n.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Name(name) => name.clone(),
        ExprKind::Field(record, field) => format!("{}.{field}", part(record, 9)),
        ExprKind::Call(name, args) => {
            format!("{name}({})", args.iter().map(written).collect::<Vec<_>>().join(", "))
        }
        ExprKind::Old(name) => format!("old {name}"),
        ExprKind::Element(data, index) => format!("{}[{}]", part(data, 9), written(index)),
        ExprKind::Slice(data, from, to) => {
            format!("{}[{} .. {}]", part(data, 9), written(from), written(to))
        }
        ExprKind::If(condition, a, b) => {
            format!("if {} then {} else {}", written(condition), written(a), written(b))
        }
        ExprKind::Sum(s) => format!(
            "sum of {} for {} {} {} {} {}",
            written(&s.value),
            part(&s.low, 5),
            if s.from_low { "<=" } else { "<" },
            s.name,
            if s.to_high { "<=" } else { "<" },
            part(&s.high, 5),
        ),
        ExprKind::Not(a) => format!("not {}", part(a, own)),
        ExprKind::And(a, b) => format!("{} and {}", part(a, own), part(b, own)),
        ExprKind::Or(a, b) => format!("{} or {}", part(a, own), part(b, own)),
        ExprKind::Compare(first, rest) => {
            rest.iter().fold(part(first, own + 1), |text, (how, e)| {
                let how = match how {
                    Comparison::Equal => "==",
                    Comparison::NotEqual => "!=",
                    Comparison::Less => "<",
                    Comparison::LessEqual => "<=",
                    Comparison::Greater => ">",
                    Comparison::GreaterEqual => ">=",
                };
                format!("{text} {how} {}", part(e, own + 1))
            })
        }
        ExprKind::Negate(a) => format!("-{}", part(a, own)),
        ExprKind::Calculate(how, a, b) => match how {
            Arithmetic::Add => format!("{} + {}", part(a, own), part(b, own + 1)),
            Arithmetic::Subtract => format!("{} - {}", part(a, own), part(b, own + 1)),
            Arithmetic::Multiply => format!("{} * {}", part(a, own), part(b, own + 1)),
            Arithmetic::Divide => format!("{} div {}", part(a, own), part(b, own + 1)),
            Arithmetic::Remainder => format!("{} mod {}", part(a, own), part(b, own + 1)),
            Arithmetic::Power => format!("{}^{}", part(a, 9), part(b, 9)),
        },
    }
}
