//! What the spec language accepts, what it refuses and why, and how it reads
//! in English.

use stemma_core::ast::Package;
use stemma_spec::resolve::{Definitions, contract, definition, loops, type_rules};
use stemma_spec::syntax::{ExprKind, Item, Met, Outcome};
use stemma_spec::{Place, chapter, english, parse};

const START: Place = Place { line: 1, column: 1 };

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/contracts.core")).unwrap()
}

fn with_loops() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/loops.core")).unwrap()
}

/// The first error in a text, or nothing.
fn error(text: &str) -> Option<String> {
    error_in(&package(), text)
}

fn error_in(package: &Package, text: &str) -> Option<String> {
    let run = || {
        let items = parse(text, START)?;
        let definitions = Definitions::new(&items)?;
        for item in &items {
            match item {
                Item::Define(d) => definition(d, &definitions, package)?,
                Item::Contract(c) => drop(contract(c, &definitions, package)?),
                Item::Loop(l) => drop(loops(l, &definitions, package)?),
                Item::Type(t) => drop(type_rules(t, &definitions, package)?),
                Item::Requirement(_) => {}
            }
        }
        Ok::<_, stemma_spec::Error>(())
    };
    run().err().map(|e| e.to_string())
}

#[test]
fn errors_say_what_is_wrong() {
    let cases = [
        // Form
        (
            "hello",
            "1:1: expected `define`, `contract`, `loop`, `type` or `requirement`, not `hello`",
        ),
        ("define a = b = 1", "1:14: `=` defines a name; to compare, write `==`"),
        (
            "define a = 1 < 2 > 1",
            "1:18: these comparisons do not form a chain; join them with `and`",
        ),
        (
            "define a = 1 != 2 != 3",
            "1:19: these comparisons do not form a chain; join them with `and`",
        ),
        ("define a = 2^3^4", "1:15: use parentheses to say which `^` comes first"),
        ("define a = 0x10", "1:12: `0x10` is not a decimal number"),
        ("define when = 1", "1:8: `when` has a fixed meaning, so it cannot name a definition"),
        ("define uint8 = 1", "1:8: `uint8` is a type, so it cannot name a definition"),
        ("define a = always", "1:12: expected a value, not `always`"),
        ("contract doubled(n: uint32)", "1:10: this contract does not say what the function does"),
        (
            "contract doubled(n: uint32) otherwise: returns 1",
            "1:29: `otherwise` needs a `when` before it",
        ),
        (
            "contract doubled(n: uint32) returns 1 when n == 1: returns 2",
            "1:39: no case can follow this one, which covers the rest",
        ),
        (
            "contract doubled(n: uint32) returns 1 assumed because \"  \"",
            "1:55: expected a reason between the quotes",
        ),
        // Requirements
        ("requirement A says \"x\"", "1:13: expected where the requirement is from in quotes"),
        ("requirement \"A\" says \"\"", "1:22: expected what it says between the quotes"),
        (
            "requirement \"A\" says \"x\" define a = 1",
            "1:26: expected `met by` or `not met because`, not `define`",
        ),
        ("requirement \"A\" says \"x\" met by", "1:32: expected the name of a function"),
        ("requirement \"A\" says \"x\" met by f, g, f", "1:39: `f` is here twice"),
        (
            "requirement \"A\" says \"x\" not met",
            "1:33: expected `because`, not the end of the block",
        ),
        (
            "requirement \"A\" says \"x\" not met because \"y\" met by f",
            "1:46: nothing can follow here, not even `met`",
        ),
        (
            "requirement \"A\" says \"x\" met by f\nrequirement \"A\" says \"y\" met by g",
            "2:13: \"A\" is here twice",
        ),
        // Names
        ("define a = b", "1:12: nothing here is called `b`"),
        ("define a = b(1)", "1:12: there is no definition `b`"),
        ("define a = 1 define a = 2", "1:21: `a` is defined twice"),
        (
            "define a = b define b = a",
            "1:12: in the definition of `b`, the definition of `a` leads back to itself",
        ),
        (
            "define a(n: int) = a(n - 1)",
            "1:20: the definition of `a` leads back to itself; if it gets closer to an end each time, say how with `decreases …`",
        ),
        (
            "define a(n: int) = if n < 1 then 0 else b(n) decreases n define b(n: int) = if n < 1 then 0 else a(n) decreases n",
            "1:41: in the definition of `b`, the definition of `a` leads back to itself",
        ),
        (
            "define a(n: int) = n decreases n",
            "1:8: `a` does not use itself, so nothing `decreases`",
        ),
        (
            "define a(n: int) = if n < 1 then 0 else a(n - 1) decreases a(n)",
            "1:60: `decreases` cannot use the definition itself",
        ),
        (
            "define a(n: int) = if n < 1 then 0 else sum of a(k) for 0 <= k < n decreases n",
            "1:48: `a` cannot use itself in a sum yet",
        ),
        (
            "define a(p: pointer, n: int) = if n < 1 then 0 else a(p, n - 1) decreases n",
            "1:10: `a` uses itself, so it can only be given numbers, truth values and sequences",
        ),
        (
            "define a(p: sequence of uint8, q: sequence of uint8, n: int) = n < 1 or a(q, p, n - 1) decreases n",
            "1:75: where `a` uses itself, it has to pass on `p` as it is",
        ),
        (
            "define a(n: int) = n < 1 or a(n - 1) decreases n define b = a(1) + 1",
            "1:61: this has to be a number, but is a truth value",
        ),
        (
            "define a(n: int) = n < 1 or a(n - 1) decreases n == 1",
            "1:48: this has to be a number, but is a truth value",
        ),
        ("contract tripled(n: uint32) returns 1", "1:10: the code has no function `tripled`"),
        (
            "contract careful(n: uint32) returns 1",
            "1:10: the code has no function `careful`; did you mean `broken.careful`?",
        ),
        ("contract doubled(n: uint32) returns n.x", "1:37: this has no field `x`: it is `uint32`"),
        (
            "contract fixed.same(p: Pair) returns p.third",
            "1:38: `shapes.Pair` has no field `third`",
        ),
        ("contract fixed.same(p: Triple) returns p", "1:21: there is no type `Triple`"),
        (
            "contract ring.before(b: uint32, a: uint32) returns true",
            "1:22: `b` is a different parameter in the code",
        ),
        (
            "define n = 1 contract doubled(n: uint32) returns n",
            "1:31: `n` is also the name of a definition",
        ),
        ("contract doubled(n: uint32) let n = 1 returns n", "1:33: `n` has a meaning here already"),
        // Types
        (
            "contract doubled(n: uint16) returns 1",
            "1:18: `n` is an integer of 32 bits in the code, not `uint16`",
        ),
        (
            "contract doubled() returns 1",
            "1:10: `doubled` has 1 parameters, but the contract names 0",
        ),
        (
            "contract doubled(n: uint32) returns n == 1",
            "1:37: the function returns an integer of 32 bits, but this is a truth value",
        ),
        (
            "contract doubled(n: uint32) returns 2 * n",
            "1:37: this number can have any size; write `uint32(…)` or `int32(…)` to say how it becomes the function's result",
        ),
        (
            "contract doubled(n: uint32) returns 2^32",
            "1:37: 4294967296 does not fit an integer of 32 bits",
        ),
        (
            "contract doubled(n: uint32) when n: returns 1",
            "1:34: this has to be true or false, but is `uint32`",
        ),
        (
            "contract doubled(n: uint32) returns 1 + (n == 1)",
            "1:41: this has to be a number, but is a truth value",
        ),
        (
            "contract doubled(n: uint32) when n == true: returns 1",
            "1:39: `uint32` cannot be compared with a truth value",
        ),
        (
            "contract fixed.same(p: Pair) when p.first < 5: returns p",
            "1:45: an integer of 32 bits without a sign (`uint32(…)` and `int32(…)` give it one) cannot be compared with a number",
        ),
        ("define f(a: uint8) = a define g = f(256)", "1:37: 256 is not a `uint8`"),
        (
            "define f(a: uint8) = a define g(b: int8) = f(b)",
            "1:46: `a` has to be a `uint8`, but this is `int8`",
        ),
        ("define f(a: uint8) = a define g = f(1, 2)", "1:35: `f` takes 1 values, not 2"),
        (
            "contract doubled(n: uint32) raises rust.panic",
            "1:29: the function does not raise `rust.panic`: it never raises anything",
        ),
        // Size
        ("define a = 2^5000", "1:12: this power is negative or too large"),
    ];
    for (text, message) in cases {
        assert_eq!(error(text).as_deref(), Some(message), "{text}");
    }
}

#[test]
fn correct_texts_are_accepted() {
    for text in [
        "",
        "# only a comment",
        "define a = -2^3 * 4 + 1",
        "define f(a: uint8, b: int) = a + b == b + a and not (a < 0 or a > 255)",
        "define half = 2^31 contract doubled(n: uint32) when n < half: returns 1 otherwise: returns -1",
        "contract fixed.same(p: shapes.Pair) let q = p returns q",
        "contract fixed.same(p: Pair) when p.first == p.second: returns p otherwise: unspecified",
        "contract fixed.days_left(today: int, due: int)\n  when due - today < 0: raises python.ValueError\n  otherwise: returns due - today",
        // A definition with arguments does not clash with a parameter.
        "define n(x: int) = x + 1 contract doubled(n: uint32) returns uint32(n(n))",
    ] {
        assert_eq!(error(text), None, "{text}");
    }
}

/// The text comes from users, so it must not exhaust anything.
#[test]
fn hostile_texts_are_refused() {
    let deep = |open: &str, close: &str| {
        format!("define a = {}1{}", open.repeat(100_000), close.repeat(100_000))
    };
    for text in [deep("(", ")"), deep("-", ""), deep("a(", ")"), deep("1+", ""), deep("1*", "")] {
        let message = error(&text).unwrap();
        assert!(message.contains("too deeply") || message.contains("too long"), "{message}");
    }
    let nots = format!("define a = {}true", "not ".repeat(100_000));
    assert!(error(&nots).unwrap().contains("too deeply"));
    assert!(error(&format!("define a = {}", "9".repeat(100_000))).unwrap().contains("too long"));
    // Definitions that double in size at each step.
    let mut text = "define d0(x: int) = x\n".to_string();
    for i in 1..60 {
        text += &format!("define d{i}(x: int) = d{}(d{}(x) + x)\n", i - 1, i - 1);
    }
    assert!(error(&text).unwrap().contains("too large"));
    let fields = format!("define f(p: Pair) = p{}", ".first".repeat(100_000));
    assert!(error(&fields).unwrap().contains("too long"));
}

#[test]
fn function_names_can_hold_almost_anything() {
    for (text, name, params) in [
        ("contract a::b::operator<(x: T) unspecified", "a::b::operator<", 1),
        ("contract operator()(x: T, y: U<V, W>) unspecified", "operator()", 2),
        ("contract operator()() unspecified", "operator()", 0),
        ("contract A::operator bool() unspecified", "A::operator bool", 0),
        (
            "contract <Vec<T> as Index<usize>>::index(\n  i: uint64) unspecified",
            "<Vec<T> as Index<usize>>::index",
            1,
        ),
        ("contract (*Buffer).Write(p: seq) unspecified", "(*Buffer).Write", 1),
    ] {
        let items = parse(text, START).unwrap_or_else(|e| panic!("{text}: {e}"));
        let [Item::Contract(c)] = &items[..] else { panic!("{text}") };
        assert_eq!((c.function.as_str(), c.params.len()), (name, params), "{text}");
    }
}

#[test]
fn operators_bind_as_in_mathematics() {
    let same = [
        ("a or b and not c == d", "a or (b and (not (c == d)))"),
        ("-2^2 + 3 * 4 - 5", "((-(2^2)) + (3 * 4)) - 5"),
        ("0 <= a < b", "0 <= a < b"),
        ("a div 2 * 3 mod 4 - b[i + 1]", "(((a div 2) * 3) mod 4) - (b[(i + 1)])"),
        ("if a == 1 then b else c + 1", "if (a == 1) then b else (c + 1)"),
        ("1 + (if a then b else c)", "1 + ((if a then b else c))"),
        ("sum of a * k + 1 for 0 <= k < n + 1", "sum of ((a * k) + 1) for 0 <= k < (n + 1)"),
        ("2 * (sum of k for 0 < k <= n)", "2 * ((sum of k for 0 < k <= n))"),
        ("old a + b.c[0].d", "(old a) + (((b.c)[0]).d)"),
    ];
    for (short, long) in same {
        let read = |text: &str| {
            let items = parse(&format!("define x = {text}"), START).unwrap();
            let Item::Define(d) = &items[0] else { unreachable!() };
            english::written(&d.value)
        };
        assert_eq!(read(short), read(long));
        assert_eq!(read(&read(short)), read(short));
    }
}

#[test]
fn chapters_keep_prose_and_places_apart() {
    let text = "# Title\n\n```text\n```stemma\nnot formal\n```\n\nProse.\n\n```stemma\ndefine a = 1\n\n\ndefine b = ?\n```\n";
    assert_eq!(chapter::read(text).unwrap_err().to_string(), "14:12: unexpected `?`");
    let parts = chapter::read(&text.replace('?', "2")).unwrap();
    assert_eq!(parts.len(), 2, "{parts:?}");
    assert_eq!(chapter::items(&parts).map(Item::name).collect::<Vec<_>>(), ["a", "b"]);
    let open = chapter::read("```stemma\ndefine a = 1").unwrap_err();
    assert_eq!(open.to_string(), "2:1: this formal block is not closed");
}

#[test]
fn dependencies_are_exact() {
    let text = "define a = 1 define b(x: int) = a + x define c = 2 define n(x: int) = c \
                contract doubled(n: uint32) when b(n) > 1: returns 1 otherwise: unspecified";
    let items = parse(text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let names: Vec<_> = definitions.reached(&items[4]).iter().map(|d| d.name.as_str()).collect();
    // Not `n`, which is a parameter here, and so not `c`.
    assert_eq!(names, ["a", "b"]);
}

#[test]
fn contracts_read_as_english() {
    let text = "define limit = 2^31
        define distance(a: uint32, b: uint32) = uint32(b - a)
        define near(a: uint32, b: uint32) = 0 < distance(a, b) < limit
        contract ring.before(a: uint32, b: uint32)
          let ahead = distance(a, b)
          requires a != 7
          when ahead == 0:            returns false
          when 0 < ahead < 2^31:      returns true
          when ahead == limit:        unspecified
          otherwise:                  returns a == b or near(a, b)";
    let items = parse(text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let Item::Contract(c) = &items[3] else { unreachable!() };
    let used = definitions.reached(&items[3]);
    let english = english::contract(c, &used, &definitions);
    assert_eq!(
        english.contract,
        [
            "Here `ahead` stands for `distance(a, b)`.",
            "Whoever calls it must make sure that `a` differs from 7.",
            "If `ahead` equals 0, it returns false.",
            "If `ahead` is from 1 to 2,147,483,647, it returns true.",
            "If `ahead` equals `limit`, it returns, but the contract does not say what.",
            "In all other cases, it returns whether `a` equals `b` or `near(a, b)` holds.",
        ]
    );
    assert_eq!(
        english.definitions,
        [
            "`distance(a, b)` is `b - a`, wrapped around to stay from 0 to 4,294,967,295.",
            "`limit` is 2,147,483,648.",
            "`near(a, b)` means that 0 is less than `distance(a, b)` and `distance(a, b)` is less than `limit`.",
        ]
    );
    let Outcome::Returns(e) = &c.cases[3].outcome else { unreachable!() };
    assert!(matches!(e.kind, ExprKind::Or(..)));
}

#[test]
fn a_block_is_split_without_loss() {
    let text = "# one\ndefine a = 1 # after\n\n# two\ndefine b = a\n\n\ncontract f() # end\n  unspecified\n";
    let pieces = stemma_spec::pieces(text, START).unwrap();
    let texts: Vec<_> = pieces.iter().map(|p| (p.before, p.text)).collect();
    assert_eq!(
        texts,
        [
            ("", "# one\ndefine a = 1"),
            (" ", "# after\n\n# two\ndefine b = a"),
            ("\n\n\n", "contract f() # end\n  unspecified"),
        ]
    );
    // Comments and layout do not change what an item means.
    let again = parse("define   a=1", START).unwrap();
    assert_eq!(english::canonical(&again[0]), english::canonical(&pieces[0].item));
}

#[test]
fn requirements_name_functions() {
    let text = "requirement \"A 1, B\" # why
          says \"It has to
                stop\"
          met by a::f, m<int, 2>::g,  # both
            a::operator<,
            h(int, int)
        requirement \"A 2\" says \"It never stops.\" not met because \"it has to\"
        contract doubled(n: uint32) returns 1";
    let items = parse(text, START).unwrap();
    let [Item::Requirement(a), Item::Requirement(b), Item::Contract(_)] = &items[..] else {
        panic!("{items:?}")
    };
    let names = ["a::f", "m<int, 2>::g", "a::operator<", "h(int, int)"];
    assert_eq!(a.met, Met::By(names.map(String::from).to_vec()));
    assert_eq!(b.met, Met::Not("it has to".into()));
    assert!(a.names("a::f") && !a.names("f") && !b.names("a::f"));
    // Its fixed form means the same.
    for item in &items[..2] {
        let again = parse(&english::canonical(item), START).unwrap();
        assert_eq!(english::canonical(&again[0]), english::canonical(item));
    }
    assert_eq!(
        english::requirement(a).contract,
        [
            "A 1, B asks for this: It has to stop.",
            "The contracts of `a::f` and `m<int, 2>::g` and `a::operator<` and `h(int, int)` together say this.",
        ]
    );
    assert_eq!(
        english::requirement(b).contract,
        [
            "A 2 asks for this: It never stops.",
            "The code does not do this. The reason given: it has to",
        ]
    );
}

#[test]
fn errors_about_memory_and_loops_say_what_is_wrong() {
    let package = with_loops();
    let f = "contract fixed.total(p: const uint8_t*, n: uint64)";
    let l = "loop 1 of fixed.total(p: const uint8_t*, n: uint64)";
    let cases = [
        // Expressions
        (
            "define a(s: sequence of int8) = s[0]".to_string(),
            "1:10: only a `sequence of uint8` can be used so far",
        ),
        ("define a(n: int) = n[0]".into(), "1:20: this has to be a sequence, but is a number"),
        ("define a(n: int) = size(n)".into(), "1:25: this has to be a sequence, but is a number"),
        ("define a(n: int, m: int) = n div m".into(), "1:28: the divisor has to be a constant"),
        ("define a(n: int) = n mod 0".into(), "1:20: the divisor has to be greater than 0"),
        (
            "define a(n: int) = n mod 2 mod".into(),
            "1:31: expected a value, not the end of the block",
        ),
        (
            "define a(n: int) = sum of k for k < n".into(),
            "1:20: a sum ends with its range, such as `for 0 <= k < n`",
        ),
        (
            "define a(n: int) = sum of k == 1 for 0 <= k < n".into(),
            "1:27: this has to be a number, but is a truth value",
        ),
        (
            "define a(n: int) = if n then 1 else 2".into(),
            "1:23: this has to be true or false, but is a number",
        ),
        (
            "define a(n: int) = if n == 0 then 1".into(),
            "1:36: expected `else`, not the end of the block",
        ),
        (
            "define a(n: int) = if n == 0 then 1 else true".into(),
            "1:42: this has to be a number, but is a truth value",
        ),
        ("define size = 1".into(), "1:8: `size` has a fixed meaning"),
        // Memory
        (format!("{f} returns memory(n, n)[0]"), "1:67: this has to be a pointer, but is `uint64`"),
        (
            format!("{f} returns memory(p)[0]"),
            "1:60: `memory` takes a pointer and a number of bytes",
        ),
        (format!("{f} returns uint32(p)"), "1:67: this has to be a number, but is a pointer"),
        (
            format!("{f} when readable(p, n): unspecified otherwise: unspecified"),
            "1:57: `readable` can only stand after `requires` or `always`, by itself or joined to others with `and`",
        ),
        (
            format!("{f} requires readable(p, n) or n == 0 unspecified"),
            "1:61: `readable` can only stand after `requires` or `always`, by itself or joined to others with `and`",
        ),
        (
            format!("{f} requires old n == n unspecified"),
            "1:61: `old` only has a meaning in what a loop keeps, and in what a function returns or leaves",
        ),
        (
            "contract fixed.total(p: int32, n: uint64) unspecified".into(),
            "1:22: `p` is a pointer in the code, not `int32`: `fixed.total(const uint8_t*, size_t)`",
        ),
        (format!("{f} returns some n where n == 1"), "1:52: `n` has a meaning here already"),
        (format!("{f} returns some r"), "1:66: expected `where`, not the end of the block"),
        // Loops
        (
            "loop one of fixed.total() keeps true".into(),
            "1:6: expected the number of the loop, counted from 1",
        ),
        (l.into(), "1:11: this does not say what the loop keeps"),
        (format!("{l} keeps true returns 1"), "1:64: expected `keeps`, not `returns`"),
        (format!("{l} keeps true let a = 1"), "1:64: `let` comes before what the loop keeps"),
        (format!("{l} keeps nowhere == 1"), "1:59: nothing here is called `nowhere`"),
        (format!("{l} keeps old s == 1"), "1:59: `s` is not a parameter"),
        (format!("{l} keeps n"), "1:59: this has to be true or false, but is `uint64`"),
        (
            format!("{l} keeps readable(p, n)"),
            "1:59: `readable` can only stand after `requires` or `always`, by itself or joined to others with `and`",
        ),
        (l.replace("loop 1", "loop 2") + " keeps true", "1:11: `fixed.total` has only one loop"),
        ("loop 1 of some(n: uint32) keeps true".into(), "1:11: `some` has no loops"),
    ];
    for (text, message) in cases {
        assert_eq!(error_in(&package, &text).as_deref(), Some(message), "{text}");
    }
}

#[test]
fn texts_about_memory_and_loops_are_accepted() {
    let package = with_loops();
    let f = "contract fixed.total(p: const uint8_t*, n: uint64)";
    let l = "loop 1 of fixed.total(p: const uint8_t*, n: uint64)";
    for text in [
        format!("{f} requires readable(p, n) returns some r where uint32(r) <= size(memory(p, n))"),
        format!("{f} requires n < 5 and readable(p, n) unspecified"),
        // A number without a sign counts bytes, so it needs no conversion.
        format!("{f} requires readable(p, 2 * n + 1) unspecified"),
        format!("{l} let d = memory(p, n) keeps uint32(s) <= 255 * n and old n == n"),
        "define last(d: sequence of uint8) = if size(d) > 0 then d[size(d) - 1] else 0".into(),
        "define many(n: int) = sum of (sum of j * k for 0 <= j < k) for 0 <= k < n".into(),
        "define many(n: int) = (n mod 7) div 2".into(),
    ] {
        assert_eq!(error_in(&package, &text), None, "{text}");
        let item = &parse(&text, START).unwrap()[0];
        let canonical = english::canonical(item);
        assert_eq!(english::canonical(&parse(&canonical, START).unwrap()[0]), canonical);
    }
}

#[test]
fn memory_and_loops_read_as_english() {
    let text = "define total(d: sequence of uint8, n: int) = sum of d[k] for 0 <= k < n
        define half(n: int) = if n mod 2 == 0 then n div 2 else 0
        contract fixed.total(p: const uint8_t*, n: uint64)
          let data = memory(p, n)
          requires readable(p, n)
          when n == 0:  returns 0
          otherwise:    returns some r where uint32(r) <= total(data, n)
        loop 1 of fixed.total(p: const uint8_t*, n: uint64)
          keeps uint64(i) <= old n";
    let items = parse(text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let Item::Contract(c) = &items[2] else { unreachable!() };
    let Item::Loop(l) = &items[3] else { unreachable!() };
    assert_eq!(
        english::contract(c, &[], &definitions).contract,
        [
            "Here `data` stands for the `n` bytes at `p`.",
            "Whoever calls it must make sure that the `n` bytes at `p` exist and have been written.",
            "If `n` equals 0, it returns 0.",
            "In all other cases, it returns some `r`, and the contract only says that `uint32(r)` is at most `total(data, n)`.",
        ]
    );
    assert_eq!(
        english::a_loop(l, &[], &definitions).contract,
        ["Each time the loop begins or starts over, `uint64(i)` is at most `old n`."]
    );
    let Item::Define(total) = &items[0] else { unreachable!() };
    let Item::Define(half) = &items[1] else { unreachable!() };
    assert_eq!(
        english::definition(total, &definitions),
        "`total(d, n)` is the sum of `d[k]`, for `k` from 0 up to but not including `n`."
    );
    assert_eq!(
        english::definition(half, &definitions),
        "`half(n)` is `n div 2` if `n mod 2` equals 0, and 0 otherwise."
    );
}

fn with_objects() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/objects.core")).unwrap()
}

#[test]
fn errors_about_objects_say_what_is_wrong() {
    let package = with_objects();
    let f = "contract fixed.changes(a: Range&, b: Range&)";
    let g = "contract fixed.alias(a: Loose&, b: const Loose&)";
    let p = "contract fixed.plus(p: const uint8_t*, n: uint64)";
    let cases = [
        // Types
        ("type Range".to_string(), "1:6: this does not say what always holds"),
        ("type Rang\nalways true".into(), "1:6: there is no type `Rang`"),
        ("type Range\nalways middle == 1".into(), "2:8: nothing here is called `middle`"),
        (
            "type Range\nalways low".into(),
            "2:8: this has to be true or false, but is an integer of 32 bits without a sign (`uint32(…)` and `int32(…)` give it one)",
        ),
        (
            "type Range\nalways old low == low".into(),
            "2:8: `old` only has a meaning in what a loop keeps, and in what a function returns or leaves",
        ),
        (
            "type Range\nreturns 1".into(),
            "2:1: expected `always`, `tasks`, `stream`, `position`, `ring` or the name of a task, not `returns`",
        ),
        (
            "type Range\nlet a = 1".into(),
            "2:1: expected `always`, `tasks`, `stream`, `position`, `ring` or the name of a task, not `let`",
        ),
        (
            "type Range\nalways true\ntype Range\nalways true".into(),
            "3:6: `Range` has rules in two places",
        ),
        // References and `this`
        (
            "contract fixed.changes(a: Loose&, b: Range&) unspecified".into(),
            "1:24: `a` refers to a `Range` in the code, not `Loose&`",
        ),
        (
            "contract fixed.changes(this, b: Range&) unspecified".into(),
            "1:24: `fixed.changes` has no `this` in the code",
        ),
        (
            "contract fixed.plus(this, n: uint64) unspecified".into(),
            "1:21: `fixed.plus` has no `this` in the code",
        ),
        (
            "contract fixed.places(n: uint32) unspecified".into(),
            "1:10: `fixed.places` has 2 parameters, but the contract names 1",
        ),
        // What changes
        (format!("{g} changes c unspecified"), "1:58: nothing here is called `c`"),
        (
            format!("{p} changes p unspecified"),
            "1:59: only an object that the function is given a reference to can be changed",
        ),
        (
            format!("{f} changes a leaves a.low"),
            "1:63: this has to be true or false, but is an integer of 32 bits without a sign (`uint32(…)` and `int32(…)` give it one)",
        ),
        (
            format!("{f} requires old a == a unspecified"),
            "1:55: `old` only has a meaning in what a loop keeps, and in what a function returns or leaves",
        ),
        (format!("{f} returns a"), "1:54: the function returns nothing, but this is an object"),
        (format!("{f} changes a leaves a.middle == a.low"), "1:63: `Range` has no field `middle`"),
        // Pointers
        (format!("{p} returns p * n"), "1:59: a pointer can only be moved, with `+` and `-`"),
        (format!("{p} returns n"), "1:59: the function returns a pointer, but this is `uint64`"),
        (format!("{p} returns some r where r != p"), "1:51: the function returns a pointer"),
        (
            format!("{p} when p < p: unspecified"),
            "1:60: this is neither less nor greater than anything: it is a pointer",
        ),
        (
            format!("{p} when p == n: unspecified"),
            "1:61: a pointer cannot be compared with `uint64`",
        ),
        (
            format!("{p} requires apart(p, n, p) unspecified"),
            "1:66: this is a pointer: `apart` also needs to know how many bytes there are, as in \
             `apart(p, m, q, n)`",
        ),
        (
            format!("{p} requires apart(p) unspecified"),
            "1:60: `apart` takes two objects, two pairs of a pointer and a number of bytes, or an \
             object and such a pair",
        ),
        (
            format!("{p} requires apart(p, p) unspecified"),
            "1:66: this is a pointer: `apart` also needs to know how many bytes there are, as in \
             `apart(p, m, q, n)`",
        ),
        (
            format!("{f} requires apart(a, b.low) unspecified"),
            "1:64: this has to be an object, but is an integer of 32 bits without a sign \
             (`uint32(…)` and `int32(…)` give it one)",
        ),
        (
            format!("{p} requires apart(n, p, p, n) unspecified"),
            "1:66: this has to be a pointer, but is `uint64`",
        ),
    ];
    for (text, message) in cases {
        assert_eq!(error_in(&package, &text).as_deref(), Some(message), "{text}");
    }
}

#[test]
fn texts_about_objects_are_accepted() {
    let package = with_objects();
    let f = "contract fixed.changes(a: Range&, b: Range&)";
    let p = "contract fixed.plus(p: const uint8_t*, n: uint64)";
    for text in [
        "type Range\nalways uint32(low) <= uint32(high)\nalways uint32(high) < 100".into(),
        "type View\nalways readable(data, length) and uint64(length) > 0".into(),
        "define small(n: uint32) = n < 9\ntype Range\nalways small(low)".into(),
        "define wide(r: Range) = uint32(r.high) > 9 contract fixed.valid(r: const Range&) requires wide(r) unspecified".into(),
        format!("{f} changes a, b unspecified"),
        format!("{f} changes a leaves uint32(a.low) == 0 and a.high == old b.high"),
        format!("{f} changes a leaves a == old b"),
        "contract fixed.places(this, n: uint32) changes this leaves uint32(this.low) == n".into(),
        "contract fixed.view(v: const View&, i: uint64) requires uint64(v.length) > i unspecified".into(),
        format!("{p} requires apart(p, n, p + n, n) returns p + n"),
        format!("{f} requires apart(a, b) changes a unspecified"),
        format!("{p} when n == 0: returns p otherwise: returns p + 1"),
        "define next(p: pointer) = p + 1".into(),
    ] {
        assert_eq!(error_in(&package, &text), None, "{text}");
        for item in &parse(&text, START).unwrap() {
            let canonical = english::canonical(item);
            assert_eq!(english::canonical(&parse(&canonical, START).unwrap()[0]), canonical);
        }
    }
}

#[test]
fn objects_read_as_english() {
    let text = "type Range
          always uint32(low) <= uint32(high)
        type View
          always readable(data, length)
        contract fixed.places(this, n: uint32)
          changes this
          leaves uint32(this.low) + uint32(this.high) == n
        contract fixed.alias(a: Loose&, b: const Loose&)
          requires a.low != b.low and apart(a, b)
          changes a
          when uint32(a.low) == 0:  leaves a == old b
          otherwise:                leaves a.high == old a.high
        contract fixed.plus(p: const uint8_t*, n: uint64)
          requires apart(p, n, p + n, 1)
          returns p + n";
    let items = parse(text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let said: Vec<_> = items
        .iter()
        .flat_map(|item| match item {
            Item::Type(t) => english::a_type(t, &[], &definitions).contract,
            Item::Contract(c) => english::contract(c, &[], &definitions).contract,
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(
        said,
        [
            "For every `Range` that a function is given or returns, `uint32(low)` is at most `uint32(high)`.",
            "For every `View` that a function is given or returns, the `length` bytes at `data` exist and have been written.",
            "It may change `this`, and nothing else.",
            "Always, once it is done, `uint32(this.low) + uint32(this.high)` equals `n`.",
            "Whoever calls it must make sure that `a.low` differs from `b.low` and `a` and `b` have no bytes in common.",
            "It may change `a`, and nothing else.",
            "If `uint32(a.low)` equals 0, once it is done, `a` equals `old b`.",
            "In all other cases, once it is done, `a.high` equals `old a.high`.",
            "Whoever calls it must make sure that the `n` bytes at `p` and the byte at `p + n` have none in common.",
            "Always, it returns `p + n`.",
        ]
    );
}

fn with_shared() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/shared.core")).unwrap()
}

/// The type `Ring` of the package, with one line replaced or added.
fn ring(from: &str, to: &str) -> String {
    let ring = "type Ring
  tasks writer, reader
  stream data
  position start is uint32(first) every 2 * uint32(size)
  position end is uint32(next) every 2 * uint32(size)
  ring memory(bytes, uint32(size)) holds data[start .. end]
  reader changes first
  writer changes next";
    assert!(from.is_empty() || ring.contains(from), "{from}");
    match from {
        "" => format!("{ring}{to}\n"),
        _ => format!("{}\n", ring.replacen(from, to, 1)),
    }
}

#[test]
fn errors_about_shared_objects_say_what_is_wrong() {
    let package = with_shared();
    let contract = |clauses: &str| {
        format!("{}contract fixed.take(r: Ring&)\n  changes r\n{clauses}", ring("", ""))
    };
    let returns = |what: &str| contract(&format!("  by reader\n  returns some b where {what}"));
    let changes = |what: &str| ring("reader changes first", &format!("reader changes {what}"));
    let always = |what: &str| ring("", &format!("\n  always {what}"));
    let part = "r.data[r.start .. r.start + 1]";
    let alone = "that memory is a part of a stream can only be said by itself or joined to others with `and`, and not in a condition";
    let kinds = "expected `always`, `tasks`, `stream`, `position`, `ring` or the name of a task";
    let cases = [
        (ring("  tasks writer, reader\n", ""), format!("6:3: {kinds}, not `reader`")),
        (ring("writer, reader", "writer, writer"), "2:17: there are two tasks `writer`".into()),
        (ring("writer, reader", "writer, ring"), "2:17: `ring` has a fixed meaning here".into()),
        (ring("", "\n  stream more"), "9:10: a type can only have one stream so far".into()),
        (
            ring("", "\n  ring memory(bytes, 1) holds data[start .. end]"),
            "9:3: a type can only have one ring so far".into(),
        ),
        (ring("", "\n  helper changes first"), format!("9:3: {kinds}, not `helper`")),
        (ring("stream data", "stream more"), "6:42: nothing here is called `data`".into()),
        (ring("stream data", "stream size"), "3:10: `size` has a meaning here already".into()),
        (ring("position end is", "position end"), "5:16: expected `is`, not `uint32`".into()),
        (
            ring("data[start .. end]", "data"),
            "6:42: a ring holds a part of the stream, such as `data[start .. end]`".into(),
        ),
        (
            changes("size"),
            "7:18: `size` cannot change, since a position or the ring is measured by it".into(),
        ),
        (changes("first, first"), "7:25: this says twice how `reader` changes it".into()),
        (changes("uint32(first)"), "7:18: this is not a field".into()),
        (
            changes("first where uint32(next) >= 1"),
            "7:37: `next` can change at any time, so this cannot be about it".into(),
        ),
        (always("uint32(size) < missing"), "9:25: nothing here is called `missing`".into()),
        (
            contract("  by helper\n  unspecified"),
            "11:6: there is no task `helper`, only `reader`, `writer`".into(),
        ),
        (
            contract("  by reader, helper\n  unspecified"),
            "11:14: there is no task `helper`, only `reader`, `writer`".into(),
        ),
        (
            contract("  by reader, reader\n  unspecified"),
            "11:14: this names `reader` twice".into(),
        ),
        (
            returns("holds(r.start)"),
            "12:30: `holds` takes a part of a stream, such as `data[a .. b]`, but this is a number".into(),
        ),
        (returns(&format!("r.start == 1 or holds({part})")), format!("12:24: {alone}")),
        (
            returns("writable(r.bytes, 1)"),
            "12:24: `writable` can only stand after `requires` or `always`, by itself or joined to others with `and`".into(),
        ),
        (
            ring("  ring memory(bytes, uint32(size)) holds data[start .. end]\n", "")
                + &format!("contract fixed.take(r: Ring&)\n  by reader\n  requires holds({part})\n  unspecified"),
            "10:12: nothing says that a ring holds a part of this stream".into(),
        ),
        (
            "contract fixed.take(r: Ring&)\n  by reader\n  changes r\n  unspecified".into(),
            "2:6: nothing says that several tasks use what this function is given; that takes `tasks` in the rules of a type".into(),
        ),
        (returns("uint8(b) == r.data"), "12:36: `uint8` cannot be compared with a stream".into()),
        (
            returns(&format!("{part} == {part}")),
            "12:58: a part of a stream cannot be compared with a part of a stream".into(),
        ),
        (
            returns(&format!("memory(r.bytes, 1) != {part}")),
            "12:46: memory and a part of a stream can only be compared with `==`".into(),
        ),
        (returns(&format!("r.start == 1 or memory(r.bytes, 1) == {part}")), format!("12:24: {alone}")),
        (returns(&format!("not memory(r.bytes, 1) == {part}")), format!("12:24: {alone}")),
        (returns("r.start == r.missing"), "12:35: `Ring` has no field `missing`".into()),
        (returns("r.low == 1"), "12:24: `Ring` has no field `low`".into()),
    ];
    for (text, message) in cases {
        assert_eq!(error_in(&package, &text), Some(message), "{text}");
    }
    for text in [
        ring("", ""),
        contract("  by reader\n  unspecified"),
        contract("  by reader, writer\n  unspecified"),
        contract(&format!("  by reader\n  requires holds({part})\n  unspecified")),
        contract("  by reader\n  requires writable(r.bytes, 8)\n  unspecified"),
        returns(&format!("r.start == 1 and holds({part})")),
        returns(&format!("memory(r.bytes, 1) == {part}")),
        returns("old r.start <= r.start == uint32(r.first)"),
        ring("tasks writer, reader", "tasks reader, writer"),
        changes("first where uint32(first) >= uint32(old first)"),
    ] {
        assert_eq!(error_in(&package, &text), None, "{text}");
    }
}

#[test]
fn roles_and_wake_ups_read_as_english() {
    let text = room(
        "",
        "\ncontract fixed.sleeps(r: Room&)\n  by keeper\n  changes r\n  returns some b where b or waits(r.bell.up, uint32(r.note) > 0) or nobody_waits(r.bell.up, uint32(r.note) > 0)",
    );
    let items = parse(&text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let [.., Item::Type(t), Item::Contract(c)] = &items[..] else { unreachable!() };
    let mut said = english::a_type(t, &[], &definitions).contract;
    said.extend(english::contract(c, &[], &definitions).contract);
    assert_eq!(
        said,
        [
            "Several tasks may use a `Room` at the same time, but only one as each of these: `keeper` and `visitor`.",
            "For every `Room` that a function is given or returns, `uint32(note)` is at most 10.",
            "Only the task `keeper` reads or changes `note`.",
            "The task `keeper` is the `watcher` of `lamp`.",
            "The task `keeper` is the `sleeper` of `bell`.",
            "The task `visitor` is the `lighter` of `lamp`.",
            "The task `visitor` is the `ringer` of `bell`.",
            "While it is in use, nobody changes anything else in it.",
            "Only the task `keeper` calls it.",
            "It may change `r`, and nothing else.",
            "Always, it returns some `b`, and the contract only says that `b` is true or it set `r.bell.up` and, at some moment after that, it was not so that (`uint32(r.note)` is greater than 0) or at some moment, `r.bell.up` was not set or it was not so that (`uint32(r.note)` is greater than 0), and since then the function has done nothing that makes that true.",
        ]
    );
    for item in &items {
        let form = english::canonical(item);
        let again = parse(&form, START).unwrap();
        assert_eq!(english::canonical(&again[0]), form);
    }
}

/// The type `Room` of the package and the two inside of it, with one line
/// replaced or added.
fn room(from: &str, to: &str) -> String {
    let room = "type Lamp
  tasks lighter, watcher
  lighter changes level
type Bell
  tasks sleeper, ringer
  sleeper changes up
  ringer changes up
type Room
  tasks keeper, visitor
  keeper is watcher of lamp, sleeper of bell
  visitor is lighter of lamp, ringer of bell
  keeper owns note
  always uint32(note) <= 10";
    assert!(from.is_empty() || room.contains(from), "{from}");
    match from {
        "" => format!("{room}{to}\n"),
        _ => format!("{}\n", room.replacen(from, to, 1)),
    }
}

#[test]
fn errors_about_objects_inside_of_others_say_what_is_wrong() {
    let package = with_shared();
    let waits = |what: &str| {
        room(
            "",
            &format!(
                "\ncontract fixed.sleeps(r: Room&)\n  by keeper\n  changes r\n  returns some b where {what}"
            ),
        )
    };
    let alone = "`waits` and `nobody_waits` can only stand after `leaves` and `returns some … where`, by themselves or joined to others with `and` and `or`";
    let cases = [
        (
            room("watcher of lamp", "helper of lamp"),
            "10:13: there is no task `helper`, only `lighter`, `watcher`",
        ),
        (
            room("watcher of lamp", "lighter of lamp"),
            "8:6: `keeper` and `visitor` cannot both be the `lighter` of the same object",
        ),
        (
            room("watcher of lamp", "watcher of lamp, lighter of lamp"),
            "10:30: a task has only one role for each object",
        ),
        (
            room("watcher of lamp", "watcher of note"),
            "10:24: only an object inside of this one has roles",
        ),
        (
            room("keeper owns note", "keeper owns lamp"),
            "12:15: several tasks use an object in there, so this belongs in the rules of its type",
        ),
        (
            room("keeper owns note", "keeper has note"),
            "12:10: expected `changes`, `owns` or `is`, not `has`",
        ),
        (room("", "\n  visitor owns note"), "14:16: something else is said about who uses this"),
        (room("", "\n  visitor changes note"), "12:15: something else is said about who uses this"),
        (waits("not waits(r.bell.up, true)"), alone),
        (waits("waits(r.bell.up)"), "17:24: `waits` takes a flag and a condition"),
        (waits("waits(b, true)"), "17:30: a flag is an integer in an object, not a truth value"),
        (
            waits("waits(r.bell.up, uint32(old r.lamp.level) == 0)"),
            "17:48: this is about a moment during the call, not before it",
        ),
    ];
    let mut wrong = vec![];
    for (text, message) in cases {
        let error = error_in(&package, &text);
        if !error.as_ref().is_some_and(|e| e.ends_with(message)) {
            wrong.push((text.lines().last().unwrap().to_string(), error));
        }
    }
    assert_eq!(wrong, []);
    for text in [
        room("", ""),
        waits("b or waits(r.bell.up, uint32(r.lamp.level) != 0)"),
        waits("nobody_waits(r.bell.up, true) and b"),
    ] {
        assert_eq!(error_in(&package, &text), None, "{text}");
    }
}

#[test]
fn shared_objects_read_as_english() {
    let text = ring(
        "reader changes first",
        "reader changes first where uint32(first) >= uint32(old first)",
    ) + "contract fixed.full(r: Ring&, p: const uint8_t*, n: uint32)
          by writer, reader
          changes r
          requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
          requires writable(p, n) and holds(r.data[r.end .. r.end + n])
          requires memory(p, n) == r.data[r.end .. r.end + n]
          leaves r.end == old r.end + 1";
    let items = parse(&text, START).unwrap();
    let definitions = Definitions::new(&items).unwrap();
    let [Item::Type(t), Item::Contract(c)] = &items[..] else { unreachable!() };
    let mut said = english::a_type(t, &[], &definitions).contract;
    said.extend(english::contract(c, &[], &definitions).contract);
    assert_eq!(
        said,
        [
            "Several tasks may use a `Ring` at the same time, but only one as each of these: `writer` and `reader`.",
            "`data` stands for all bytes that will ever pass through it. Only proofs know them.",
            "`start` is a count that never wraps around and only moves forward. The code keeps `uint32(first)`, the rest after dividing it by `2 * uint32(size)`.",
            "`end` is a count that never wraps around and only moves forward. The code keeps `uint32(next)`, the rest after dividing it by `2 * uint32(size)`.",
            "While it is in use, the `uint32(size)` bytes at `bytes` exist and hold the bytes of `data` from `start` up to but not including `end`: byte `i` of the stream is at `i` modulo `uint32(size)`.",
            "The task `reader` may change `first`, and only so that `uint32(first)` is at least `uint32(old first)`.",
            "The task `writer` may change `next`.",
            "While it is in use, nobody changes anything else in it.",
            "The tasks `writer` and `reader` may call it, also at the same time.",
            "Whoever calls it must make sure that the byte at `p` is no part of `r` and the byte at `p` is byte `r.end` of `r.data`.",
            "Whoever calls it must make sure that the `n` bytes at `p` exist but may never have been written and the bytes of `r.data` from `r.end` up to but not including `r.end + n` are at their places in its ring.",
            "Whoever calls it must make sure that the `n` bytes at `p` are the bytes of `r.data` from `r.end` up to but not including `r.end + n`.",
            "It may change `r`, and nothing else.",
            "Always, once it is done, `r.end` equals `old r.end + 1`.",
        ]
    );
    // The fixed form says the same.
    for item in &items {
        let form = english::canonical(item);
        let again = parse(&form, START).unwrap();
        assert_eq!(english::canonical(&again[0]), form);
        assert!(form.contains("writer"), "{form}");
    }
}
