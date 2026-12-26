//! Handwritten packages: what is accepted, what is rejected, and why.

use stemma_core::ast::*;
use stemma_core::{Op, core_hash, decode, encode, print, read_binary, read_text};

const SAMPLE: &str = include_str!("../../../tests/core/sample.core");

fn sample() -> Package {
    read_text(SAMPLE).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn sample_survives_both_forms() {
    let package = sample();
    let text = print(&package);
    assert_eq!(read_text(&text).unwrap(), package);
    assert_eq!(read_binary(&encode(&package)).unwrap(), package);
    // Printing is stable.
    assert_eq!(print(&read_text(&text).unwrap()), text);
}

/// The sample promises to use everything, so that the comparison with the
/// C++ writer covers everything.
#[test]
fn sample_uses_every_construct() {
    let package = sample();
    let (mut ops, mut kinds) = (Vec::new(), std::collections::HashSet::new());
    fn walk(e: &Expr, ops: &mut Vec<Op>, kinds: &mut std::collections::HashSet<String>) {
        kinds.insert(format!("expr {:?}", std::mem::discriminant(e)));
        if let Expr::Op { op, .. } = e {
            ops.push(*op);
        }
        e.children().into_iter().for_each(|e| walk(e, ops, kinds));
    }
    for block in package.programs.iter().flat_map(|p| &p.blocks) {
        for s in &block.statements {
            kinds.insert(format!("statement {:?}", std::mem::discriminant(&s.kind)));
            s.kind.exprs().into_iter().for_each(|e| walk(e, &mut ops, &mut kinds));
        }
        kinds.insert(format!("ending {:?}", std::mem::discriminant(&block.ending.kind)));
        block.ending.kind.expr().into_iter().for_each(|e| walk(e, &mut ops, &mut kinds));
    }
    for op in Op::ALL {
        assert!(ops.contains(op), "the sample does not use `{}`", op.text());
    }
    let count = |prefix: &str| kinds.iter().filter(|k| k.starts_with(prefix)).count();
    assert_eq!((count("statement"), count("ending"), count("expr")), (16, 6, 15));
}

/// Changes one place in the sample and returns the error.
fn broken(from: &str, to: &str) -> String {
    assert_eq!(SAMPLE.matches(from).count(), 1, "{from:?} must occur once");
    match read_text(&SAMPLE.replace(from, to)) {
        Ok(_) => panic!("accepted {to:?} in place of {from:?}"),
        Err(e) => e.to_string(),
    }
}

#[test]
fn invalid_packages_are_rejected() {
    // Each case is the corrected sample with one thing broken.
    for (from, to, message) in [
        // Versions and header
        ("core 1", "core 2", "version 2 is not supported"),
        ("pointer 64", "pointer 63", "pointer width"),
        ("\"note\" =", "\"std\" =", "appears twice"),
        // References
        ("check cpp.unreachable \"", "check cpp.other \"", "not declared"),
        ("free \"x.addr\"  @1", "free \"x.addr\"  @3", "no source location @3"),
        ("free \"x.addr\"  @1", "free \"x.addr\"  @0", "no source location @0"),
        // What a parameter refers to
        ("n: bv64\n", "n: bv64 to bv8\n", "is no pointer"),
        ("to rec Pair", "to rec Pear", "Pear"),
        ("to rec Pair", "to int", "without a size"),
        ("to rec Pair", "to bv12", "without a size"),
        ("to rec Pair", "to rec \"demo::Box<int>\"", "without a size"),
        ("to rec Pair", "to result rec Pair", "two results"),
        ("to place bv32", "to result bv32", "two places for its result"),
        ("e: ptr,", "e: ptr to bv8,", "only parameters"),
        ("    gap 1  @1", "    gap 3  @1", "no gap 3"),
        ("    gap 1  @1", "    gap 2  @1", "another program"),
        ("r := new Node", "r := new Pair", "not an object"),
        ("pair: rec Pair\n", "pair: rec Nope\n", "no record"),
        ("goto head  @1\n\n  block head", "goto nope  @1\n\n  block head", "no block"),
        ("global(table)", "global(nope)", "no global"),
        ("call \"_Z4nonev\"()", "call \"nope\"()", "neither a program nor a declaration"),
        ("symbol \"c:@F@other\" ()", "symbol \"c:@S@Pair\" ()", "no function symbol"),
        ("raised_kind() == \"cpp.exception\"", "raised_kind() == \"no\"", "nothing"),
        // Owners
        ("\"first\" in \"c:@S@Pair\"", "\"first\"", "not a type symbol"),
        ("\"first\" in \"c:@S@Pair\"", "\"first\" in \"c:@F@all\"", "not a type symbol"),
        ("\"while\" in \"c:@F@all\"", "\"while\" in \"c:@F@nope\"", "not a function symbol"),
        ("global \"table\"", "global \"table\" in \"c:@F@all\"", "only loops and fields"),
        // Types
        ("x := bvadd(a, 1:bv32)", "x := bvadd(a, 1:bv64)", "not bv32"),
        ("havoc i", "havoc a", "cannot be assigned"),
        ("return x  @2", "return p  @2", "not bv32"),
        ("ult(x, 10:bv32)", "uint(x)", "not bool"),
        ("4294967295:bv32", "4294967296:bv32", "does not fit"),
        ("trunc<8>(", "trunc<64>(", "cannot go from"),
        ("extract<55, 0>", "extract<64, 0>", "bits 64"),
        ("mem_slice<0, 4>", "mem_slice<5, 4>", "not in mem8"),
        ("n := ptr_to_mem(mem_to_ptr(m))", "y := m == m", "cannot be compared"),
        ("{ first: a, second: p }", "{ second: p, first: a }", "in order"),
        ("call \"_Z5otheri\"(x)  @1", "call \"_Z5otheri\"()  @1", "takes 1 arguments"),
        ("alloc 16:bv64, 8,", "alloc 16:bv64, 6,", "power of two"),
        ("load mem16,", "load bool,", "cannot be loaded"),
        ("7: never", "0: never", "appears twice"),
        ("7: never", "4294967296: never", "does not fit"),
        // Atomic operations
        ("atomic load acquire", "atomic load release", "cannot have this order"),
        ("atomic store release", "atomic store acquire", "cannot have this order"),
        ("else acquire", "else release", "cannot have this order"),
        ("else acquire ", "", "cannot have this order"),
        ("atomic or seq_cst", "atomic or seq_cst else relaxed", "cannot have this order"),
        ("x := atomic load acquire", "atomic load acquire", "is not assigned"),
        ("atomic store release", "x := atomic store release", "gives no value"),
        ("atomic exchange acq_rel bv32, p, a", "atomic exchange acq_rel bv32, p", "expected `,`"),
        ("atomic exchange acq_rel bv32, p, a", "atomic exchange acq_rel bv32, p, n", "not bv32"),
        ("atomic add relaxed bv32", "atomic add relaxed ptr", "cannot be used by an atomic"),
        ("atomic load acquire bv32", "atomic load acquire bool", "cannot be used by an atomic"),
        ("atomic or seq_cst", "atomic nand seq_cst", "expected `load`"),
        // Exits
        (
            "bv32\n  raises  cpp.exception(int), rust.panic",
            "bv32\n  raises  rust.panic",
            "declare that it raises",
        ),
        (
            "(bv32) returns bv32 raises cpp.exception(int)",
            "(bv32) returns bv32 raises cpp.exception(bool)",
            "two different payload",
        ),
        // Control flow
        ("block head loop \"c:@F@all/0\":", "block head:", "not marked"),
        ("block done:", "block done loop \"l\":", "starts no loop"),
        ("goto head  @1\n\n  block done", "goto entry  @1\n\n  block done", "entry block"),
        ("7: never, ", "", "never be reached"),
        // Assignment
        ("    havoc i  @1\n", "", "\"i\" may be read before"),
        (
            "raise \"rust.panic\", {}",
            "raise \"cpp.exception\", raised_value(\"cpp.exception\")",
            "no exceptional exit",
        ),
        // Tables
        ("constant \"00ff107f\"", "constant \"00ff10\"", "size 4 but 3 bytes"),
        ("second: ptr offset 8", "second: ptr", "exactly when there is a layout"),
        ("second: ptr offset 8", "second: ptr offset 17", "outside its record"),
        ("items: seq<int>", "items: seq<rec \"demo::Box<int>\">", "contains itself"),
        ("4:3-4:20", "4:3-4:2", "ends before"),
        ("4:3-4:20", "0:3-4:20", "counted from 1"),
        // Syntax
        ("i < 1 || i <= 2", "i < 1 < 2", "cannot be chained"),
        ("source 2 ", "source 3 ", "numbered in order"),
        ("live(p)  reason", "alive(p)  reason", "no operation"),
        ("reason abi", "reason because", "expected `type-range`"),
    ] {
        let error = broken(from, to);
        assert!(error.contains(message), "{from:?} -> {to:?}: {error}");
    }
}

#[test]
fn a_loop_with_two_entries_is_rejected() {
    // The entry block can now jump past the loop head.
    let error = broken(
        "goto head  @1\n\n  block head",
        "if ule(a, a) then head else body  @1\n\n  block head",
    );
    assert!(error.contains("second entry"), "{error}");
}

#[test]
fn a_local_must_be_assigned_on_every_path() {
    let one_path = "x := bvadd(x, 1:bv32)  @1";
    assert_eq!(SAMPLE.matches(one_path).count(), 1);
    // `late` is only assigned inside the loop, but read after it.
    let text = SAMPLE
        .replace("locals  x: bv32 as \"x\"", "locals  late: bv32, x: bv32 as \"x\"")
        .replace(one_path, &format!("{one_path}\n    late := x  @1"));
    read_text(&text).unwrap();
    let error = read_text(&text.replace("return x  @2", "return late  @2")).unwrap_err();
    assert!(error.to_string().contains("\"late\" may be read before"), "{error}");
    // The target of a call is not assigned when the call raises.
    let text = SAMPLE
        .replace("locals  x: bv32 as \"x\"", "locals  late: bv32, x: bv32 as \"x\"")
        .replace("x := call \"_Z5otheri\"(x) raises", "late := call \"_Z5otheri\"(x) raises")
        .replace("x := call indirect (ptr_add(p, 8:bv64))() raises to handler", "havoc x");
    read_text(&text).unwrap();
    let handler = "    if raised_kind()";
    let error = read_text(&text.replace(handler, &format!("    x := late  @1\n{handler}")));
    assert!(error.unwrap_err().to_string().contains("\"late\" may be read before"));
}

#[test]
fn unknown_and_misplaced_data_is_rejected() {
    let bytes = encode(&sample());
    // Field 15 does not exist. The decoder alone would skip it.
    let extra = [&bytes[..], &[0x78, 0x01]].concat();
    assert!(decode(&extra).unwrap_err().to_string().contains("does not define"));
    assert!(decode(&bytes[..bytes.len() - 1]).is_err());
    assert!(decode(&[]).unwrap_err().to_string().contains("missing header"));
}

#[test]
fn damaged_binaries_never_crash_the_reader() {
    let bytes = encode(&sample());
    for i in 0..bytes.len() {
        for flip in [0x01, 0x80, 0xff] {
            let mut damaged = bytes.clone();
            damaged[i] ^= flip;
            // Whatever it says, it must return.
            let _ = read_binary(&damaged);
        }
    }
}

#[test]
fn nesting_is_limited_in_both_forms() {
    let with = |value: String| {
        SAMPLE.replace("j := ite(!t, div(i, 2) - mod(i, 3), 0)", &format!("j := {value}"))
    };
    let deep = |n: usize| format!("{}i{}", "ite(t, 0, ".repeat(n), ")".repeat(n));
    let right = |n: usize| format!("{}i{}", "1 + (".repeat(n), ")".repeat(n));
    let left = |n: usize| format!("i{}", " + 1".repeat(n));
    let not = |n: usize| format!("ite({}t, 0, 1)", "!".repeat(n));
    for (allowed, too_deep) in
        [(deep(63), deep(64)), (right(63), right(64)), (left(63), left(64)), (not(62), not(63))]
    {
        let package = read_text(&with(allowed)).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(read_text(&print(&package)).unwrap(), package);
        assert_eq!(read_binary(&encode(&package)).unwrap(), package);
        assert!(read_text(&with(too_deep)).is_err());
    }
    for huge in [deep(100_000), right(100_000), left(100_000), not(100_000)] {
        assert!(read_text(&with(huge)).is_err());
    }
    assert!(read_text(&with("(".repeat(100_000))).is_err());

    // A tree that only the binary form can carry this far.
    let mut package = sample();
    let mut e = Expr::Var("i".into());
    for _ in 0..64 {
        e = Expr::Op { op: Op::Add, index: vec![], args: vec![Expr::Int(1.into()), e] };
    }
    package.programs[1].blocks[0].statements[10].kind =
        StatementKind::Assign { target: "j".into(), value: e };
    assert!(read_binary(&encode(&package)).is_err());
}

fn hash_of(text: &str) -> Hash {
    let package = read_text(text).unwrap_or_else(|e| panic!("{e}"));
    core_hash(&package, &package.programs[0])
}

#[test]
fn hash_ignores_names_places_and_order() {
    let original = hash_of(SAMPLE);
    for (from, to) in [
        // Locations, source names and explanations
        ("free \"x.addr\"  @1", "free \"x.addr\"  @2"),
        ("a: bv32 as \"a\"", "a: bv32 as \"b\""),
        ("4:3-4:20", "40:3-40:20"),
        ("\"Inline assembly\"", "\"Assembly\""),
        // Unused locals, and block names
        ("i: int, m: mem16", "i: int, unused: int, m: mem16"),
        ("0: zero, 7: never, else: finish }", "0: zero, 7: never, else: last }"),
    ] {
        let mut text = SAMPLE.replace(from, to);
        if to.contains("last") {
            text = text.replace("block finish", "block last");
        }
        assert_ne!(text, SAMPLE);
        assert_eq!(hash_of(&text), original, "{to}");
    }
    // The order in which blocks are listed
    let (never, finish) = (
        "  block never:\n    unreachable check cpp.unreachable  @1\n\n",
        "  block finish:\n    return x  @2\n\n",
    );
    let swapped = SAMPLE.replace(&format!("{never}{finish}"), &format!("{finish}{never}"));
    assert_ne!(swapped, SAMPLE);
    assert_eq!(hash_of(&swapped), original);
    // The names of variables
    let mut package = sample();
    let renamed = print(&package).replace("\"x.addr\"", "slot");
    package = read_text(&renamed).unwrap();
    assert_eq!(core_hash(&package, &package.programs[0]), original);
}

#[test]
fn hash_notices_every_change_of_meaning() {
    let original = hash_of(SAMPLE);
    for (from, to) in [
        ("ult(x, 10:bv32)", "ule(x, 10:bv32)"),
        ("ult(x, 10:bv32)", "ult(x, 11:bv32)"),
        ("0: zero, 7: never", "7: zero, 0: never"),
        ("live(p)  reason allocation", "live(p)  reason abi"),
        ("gap 1 cpp.inline-asm", "gap 1 cpp.volatile"),
        ("view    safety", "view    contract"),
        ("block head loop \"c:@F@all/0\"", "block head loop \"c:@F@all/1\""),
        ("store bv32, \"x.addr\", x", "store bv32, p, x"),
        ("atomic load acquire", "atomic load seq_cst"),
        ("atomic or seq_cst", "atomic add seq_cst"),
        ("else acquire", "else relaxed"),
    ] {
        assert_eq!(SAMPLE.matches(from).count(), 1, "{from}");
        assert_ne!(hash_of(&SAMPLE.replace(from, to)), original, "{to}");
    }
    // A callee that now belongs to another function
    let text =
        SAMPLE.replace("\"_Z4nonev\" symbol \"c:@F@other\"", "\"_Z4nonev\" symbol \"c:@F@all\"");
    assert_ne!(hash_of(&text), original);
}
