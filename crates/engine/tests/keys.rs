//! The key of a proof changes with everything that can change the answer, and
//! with nothing that people change all the time.

use stemma_core::ast::*;
use stemma_engine::{Contracts, Options, key};
use stemma_spec::set::Set;
use stemma_spec::{Place, chapter, parse};

const CODE: &str = include_str!("../../../tests/core/contracts.core");
const CHAPTER: &str = include_str!("../../../tests/core/contracts.md");

fn key_of(code: &str, chapter: &str, instance: &str, options: &Options) -> Hash {
    let package = stemma_core::read_text(code).unwrap();
    let parts = chapter::read(chapter).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|i| ((), i.clone())).collect();
    let set = Set::new(&items, &package).unwrap();
    let contracts = Contracts::of(&set);
    let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
    key::program(&package, program, &contracts, options).0
}

/// Whether each function's key changes.
fn changes(code: &str, chapter: &str, instance: &str) -> bool {
    let options = Options::default();
    assert!(code != CODE || chapter != CHAPTER, "nothing was replaced");
    key_of(code, chapter, instance, &options) != key_of(CODE, CHAPTER, instance, &options)
}

#[test]
fn a_contract_changes_its_function_and_the_callers() {
    let stricter = CHAPTER.replace("requires n <= largest", "requires n < largest");
    assert!(changes(CODE, &stricter, "doubled"));
    assert!(changes(CODE, &stricter, "fixed.careful"));
    assert!(!changes(CODE, &stricter, "ring.before"));
    // `largest` reaches them through a definition.
    let larger = CHAPTER.replace("largest = 100", "largest = 101");
    assert!(changes(CODE, &larger, "doubled"));
    assert!(changes(CODE, &larger, "fixed.careful"));
    assert!(!changes(CODE, &larger, "ring.before"));
    // Without its contract the callee is inlined, which is another question.
    let start = CHAPTER.find("contract doubled").unwrap();
    let end = CHAPTER.find("contract broken.careful").unwrap();
    let without = format!("{}{}", &CHAPTER[..start], &CHAPTER[end..]);
    assert!(changes(CODE, &without, "fixed.careful"));
}

#[test]
fn layout_and_comments_change_nothing() {
    let moved = CHAPTER.replace("contract doubled", "# a remark\n\ncontract doubled");
    let code = CODE.replace("at \"x\" 4:1-4:2", "at \"x\" 40:1-40:2");
    for instance in ["doubled", "fixed.careful", "ring.before"] {
        assert!(!changes(&code, &moved, instance), "{instance}");
    }
}

#[test]
fn the_body_changes_only_who_looks_at_it() {
    let code = CODE.replacen("return bvadd(n, n)", "return bvsub(n, n)", 1);
    assert!(changes(&code, CHAPTER, "doubled"));
    // It relies on the contract, not on the body.
    assert!(!changes(&code, CHAPTER, "fixed.careful"));
}

#[test]
fn types_and_options_count() {
    let code = CODE.replace("record Pair \"shapes.Pair\" {", "record Pair \"forms.Pair\" {");
    let chapter = CHAPTER;
    assert!(changes(&code, chapter, "fixed.same"));
    assert!(!changes(&code, chapter, "doubled"));

    let usual = Options::default();
    let base = key_of(CODE, CHAPTER, "doubled", &usual);
    let crossed = Options { cross_check: true, ..usual.clone() };
    let shallow = Options { depth: 1, ..usual };
    assert_ne!(base, key_of(CODE, CHAPTER, "doubled", &crossed));
    assert_ne!(base, key_of(CODE, CHAPTER, "doubled", &shallow));
}

#[test]
fn a_contract_has_a_key_of_its_own() {
    let package = stemma_core::read_text(CODE).unwrap();
    let key = |text: &str| {
        let items = parse(text, Place { line: 1, column: 1 }).unwrap();
        let items: Vec<_> = items.into_iter().map(|i| ((), i)).collect();
        let set = Set::new(&items, &package).unwrap();
        key::contract(&package, &set.contracts[0].1, &Options::default())
    };
    let one = key("contract doubled(n: uint32)\n  returns uint32(2 * n)");
    assert_eq!(one, key("# why\ncontract doubled(n: uint32) returns uint32(2*n)"));
    assert_ne!(one, key("contract doubled(n: uint32)\n  returns uint32(3 * n)"));
}

#[test]
fn what_a_loop_keeps_changes_only_its_function() {
    let code = include_str!("../../../tests/core/loops.core");
    let chapter = include_str!("../../../tests/core/loops.md");
    let options = Options::default();
    let key = |text: &str, instance: &str| key_of(code, text, instance, &options);
    let at = chapter.find("loop 1 of fixed.total").unwrap();
    let (before, after) = chapter.split_at(at);
    let changed = format!("{before}{}", after.replacen("keeps", "keeps 1 == 1\n  keeps", 1));
    assert_ne!(key(chapter, "fixed.total"), key(&changed, "fixed.total"));
    // It relies on the contract of the other, and nobody else sees its loops.
    assert_eq!(key(chapter, "fixed.passes"), key(&changed, "fixed.passes"));
    assert_eq!(key(chapter, "broken.total"), key(&changed, "broken.total"));
    let remark = format!("{before}{}", after.replacen("keeps", "# a remark\n  keeps", 1));
    assert_eq!(key(chapter, "fixed.total"), key(&remark, "fixed.total"));
}

#[test]
fn a_rule_changes_whoever_has_to_do_with_the_type() {
    let code = include_str!("../../../tests/core/objects.core");
    let chapter = include_str!("../../../tests/core/objects.md");
    let rule = "always uint32(low) <= uint32(high)";
    let stricter = chapter.replace(rule, "always uint32(low) < uint32(high)");
    let remark = chapter.replace(rule, "# a remark\n  always uint32(low)<=uint32(high)");
    let without = chapter.replace(&format!("type Range\n  {rule}\n"), "");
    let usual = Options::default();
    let changes = |other: &str, instance: &str| {
        assert_ne!(other, chapter, "nothing was replaced");
        key_of(code, other, instance, &usual) != key_of(code, chapter, instance, &usual)
    };
    // By a contract, without one, for a result, and in a call.
    for instance in ["fixed.always", "fixed.valid", "fixed.places", "fixed.rule"] {
        assert!(changes(&stricter, instance), "{instance}");
        assert!(changes(&without, instance), "{instance}");
        assert!(!changes(&remark, instance), "{instance}");
    }
    for instance in ["fixed.leaves", "fixed.view", "fixed.plus"] {
        assert!(!changes(&stricter, instance), "{instance}");
        assert!(!changes(&without, instance), "{instance}");
    }
}

/// Without a contract, what makes the arguments valid is part of the question.
#[test]
fn what_a_reference_refers_to_counts() {
    let code = include_str!("../../../tests/core/objects.core");
    let chapter = include_str!("../../../tests/core/objects.md");
    let options = Options::default();
    let at = code.find("program \"fixed.valid\"").unwrap();
    let (before, after) = code.split_at(at);
    let other = format!("{before}{}", after.replacen("to rec Range", "to rec Loose", 1));
    assert_ne!(other, code);
    let key = |code: &str| key_of(code, chapter, "fixed.valid", &options);
    assert_ne!(key(code), key(&other));
}

#[test]
fn how_several_tasks_use_an_object_counts() {
    let code = include_str!("../../../tests/core/shared.core");
    let chapter = include_str!("../../../tests/core/shared.md");
    let options = Options::default();
    let changes = |from: &str, to: &str, instance: &str| {
        let other = chapter.replace(from, to);
        assert_ne!(other, chapter, "nothing was replaced");
        key_of(code, &other, instance, &options) != key_of(code, chapter, instance, &options)
    };
    let guest = "guest changes state where uint32(state) >= uint32(old state)";
    let any = "guest changes state";
    let end = "  reader changes first\n";
    for (from, to, yes, no) in [
        (guest, any, "fixed.watch", "fixed.take"),
        (end, "  reader changes first\n  reader changes next\n", "fixed.take", "fixed.watch"),
        ("holds data[start .. end]", "holds data[end .. end]", "fixed.full", "fixed.watch"),
    ] {
        assert!(changes(from, to, yes), "{to}");
        assert!(!changes(from, to, no), "{to}");
    }
}

/// A type without any rule is needed too, to know the tasks.
#[test]
fn a_type_with_tasks_is_needed() {
    let package = stemma_core::read_text(include_str!("../../../tests/core/shared.core")).unwrap();
    let parts = chapter::read(include_str!("../../../tests/core/shared.md")).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|i| ((), i.clone())).collect();
    let set = Set::new(&items, &package).unwrap();
    let program = package.programs.iter().find(|p| p.instance == "fixed.watch").unwrap();
    let needed = key::program(&package, program, &Contracts::of(&set), &Options::default()).1;
    assert!(needed.types.contains("Gate"), "{needed:?}");
}
