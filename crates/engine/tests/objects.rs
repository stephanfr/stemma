//! Objects that functions are given, change and make. Every broken program is
//! refuted for the right reason, and every corrected twin is proved.

use stemma_core::ast::Package;
use stemma_engine::contract::{examine, samples};
use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, What, check};
use stemma_spec::set::Set;
use stemma_spec::{chapter, syntax::Item};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/objects.core")).unwrap()
}

fn set_of(package: &Package, keep: impl Fn(&Item) -> bool) -> Set<()> {
    let parts = chapter::read(include_str!("../../../tests/core/objects.md")).unwrap();
    let items = chapter::items(&parts).filter(|item| keep(item));
    let items: Vec<_> = items.map(|item| ((), item.clone())).collect();
    let set = Set::new(&items, package).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    assert!(set.unknown.is_empty() && set.untranslated.is_empty(), "{set:?}");
    set
}

fn set(package: &Package) -> Set<()> {
    set_of(package, |_| true)
}

fn options() -> Options {
    Options { cross_check: true, ..Options::default() }
}

fn report(package: &Package, set: &Set<()>, instance: &str) -> Report {
    let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
    check(package, program, &Contracts::of(set), &options())
}

fn refuted(report: &Report) -> Vec<What> {
    let refuted = report.findings.iter().filter(|f| matches!(f.outcome, Outcome::Refuted(_)));
    refuted.map(|f| f.what.clone()).collect()
}

#[test]
fn broken_programs_are_refuted() {
    let package = package();
    let set = set(&package);
    let check = |c: &str| What::Check(c.into());
    let callee = || "fixed.always".to_string();
    let expected = [
        // Its two objects may be the same one, or overlap.
        ("broken.changes", vec![What::Case(0), What::Kept(0), What::Changes]),
        ("broken.leaves", vec![What::Case(0)]),
        ("broken.always", vec![What::Kept(0)]),
        ("broken.valid", vec![check("order")]),
        ("broken.alias", vec![What::Case(0)]),
        ("broken.apart", vec![check("order")]),
        ("broken.separate", vec![What::Case(0)]),
        ("broken.together", vec![What::Requires { callee: "fixed.separate".into(), condition: 0 }]),
        ("broken.plus", vec![What::Case(0)]),
        ("broken.copy", vec![What::Case(0)]),
        ("broken.fill", vec![What::Case(0)]),
        ("broken.makes", vec![What::Kept(0)]),
        ("broken.places", vec![What::Kept(0)]),
        ("broken.object", vec![What::Object { callee: callee(), param: 0 }]),
        ("broken.rule", vec![What::Rule { callee: callee(), rule: 0 }]),
        ("broken.after", vec![check("order")]),
        ("broken.view", vec![check("bounds"), check("written")]),
        // The bytes of a constant, read in the wrong order.
        ("broken.table", vec![check("order")]),
    ];
    let broken = package.programs.iter().filter(|p| p.instance.starts_with("broken."));
    assert_eq!(broken.count(), expected.len(), "every broken program is listed here");
    let mut wrong = vec![];
    for (instance, what) in expected {
        let report = report(&package, &set, instance);
        if report.verdict != Verdict::Refuted || refuted(&report) != what {
            wrong.push(report);
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn corrected_twins_are_proved() {
    let package = package();
    let set = set(&package);
    let mut wrong = vec![];
    for program in package.programs.iter().filter(|p| p.instance.starts_with("fixed.")) {
        let report = report(&package, &set, &program.instance);
        if report.verdict != Verdict::Proved || report.findings.is_empty() {
            wrong.push(report);
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// What is proved without a contract holds for valid arguments only, and says so.
#[test]
fn reports_say_when_arguments_have_to_be_valid() {
    let package = package();
    let set = set(&package);
    assert!(report(&package, &set, "fixed.valid").for_valid);
    assert!(report(&package, &set, "fixed.view").for_valid);
    assert!(!report(&package, &set, "fixed.alias").for_valid);
}

/// Without the rule of its type, what relied on it is refuted.
#[test]
fn type_rules_are_what_makes_it_true() {
    let package = package();
    let set = set_of(&package, |item| !matches!(item, Item::Type(_)));
    let valid = report(&package, &set, "fixed.valid");
    assert_eq!(refuted(&valid), [What::Check("order".into())]);
    // Nothing says where its pointer leads.
    let view = report(&package, &set, "fixed.view");
    assert_eq!(view.verdict, Verdict::Unsupported, "{view:?}");
    assert!(view.unsupported.expect("a reason").reason.contains("`always`"));
}

#[test]
fn contracts_about_objects_are_examined() {
    let package = package();
    let set = set(&package);
    for (_, c) in set.contracts.iter().filter(|(_, c)| c.instance.starts_with("fixed.")) {
        let problems = examine(&package, c, &options());
        assert!(problems.iter().all(|p| !p.what.is_error()), "{}: {problems:?}", c.instance);
        assert!(!samples(&package, c, &options()).is_empty(), "{} has no example", c.instance);
    }
}
