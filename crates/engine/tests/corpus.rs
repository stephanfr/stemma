//! Every broken program is refuted for the right reason, and every corrected
//! twin is proved. Z3 and cvc5 both have to agree.

use std::time::Duration;

use stemma_core::ast::Package;
use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, What, check};
use stemma_solver::Limits;

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/engine.core")).unwrap()
}

fn report(package: &Package, instance: &str, options: &Options) -> Report {
    let program = package.programs.iter().find(|p| p.instance == instance);
    check(package, program.unwrap_or_else(|| panic!("no {instance}")), &Contracts::new(), options)
}

fn both_solvers() -> Options {
    Options { cross_check: true, ..Options::default() }
}

#[test]
fn broken_programs_are_refuted() {
    let package = package();
    let check = |c: &str| What::Check(c.into());
    let expected = [
        ("broken.average", check("overflow"), 1),
        ("broken.guard", check("index"), 2),
        ("broken.merge", check("division"), 3),
        ("broken.switch", check("missing-case"), 3),
        ("broken.inline", check("division"), 1),
        ("broken.catch", What::Raises("bad.sign".into()), 3),
        ("broken.havoc", check("result"), 2),
        ("broken.record", check("result"), 2),
        ("broken.euclid", check("result"), 1),
    ];
    let broken = package.programs.iter().filter(|p| p.instance.starts_with("broken."));
    assert_eq!(broken.count(), expected.len(), "every broken program is listed here");
    for (instance, what, source) in expected {
        let report = report(&package, instance, &both_solvers());
        assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
        let refuted = report.findings.iter().filter(|f| matches!(f.outcome, Outcome::Refuted(_)));
        let found: Vec<_> = refuted.map(|f| (f.what.clone(), f.source)).collect();
        assert_eq!(found, [(what, source)], "{instance}");
    }
}

#[test]
fn corrected_twins_are_proved() {
    let package = package();
    for p in package.programs.iter().filter(|p| p.instance.starts_with("broken.")) {
        let twin = p.instance.replace("broken.", "fixed.");
        let report = report(&package, &twin, &both_solvers());
        assert_eq!(report.verdict, Verdict::Proved, "{report:?}");
        assert!(!report.findings.is_empty(), "{twin} proves nothing");
    }
}

#[test]
fn what_is_not_understood_is_never_proved() {
    let package = package();
    for (instance, reason) in [
        ("unsupported.gap", "other.construct"),
        ("unsupported.external", "other.whole"),
        ("unsupported.recursive", "recursive"),
        ("unsupported.loop", "loop"),
        ("unsupported.contradiction", "assumptions"),
    ] {
        let report = report(&package, instance, &Options::default());
        assert!(!matches!(report.verdict, Verdict::Proved | Verdict::Refuted), "{report:?}");
        let said = report.unsupported.expect("a reason").reason;
        assert!(said.contains(reason), "{instance}: {said}");
    }
}

#[test]
fn limits_give_unknown_or_unsupported() {
    let package = package();
    let shallow = Options { depth: 0, ..Options::default() };
    assert_eq!(report(&package, "fixed.inline", &shallow).verdict, Verdict::Unsupported);
    let small = Options { statements: 2, ..Options::default() };
    assert_eq!(report(&package, "fixed.inline", &small).verdict, Verdict::Unsupported);

    let limits = Limits { time: Duration::from_millis(1), ..Limits::default() };
    // This function has no contract, and no time.
    let brief = Options { alone: Duration::ZERO, ..Options::default() };
    assert_ne!(report(&package, "fixed.inline", &brief).verdict, Verdict::Proved);

    let hurried = Options { limits, ..Options::default() };
    let report = report(&package, "hard.factor", &hurried);
    assert_eq!(report.verdict, Verdict::Unknown, "{report:?}");
}
