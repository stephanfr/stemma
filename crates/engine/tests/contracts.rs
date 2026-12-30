//! Functions against their contracts, and contracts by themselves. Z3 and cvc5
//! both have to agree.

use std::time::Instant;

use stemma_core::ast::Package;
use stemma_engine::contract::{Fault, examine, samples};
use stemma_engine::value::Value;
use stemma_engine::{Contracts, Free, Options, Outcome, Report, Verdict, What, check};
use stemma_spec::checked::Contract;
use stemma_spec::resolve::{Definitions, contract};
use stemma_spec::syntax::Item;
use stemma_spec::{Place, chapter, parse};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/contracts.core")).unwrap()
}

fn resolved(items: &[Item], package: &Package) -> Vec<Contract> {
    let definitions = Definitions::new(items).unwrap();
    let contracts = items.iter().filter_map(|item| match item {
        Item::Contract(c) => Some(contract(c, &definitions, package).unwrap()),
        Item::Define(_) | Item::Loop(_) | Item::Type(_) | Item::Requirement(_) => None,
    });
    contracts.flatten().collect()
}

fn chapter(package: &Package) -> Vec<Contract> {
    let parts = chapter::read(include_str!("../../../tests/core/contracts.md")).unwrap();
    resolved(&chapter::items(&parts).cloned().collect::<Vec<_>>(), package)
}

fn options() -> Options {
    Options { cross_check: true, ..Options::default() }
}

fn report(package: &Package, contracts: &[Contract], instance: &str) -> Report {
    let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
    let contracts: Contracts = contracts.iter().map(|c| (c.instance.as_str(), c)).collect();
    check(package, program, &contracts, &options())
}

#[test]
fn broken_functions_are_refuted() {
    let package = package();
    let contracts = chapter(&package);
    let expected = [
        ("broken.both", What::Case(0)),
        ("broken.careful", What::Requires { callee: "doubled".into(), condition: 0 }),
        ("broken.days_left", What::Raises("python.ValueError".into())),
        ("broken.quiet", What::Case(0)),
        ("broken.count_down", What::Case(0)),
        ("broken.digit", What::Check("digit".into())),
        ("broken.same", What::Case(0)),
    ];
    let broken = package.programs.iter().filter(|p| p.instance.starts_with("broken."));
    assert_eq!(broken.count(), expected.len(), "every broken program is listed here");
    for (instance, what) in expected {
        let report = report(&package, &contracts, instance);
        assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
        let refuted = report.findings.iter().filter(|f| matches!(f.outcome, Outcome::Refuted(_)));
        let found: Vec<_> = refuted.map(|f| f.what.clone()).collect();
        assert_eq!(found, [what], "{instance}");
    }
}

#[test]
fn corrected_twins_are_proved() {
    let package = package();
    let contracts = chapter(&package);
    for p in package.programs.iter().filter(|p| !p.instance.starts_with("broken.")) {
        let report = report(&package, &contracts, &p.instance);
        assert_eq!(report.verdict, Verdict::Proved, "{report:?}");
        assert!(!report.findings.is_empty(), "{} proves nothing", p.instance);
    }
}

#[test]
fn a_contract_replaces_the_code() {
    let package = package();
    let contracts = chapter(&package);
    let both = report(&package, &contracts, "broken.both");
    assert_eq!(both.relies_on, ["ring.before"]);
    let refuted = both.findings.iter().find_map(|f| match &f.outcome {
        Outcome::Refuted(c) => Some(c.clone()),
        _ => None,
    });
    // It shows the results that the contract left open.
    let open = (Free::Result("ring.before".into()), Value::Bool(true));
    assert_eq!(refuted.unwrap().choices, [open.clone(), open]);
    // Without the contract of the callee, its code is used, and happens to do
    // the same here.
    let own: Vec<Contract> =
        contracts.into_iter().filter(|c| c.instance == "broken.both").collect();
    let alone = report(&package, &own, "broken.both");
    assert_eq!((alone.verdict, alone.relies_on), (Verdict::Refuted, vec![]));
}

#[test]
fn an_assumed_contract_proves_nothing() {
    let package = package();
    let start = Place { line: 1, column: 1 };
    let text = "contract broken.same(p: Pair) returns p assumed because \"a test\"";
    let assumed = resolved(&parse(text, start).unwrap(), &package);
    let report = report(&package, &assumed, "broken.same");
    assert_eq!(report.verdict, Verdict::Assumed);
    assert!(report.findings.is_empty());
}

fn faults(text: &str) -> Vec<Fault> {
    let package = package();
    let items = parse(text, Place { line: 1, column: 1 }).unwrap();
    let contracts = resolved(&items, &package);
    let problems = examine(&package, &contracts[0], &options());
    problems.into_iter().map(|p| p.what).collect()
}

#[test]
fn faults_in_contracts_are_found() {
    let doubled = |body: &str| faults(&format!("contract doubled(n: uint32) {body}"));
    assert_eq!(doubled("when n < 5: returns 0 when n > 5: returns 1"), [Fault::NotExhaustive]);
    assert_eq!(doubled("when n <= 5: returns 0 when n >= 5: returns 1"), [Fault::Overlap(0, 1)]);
    assert_eq!(doubled("requires n < 0 returns 0"), [Fault::Impossible]);
    assert_eq!(doubled("requires n > 5 requires n < 6 returns 0"), [Fault::Impossible]);
    assert_eq!(doubled("unspecified"), [Fault::Trivial]);
    assert_eq!(
        doubled("when n < 2^32: unspecified otherwise: returns 0"),
        [Fault::Unreachable(1), Fault::Trivial]
    );
    // Corrected.
    assert_eq!(doubled("when n < 5: returns 0 when n >= 5: returns 1"), []);
    // `requires` can make cases exhaustive.
    assert_eq!(doubled("requires n != 5 when n < 5: returns 0 when n > 5: returns 1"), []);
}

#[test]
fn samples_fit_their_case() {
    let package = package();
    let contracts = chapter(&package);
    let before = contracts.iter().find(|c| c.instance == "ring.before").unwrap();
    let samples = samples(&package, before, &options());
    let cases: Vec<usize> = samples.iter().map(|s| s.case).collect();
    assert_eq!(cases, [0, 0, 1, 1]);
    assert!(samples.iter().all(|s| s.result.is_none() == (s.case == 0)));
    // One that only the solver finds.
    let start = Place { line: 1, column: 1 };
    let text = "contract doubled(n: uint32) \
                when 3 * n == 370370367: returns 7 otherwise: unspecified";
    let hard = resolved(&parse(text, start).unwrap(), &package);
    let found = stemma_engine::contract::samples(&package, &hard[0], &options());
    let first = found.iter().find(|s| s.case == 0).unwrap();
    assert_eq!(first.inputs, [Value::bv(32, 123456789u32)]);
    assert_eq!(first.result, Some(Ok(Value::bv(32, 7u8))));
}

/// Without time, nothing is proved, and nothing is called wrong either.
#[test]
fn what_is_open_when_the_time_is_up_is_unknown() {
    let package = package();
    let contracts = chapter(&package);
    let contracts: Contracts = contracts.iter().map(|c| (c.instance.as_str(), c)).collect();
    let mut options = options();
    options.limits.until = Some(Instant::now());
    for instance in ["broken.both", "fixed.both"] {
        let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
        let report = check(&package, program, &contracts, &options);
        assert_eq!(report.verdict, Verdict::Unknown, "{report:?}");
    }
}
