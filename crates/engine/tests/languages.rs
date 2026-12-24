//! Functions from Rust, Python and Go, translated to Core by hand, are checked
//! with nothing in the engine that knows these languages.

use stemma_core::ast::Package;
use stemma_engine::{Contracts, Difference, Options, Outcome, Verdict, What, check, diff};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/languages.core")).unwrap()
}

fn verdict(instance: &str) -> (Verdict, Vec<(What, Vec<String>)>) {
    let package = package();
    let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
    let options = Options { cross_check: true, ..Options::default() };
    let contracts = Contracts::new();
    let report = check(&package, program, &contracts, &options);
    let refuted = report.findings.into_iter().filter_map(|f| match f.outcome {
        Outcome::Refuted(c) => {
            Some((f.what, c.inputs.iter().map(|(_, v)| v.to_string()).collect()))
        }
        _ => None,
    });
    (report.verdict, refuted.collect())
}

#[test]
fn faults_are_found_in_each_language() {
    for (instance, what) in [
        ("broken.rust.average", What::Raises("rust.panic".into())),
        ("broken.python.reminder", What::Raises("python.ValueError".into())),
        ("broken.go.Percent", What::Check("go.result".into())),
    ] {
        let (verdict, refuted) = verdict(instance);
        assert_eq!(verdict, Verdict::Refuted, "{instance}");
        assert_eq!(refuted.len(), 1, "{instance}: {refuted:?}");
        assert_eq!(refuted[0].0, what, "{instance}");
    }
}

#[test]
fn corrected_versions_are_proved() {
    for instance in ["fixed.rust.average", "fixed.python.reminder", "fixed.go.Percent"] {
        assert_eq!(verdict(instance).0, Verdict::Proved, "{instance}");
    }
}

fn compare(old: &str, new: &str) -> Difference {
    let package = package();
    let find = |name: &str| package.programs.iter().find(|p| p.instance == name).unwrap();
    diff((&package, find(old)), (&package, find(new)), &Options::default())
}

#[test]
fn versions_are_compared_by_what_they_do() {
    for same in ["broken.rust.average", "fixed.python.reminder", "days_left", "fixed.go.Percent"] {
        assert!(matches!(compare(same, same), Difference::Equivalent), "{same}");
    }
    // One panics where the other returns; one raises where the other returns 0;
    // one returns another number.
    for name in ["rust.average", "python.reminder", "go.Percent"] {
        let result = compare(&format!("broken.{name}"), &format!("fixed.{name}"));
        assert!(matches!(result, Difference::Differs { .. }), "{result:?}");
    }
    // The other way round, the new version fails a check that the old passes.
    let result = compare("fixed.go.Percent", "broken.go.Percent");
    assert!(matches!(result, Difference::Differs { .. }), "{result:?}");
    // Other types cannot be compared.
    let result = compare("days_left", "fixed.go.Percent");
    assert!(matches!(result, Difference::Unsupported(_)), "{result:?}");
}
