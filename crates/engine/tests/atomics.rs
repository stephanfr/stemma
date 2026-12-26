//! Atomic operations, and what other tasks may do meanwhile. Z3 and cvc5 both
//! have to agree.

use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, check};
use stemma_spec::chapter;
use stemma_spec::set::Set;

/// The reports on the functions whose name starts like this. As on the command
/// line, those without a contract are checked for valid arguments.
fn reports(start: &str) -> Vec<Report> {
    let package = stemma_core::read_text(include_str!("../../../tests/core/atomics.core")).unwrap();
    let parts = chapter::read(include_str!("../../../tests/core/atomics.md")).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|item| ((), item.clone())).collect();
    let set = Set::new(&items, &package).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    let contracts = Contracts::of(&set);
    let options = Options { cross_check: true, ..Options::default() };
    let programs = package.programs.iter().filter(|p| p.instance.starts_with(start));
    programs.map(|p| check(&package, p, &contracts, &options)).collect()
}

#[test]
fn broken_functions_are_refuted() {
    let reports = reports("broken.");
    assert_eq!(reports.len(), 5);
    for report in reports {
        assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
    }
}

#[test]
fn corrected_twins_are_proved() {
    let reports = reports("fixed.");
    assert_eq!(reports.len(), 7);
    for report in reports {
        assert_eq!(report.verdict, Verdict::Proved, "{report:?}");
    }
}

/// Whether these are right depends on what the other tasks do, which nothing
/// says yet.
#[test]
fn what_others_do_is_not_known() {
    let reports = reports("open.");
    assert_eq!(reports.len(), 5);
    for report in reports {
        // For a loop that waits, somebody has to say what stays true.
        let expected = match &*report.instance {
            "open.loop" => Verdict::Unsupported,
            _ => Verdict::Unknown,
        };
        assert_eq!(report.verdict, expected, "{report:?}");
        let refuted = report.findings.iter().any(|f| matches!(f.outcome, Outcome::Refuted(_)));
        assert!(!refuted, "{report:?}");
    }
}

#[test]
fn weaker_orders_are_unsupported() {
    let reports = reports("unsupported.");
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].verdict, Verdict::Unsupported, "{:?}", reports[0]);
}
