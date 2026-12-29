//! Objects that several tasks use at the same time. What is proved here has to
//! be proved by both Z3 and cvc5.

use std::sync::Mutex;
use std::thread;

use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, check};
use stemma_spec::chapter;
use stemma_spec::set::Set;

/// The reports on the functions whose name starts like this. Each one has its
/// own thread, since some take a few seconds. The tests take turns: with more
/// threads than processors, questions would run out of time.
fn reports(start: &str, cross_check: bool) -> Vec<Report> {
    static TURN: Mutex<()> = Mutex::new(());
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let package = stemma_core::read_text(include_str!("../../../tests/core/shared.core")).unwrap();
    let parts = chapter::read(include_str!("../../../tests/core/shared.md")).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|item| ((), item.clone())).collect();
    let set = Set::new(&items, &package).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    let options = Options { cross_check, ..Options::default() };
    let programs = package.programs.iter().filter(|p| p.instance.starts_with(start));
    let next = Mutex::new(programs.enumerate());
    let all = Mutex::new(vec![]);
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                loop {
                    let one = next.lock().unwrap().next();
                    let Some((i, p)) = one else { break };
                    let report = check(&package, p, &Contracts::of(&set), &options);
                    all.lock().unwrap().push((i, report));
                }
            });
        }
    });
    let mut all = all.into_inner().unwrap();
    all.sort_by_key(|(i, _)| *i);
    all.into_iter().map(|(_, report)| report).collect()
}

#[test]
fn broken_functions_are_refuted() {
    let reports = reports("broken.", false);
    assert_eq!(reports.len(), 26);
    for report in reports {
        assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
    }
}

#[test]
fn corrected_twins_are_proved() {
    let reports = reports("fixed.", true);
    assert_eq!(reports.len(), 30);
    for report in reports {
        assert_eq!(report.verdict, Verdict::Proved, "{report:?}");
    }
}

/// Whether these are right depends on whether somebody else does something
/// meanwhile.
#[test]
fn what_others_may_do_is_not_an_error() {
    let reports = reports("open.", true);
    assert_eq!(reports.len(), 2);
    for report in reports {
        assert_eq!(report.verdict, Verdict::Unknown, "{report:?}");
        let refuted = report.findings.iter().any(|f| matches!(f.outcome, Outcome::Refuted(_)));
        assert!(!refuted, "{report:?}");
    }
}

#[test]
fn somebody_says_which_task_it_is() {
    for report in reports("unsupported.", false) {
        assert_eq!(report.verdict, Verdict::Unsupported, "{report:?}");
        let reason = report.unsupported.expect("why").reason;
        let expected = match &*report.instance {
            "unsupported.calls" => "a call of fixed.take, which only the task `reader` may call",
            "unsupported.lights" => "a call of fixed.light, which only the task `lighter` may call",
            _ => {
                "an atomic operation on a `Ring`, for which the contract has to say which task \
                 calls the function: `by writer` or `by reader`"
            }
        };
        assert_eq!(reason, expected);
    }
}
