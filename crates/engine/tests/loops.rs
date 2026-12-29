//! Loops and byte memory. Every broken program is refuted for the right reason,
//! and every corrected twin is proved.

use stemma_core::ast::Package;
use stemma_engine::contract::{examine, samples};
use stemma_engine::value::Value;
use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, What, check};
use stemma_spec::set::Set;
use stemma_spec::{Place, chapter, parse};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/loops.core")).unwrap()
}

fn set(package: &Package) -> Set<()> {
    let parts = chapter::read(include_str!("../../../tests/core/loops.md")).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|item| ((), item.clone())).collect();
    let set = Set::new(&items, package).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    assert!(set.unknown.is_empty() && set.untranslated.is_empty(), "{set:?}");
    set
}

fn report(package: &Package, set: &Set<()>, instance: &str) -> Report {
    let program = package.programs.iter().find(|p| p.instance == instance).unwrap();
    let contracts: Contracts =
        set.contracts.iter().map(|(_, c)| (c.instance.as_str(), c)).collect();
    let contracts = contracts.with_loops(set.loops.iter().map(|(_, l)| l));
    let options = Options { cross_check: true, ..Options::default() };
    check(package, program, &contracts, &options)
}

#[test]
fn broken_programs_are_refuted() {
    let package = package();
    let set = set(&package);
    let check = |c: &str| What::Check(c.into());
    let claim = |of: &str, claim, first| What::Claim { id: format!("broken.{of}/0"), claim, first };
    // With nothing there, the pointer may also be null, or point to bytes that
    // were never written.
    let nothing = || vec![check("live"), check("bounds"), check("written")];
    let expected = [
        ("broken.bounds", nothing()),
        ("broken.total", vec![claim("total", 0, true)]),
        ("broken.claim", vec![claim("claim", 0, false)]),
        ("broken.start", vec![claim("start", 0, true)]),
        ("broken.first", [nothing(), vec![What::Case(0)]].concat()),
        ("broken.wide", vec![check("bounds"), check("written"), What::Case(1)]),
        ("broken.unwritten", vec![check("written")]),
        ("broken.dangling", vec![check("live")]),
        ("broken.nested", vec![check("order")]),
        ("broken.fold", vec![claim("fold", 0, false)]),
        ("broken.uses", vec![check("order")]),
        ("broken.records", vec![claim("records", 2, false)]),
        ("broken.passes", vec![What::Requires { callee: "fixed.total".into(), condition: 0 }]),
        ("broken.pour", vec![claim("pour", 1, false)]),
        ("broken.four", vec![What::Case(0)]),
        ("broken.little", vec![What::Case(0)]),
        ("broken.sixteen", vec![check("written")]),
    ];
    let broken = package.programs.iter().filter(|p| p.instance.starts_with("broken."));
    assert_eq!(broken.count(), expected.len(), "every broken program is listed here");
    let mut wrong = vec![];
    for (instance, what) in expected {
        let report = report(&package, &set, instance);
        assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
        let refuted = report.findings.iter().filter(|f| matches!(f.outcome, Outcome::Refuted(_)));
        let found: Vec<_> = refuted.map(|f| f.what.clone()).collect();
        if found != what {
            wrong.push((instance, found));
        }
    }
    assert_eq!(wrong, []);
}

#[test]
fn corrected_twins_are_proved() {
    let package = package();
    let set = set(&package);
    let these = package.programs.iter().map(|p| p.instance.as_str());
    for instance in these.filter(|i| i.starts_with("fixed.") || *i == "some") {
        let report = report(&package, &set, instance);
        assert_eq!(report.verdict, Verdict::Proved, "{report:?}");
        assert!(!report.findings.is_empty(), "{instance} proves nothing");
    }
}

#[test]
fn what_is_not_understood_is_never_proved() {
    let package = package();
    let set = set(&package);
    for (instance, reason) in
        [("unsupported.silent", "keeps"), ("unsupported.pointer", "needs a contract")]
    {
        let report = report(&package, &set, instance);
        assert_eq!(report.verdict, Verdict::Unsupported, "{report:?}");
        let said = report.unsupported.expect("a reason").reason;
        assert!(said.contains(reason), "{instance}: {said}");
    }
}

/// Its contract does not say that it changes anything.
#[test]
fn a_write_that_no_contract_mentions_is_refuted() {
    let package = package();
    let report = report(&package, &set(&package), "unsupported.write");
    assert_eq!(report.verdict, Verdict::Refuted, "{report:?}");
    assert!(report.findings.iter().all(|f| f.what == What::Changes), "{report:?}");
}

/// A claim that is true but does not hold itself up proves nothing, and is not
/// called wrong either.
#[test]
fn a_claim_that_is_too_weak_leaves_it_open() {
    let package = package();
    let text = "loop 1 of unsupported.silent(n: uint32) keeps uint32(i) <= old n";
    let items = parse(text, Place { line: 1, column: 1 }).unwrap();
    let items: Vec<_> = items.into_iter().map(|item| ((), item)).collect();
    let report = report(&package, &Set::new(&items, &package).unwrap(), "unsupported.silent");
    assert_eq!(report.verdict, Verdict::Unknown, "{report:?}");
}

#[test]
fn contracts_about_memory_are_examined() {
    let package = package();
    let set = set(&package);
    let find = |name: &str| &set.contracts.iter().find(|(_, c)| c.instance == name).unwrap().1;
    let options = Options { cross_check: true, ..Options::default() };
    assert_eq!(examine(&package, find("fixed.wide"), &options), []);
    let samples = samples(&package, find("fixed.wide"), &options);
    assert_eq!(samples.iter().map(|s| s.case).collect::<Vec<_>>(), [0, 0, 1, 1]);
    assert_eq!(samples[0].inputs[0].to_string(), "[0, 1, 242, 3, 244, 245, 246, 247]");
    assert_eq!(samples[0].result, Some(Ok(Value::bv(16, 256u32))));
}

/// The definition in the chapter, with other text in some places.
fn with_records(changes: &[(&str, &str)]) -> Report {
    let package = package();
    let mut text = include_str!("../../../tests/core/loops.md").to_string();
    for (old, new) in changes {
        assert!(text.contains(old), "{old}");
        text = text.replace(old, new);
    }
    let parts = chapter::read(&text).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|item| ((), item.clone())).collect();
    report(&package, &Set::new(&items, &package).unwrap(), "fixed.records")
}

/// Equations about something that never ends can be contradictions, which
/// would prove anything.
#[test]
fn a_definition_that_does_not_end_proves_nothing() {
    assert_eq!(with_records(&[]).verdict, Verdict::Proved);
    let endless = [
        ("then 1 else data[at]", "then 0 else data[at]"),
        ("decreases size(data) - at", "decreases at"),
        ("decreases size(data) - at", "decreases 0 - at"),
        ("1 + records(data, at + step(data, at))", "1 + records(data, at)"),
        // Its number would be one larger than itself.
        (
            "if at >= size(data) then 0 else 1 + records(data, at + step(data, at))",
            "if at < 0 then 0 else 1 + records(data, at)",
        ),
    ];
    for change in endless {
        let report = with_records(&[change]);
        assert_eq!(report.verdict, Verdict::Unsupported, "{change:?} {report:?}");
        let said = report.unsupported.expect("a reason").reason;
        assert!(said.contains("the definition `records` uses itself"), "{said}");
    }
}

#[test]
fn contracts_with_such_definitions_are_examined() {
    let package = package();
    let set = set(&package);
    let find = |name: &str| &set.contracts.iter().find(|(_, c)| c.instance == name).unwrap().1;
    let options = Options { cross_check: true, ..Options::default() };
    assert_eq!(examine(&package, find("fixed.records"), &options), []);
    let samples = samples(&package, find("fixed.records"), &options);
    assert_eq!(samples[0].inputs[0].to_string(), "[0, 1, 242, 3, 244, 245, 246, 247]");
    assert_eq!(samples[0].result, None);
}

/// Computing such a definition uses the stack, which has to be enough.
#[test]
fn what_uses_itself_too_often_is_not_computed() {
    use stemma_engine::interpret::{End, Interpreter};
    use stemma_engine::value::Pointer;
    let package = package();
    let deep = "+ (1 - (1 - (1 - (1 - (1 - (1 - (1 - (1 - (1 - (1 - 1))))))))))";
    for more in [String::new(), deep.repeat(10)] {
        let text = include_str!("../../../tests/core/loops.md")
            .replace("else 1 + records", &format!("else 1 {more} + records"));
        let parts = chapter::read(&text).unwrap();
        let items: Vec<_> = chapter::items(&parts).map(|item| ((), item.clone())).collect();
        let set = Set::new(&items, &package).unwrap();
        let program = package.programs.iter().find(|p| p.instance == "fixed.records").unwrap();
        let mut interpreter = Interpreter::new(&package);
        interpreter.contracts = Contracts::of(&set);
        interpreter.steps = 1_000_000;
        let data = vec![0u8; 50_000];
        let args = vec![Value::Ptr(Pointer::to_bytes(1, &data)), Value::bv(64, data.len() as u64)];
        let End::Unsupported(why) = interpreter.run(program, args) else {
            panic!("it was computed")
        };
        assert!(why.contains("uses itself too often"), "{why}");
    }
}
