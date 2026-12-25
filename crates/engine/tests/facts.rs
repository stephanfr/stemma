//! Which checks a call does not need, and whether a changed copy of a program
//! does the same as the original.

use std::collections::HashMap;

use stemma_core::ast::*;
use stemma_engine::copies::{Changes, same};
use stemma_engine::facts::facts;
use stemma_engine::{Options, Unsupported};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/facts.core")).unwrap()
}

fn program<'a>(package: &'a Package, instance: &str) -> &'a Program {
    package.programs.iter().find(|p| p.instance == instance).unwrap()
}

/// The branches in `test` that are decided, for each call of it.
fn found(package: &Package, instance: &str) -> Result<Vec<bool>, Unsupported> {
    let options = Options { cross_check: true, ..Options::default() };
    let found = facts(package, program(package, instance), &options)?;
    assert!(found.facts.iter().all(|f| f.instance == "test" && f.path.len() == 1), "{found:?}");
    let mut relies_on = found.relies_on;
    relies_on.sort();
    assert_eq!(relies_on, [instance, "test"]);
    Ok(found.facts.iter().map(|f| f.never).collect())
}

#[test]
fn checks_that_a_call_needs_stay() {
    let package = package();
    for name in ["tested", "asserted", "given", "own", "loop"] {
        assert_eq!(found(&package, &format!("broken.{name}")).unwrap(), [], "{name}");
    }
}

#[test]
fn checks_that_no_call_needs_go() {
    let package = package();
    for name in ["tested", "asserted", "given", "own", "kept", "loop"] {
        assert_eq!(found(&package, &format!("fixed.{name}")).unwrap(), [true], "{name}");
    }
}

#[test]
fn what_cannot_be_followed_has_no_facts() {
    let package = package();
    // Others could change the local variable, once they know where it is.
    for (instance, reason) in
        [("broken.kept", "stored elsewhere"), ("unsupported.assumed", "assumption")]
    {
        let error = found(&package, instance).unwrap_err();
        assert!(error.reason.contains(reason), "{error:?}");
    }
}

/// `test`, without its check.
fn folded(package: &Package) -> (Program, Changes) {
    let mut copy = program(package, "test").clone();
    copy.instance = "test.copy".into();
    copy.blocks[0].ending.kind = EndingKind::Goto("rest".into());
    copy.blocks.retain(|b| b.name != "zero");
    let never = HashMap::from([("entry".to_string(), true)]);
    (copy, Changes { never, ..Changes::default() })
}

#[test]
fn a_right_copy_is_equivalent() {
    let package = package();
    let original = program(&package, "test");
    let (copy, changes) = folded(&package);
    assert_eq!(same(original, &copy, &changes), Ok(()));
    assert_eq!(same(original, original, &Changes::default()), Ok(()));

    // A loop, with another function called in it.
    let original = program(&package, "fixed.loop");
    let (block, statement) = call(original);
    let mut copy = original.clone();
    redirect(&mut copy, "test.copy");
    let calls = HashMap::from([((block, statement), "test.copy".to_string())]);
    let changes = Changes { calls, ..Changes::default() };
    assert_eq!(same(original, &copy, &changes), Ok(()));
}

fn call(program: &Program) -> (String, usize) {
    let is_call = |s: &Statement| matches!(s.kind, StatementKind::Call { .. });
    let mut found = program
        .blocks
        .iter()
        .filter_map(|b| Some((b.name.clone(), b.statements.iter().position(is_call)?)));
    found.next().unwrap()
}

fn redirect(program: &mut Program, to: &str) {
    for s in program.blocks.iter_mut().flat_map(|b| &mut b.statements) {
        if let StatementKind::Call { callee: Callee::Direct(name), .. } = &mut s.kind {
            *name = to.into();
        }
    }
}

#[test]
fn wrong_copies_are_refused() {
    let package = package();
    let test = program(&package, "test");
    let refused = |original: &Program, copy: &Program, changes: &Changes, reason: &str| {
        let error = same(original, copy, changes).expect_err(reason);
        assert!(error.contains(reason), "{error}, not {reason}");
    };
    let (good, changes) = folded(&package);

    // The way that is still needed is gone.
    let mut copy = test.clone();
    copy.blocks[0].ending.kind = EndingKind::Goto("zero".into());
    copy.blocks.retain(|b| b.name != "rest");
    refused(test, &copy, &changes, "the way that is left");
    // A check is gone that nobody asked about, or is still there.
    refused(test, &good, &Changes::default(), "the ending");
    refused(test, test, &changes, "should be gone");
    // It returns something else.
    let mut copy = good.clone();
    copy.blocks[1].ending = test.blocks[1].ending.clone();
    refused(test, &copy, &changes, "the ending in block rest");
    // The parameter is another one.
    let mut copy = good.clone();
    copy.params[0].ty = Type::Bv(64);
    refused(test, &copy, &changes, "parameters");

    let original = program(&package, "fixed.loop");
    let none = Changes::default();
    // Another function is called than was asked for.
    let mut copy = original.clone();
    redirect(&mut copy, "fixed.own");
    refused(original, &copy, &none, "statement 0 in block body");
    let calls = HashMap::from([(call(original), "test.copy".to_string())]);
    refused(original, original, &Changes { calls, ..Changes::default() }, "statement 0");
    // The change is for a place where there is no call.
    let calls = HashMap::from([(("body".to_string(), 1), "test.copy".to_string())]);
    refused(original, original, &Changes { calls, ..Changes::default() }, "not a call");
    // The next round is missing, or is done twice.
    let mut copy = original.clone();
    let body = copy.blocks.iter_mut().find(|b| b.name == "body").unwrap();
    let next = body.statements.pop().unwrap();
    refused(original, &copy, &none, "statement 1 in block body");
    let body = copy.blocks.iter_mut().find(|b| b.name == "body").unwrap();
    body.statements.extend([next.clone(), next]);
    refused(original, &copy, &none, "the number of statements");
    // The result has no value yet when it is read.
    let mut copy = original.clone();
    copy.blocks[0].statements.pop();
    refused(original, &copy, &none, "statement 1 in block entry");
}
