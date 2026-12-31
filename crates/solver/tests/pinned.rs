//! The solvers in use must be the pinned ones, and must give known answers.

use std::process::Command;
use z3::{SatResult, Solver, ast::BV};

fn pinned(key: &str) -> &'static str {
    include_str!("../../../tools/versions.env")
        .lines()
        .find_map(|line| line.strip_prefix(key)?.strip_prefix('='))
        .unwrap_or_else(|| panic!("{key} is not in versions.env"))
}

#[test]
fn loaded_z3_is_the_pinned_one() {
    let wanted = pinned("Z3_VERSION");
    let loaded = stemma_solver::z3_version();
    assert!(
        loaded == wanted || loaded.starts_with(&format!("{wanted}.")),
        "linked Z3 {loaded}, pinned {wanted}"
    );
}

#[test]
fn cvc5_is_the_pinned_one() {
    let output = Command::new("cvc5").arg("--version").output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    // The same field that tools/install-tools.sh checks: "cvc5 1.5.0 [git ...]".
    let version = text.lines().next().unwrap().split_whitespace().nth(1);
    assert_eq!(version, Some(pinned("CVC5_VERSION")), "{text}");
}

#[test]
fn z3_proves_and_refutes() {
    let (a, b) = (BV::new_const("a", 32), BV::new_const("b", 32));

    let solver = Solver::new();
    solver.assert(a.bvadd(&b).eq(b.bvadd(&a)).not());
    assert_eq!(solver.check(), SatResult::Unsat);

    let solver = Solver::new();
    solver.assert(a.bvadd_no_overflow(&b, true).not());
    assert_eq!(solver.check(), SatResult::Sat);
}

/// However many assertions there are, both solvers are asked the same.
#[test]
fn any_number_of_assertions_can_be_asked() {
    use stemma_solver::z3::ast::Bool;
    use stemma_solver::{Answer, Limits, Query};
    let a = Bool::new_const("a");
    let (yes, no) = (a.clone(), a.not());
    let all: [(&[&Bool], bool); 4] =
        [(&[], true), (&[&yes], true), (&[&yes, &yes], true), (&[&yes, &no], false)];
    for (some, expected) in all {
        let query = Query::new(some.iter().copied());
        assert_eq!(query.ask_cvc5(Limits::default()).unwrap(), Some(expected));
        assert_eq!(matches!(query.ask(Limits::default()), Answer::Satisfiable(_)), expected);
    }
}

#[test]
fn every_setup_gives_the_same_answers() {
    use stemma_solver::z3::ast::Int;
    use stemma_solver::{Answer, Limits, Query};
    let (a, b, size) = (Int::new_const("a"), Int::new_const("b"), Int::new_const("size"));
    let inside = [size.gt(0), a.ge(0), a.lt(&size), b.ge(0), b.lt(&size)];
    let wrapped = (&a + &b).modulo(&size);
    for (claim, proved) in [(wrapped.lt(&size), true), (wrapped.ge(&a), false)] {
        let query = Query::new(inside.iter().chain([&claim.not()]));
        let limits = Limits::default();
        for answer in
            [query.ask(limits), query.ask_otherwise(1, limits), query.ask_plainly(1, limits)]
        {
            match answer {
                Answer::Unsatisfiable => assert!(proved, "{claim}"),
                Answer::Satisfiable(_) => assert!(!proved, "{claim}"),
                Answer::Unknown(reason) => panic!("{claim}: {reason}"),
            }
        }
    }
}
