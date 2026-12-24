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
