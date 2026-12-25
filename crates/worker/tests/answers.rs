//! Requests survive being sent, and an answer says what the engine found.

use stemma_core::ast::{Package, View};
use stemma_engine::{Contracts, key};
use stemma_spec::set::Set;
use stemma_spec::{chapter, pieces};
use stemma_worker::job::{Answer, Question, Request, answer, options};

fn package() -> Package {
    stemma_core::read_text(include_str!("../../../tests/core/contracts.core")).unwrap()
}

/// All items of the chapter, each as text.
fn specs() -> Vec<String> {
    let parts = chapter::read(include_str!("../../../tests/core/contracts.md")).unwrap();
    let mut all = vec![];
    for part in &parts {
        if let chapter::Part::Formal { at, text, .. } = part {
            all.extend(pieces(text, *at).unwrap().iter().map(|p| p.text.to_string()));
        }
    }
    all
}

fn ask(question: Question) -> Result<Answer, String> {
    let package = package();
    let parts = chapter::read(include_str!("../../../tests/core/contracts.md")).unwrap();
    let items: Vec<_> = chapter::items(&parts).map(|i| ((), i.clone())).collect();
    let set = Set::new(&items, &package).unwrap();
    let contracts: Contracts =
        set.contracts.iter().map(|(_, c)| (c.instance.as_str(), c)).collect();
    let options = options(false);
    let key = match &question {
        Question::Program { instance, .. } => {
            let program = package.programs.iter().find(|p| p.instance == *instance).unwrap();
            key::program(&package, program, &contracts, &options).0
        }
        Question::Contract { instance } => {
            key::contract(&package, contracts[instance.as_str()], &options)
        }
    };
    let request = Request { question, package: [1; 32], specs: specs(), cross_check: false };
    let sent = Request::parse(&request.json()).unwrap();
    assert_eq!(sent, request);
    let wrong = answer(&sent, [0; 32], &package).unwrap_err();
    assert!(wrong.contains("key"), "{wrong}");
    answer(&sent, key, &package)
}

fn program(instance: &str) -> Answer {
    ask(Question::Program { instance: instance.into(), view: View::Both }).unwrap()
}

#[test]
fn programs() {
    let fixed = program("fixed.careful");
    assert_eq!(fixed.status, "proved");
    assert_eq!(fixed.detail["relies_on"][0], "doubled");
    let broken = program("broken.careful");
    assert_eq!(broken.status, "refuted");
    let finding = &broken.detail["findings"][0];
    assert_eq!(finding["what"]["requires"], "doubled");
    assert!(finding["at"][1].is_u64(), "{finding}");
    assert!(finding["inputs"][0].as_str().unwrap().parse::<u32>().unwrap() > 100);
}

#[test]
fn contracts() {
    let answer = ask(Question::Contract { instance: "fixed.careful".into() }).unwrap();
    assert_eq!(answer.status, "proved");
    let samples = answer.detail["samples"].as_array().unwrap();
    assert!(samples.iter().any(|s| s["case"] == 1 && s["outcome"] == "returns"), "{samples:?}");
}
