//! Gives the engine an identity, so that no answer of an older engine is taken
//! for one of this engine. Nobody has to remember to raise a version.

use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// Everything an answer can depend on besides the question.
const PARTS: &[&str] = &[
    "../core/build.rs",
    "../core/src",
    "../solver/src",
    "../spec/src",
    "src",
    "../../schema",
    "../../Cargo.lock",
    "../../rust-toolchain.toml",
    "../../tools/versions.env",
];

fn files(path: &Path, into: &mut Vec<PathBuf>) {
    if !path.is_dir() {
        into.push(path.into());
        return;
    }
    for entry in std::fs::read_dir(path).unwrap() {
        files(&entry.unwrap().path(), into);
    }
}

fn main() {
    let mut all = vec![];
    for part in PARTS {
        println!("cargo:rerun-if-changed={part}");
        files(Path::new(part), &mut all);
    }
    all.sort();
    let mut hash = Sha256::new();
    for file in all {
        let content = std::fs::read(&file).unwrap();
        hash.update(format!("{} {}\n", file.display(), content.len()));
        hash.update(content);
    }
    let text: String = hash.finalize().iter().map(|b| format!("{b:02x}")).collect();
    println!("cargo:rustc-env=STEMMA_ENGINE={text}");
}
