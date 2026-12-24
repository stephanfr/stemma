//! Counterexamples in the terms of the source language, from the adapter.

use std::path::{Path, PathBuf};
use std::process::Stdio;

use clap::Args;
use stemma_engine::value::Value;

use crate::json::Json;
use crate::{Result, ingest};

#[derive(Args)]
pub struct Replay {
    /// Write a test in the source language to this directory for each
    /// counterexample
    #[arg(long, value_name = "DIR", requires_all = ["adapter", "config"])]
    replay: Option<PathBuf>,
    /// With --replay: the adapter that made the package
    #[arg(long, requires = "replay")]
    adapter: Option<String>,
    /// With --replay: the configuration it was made with
    #[arg(long, requires = "replay")]
    config: Option<PathBuf>,
}

impl Replay {
    /// Writes test number `n`, if asked. Returns a line for the report.
    pub fn write(
        &self,
        n: usize,
        program: &str,
        check: &str,
        inputs: &[Value],
    ) -> Result<Option<String>> {
        let (Some(directory), Some(adapter), Some(config)) =
            (&self.replay, &self.adapter, &self.config)
        else {
            return Ok(None);
        };
        std::fs::create_dir_all(directory)?;
        let description = describe(adapter)?;
        let extension = description.get("test_extension").and_then(Json::str).unwrap_or("txt");
        let test = directory.join(format!("counterexample-{n}.{extension}"));
        Ok(Some(match replay(adapter, config, &test, program, check, inputs)? {
            Ok(call) => format!("{call}  [{}]", test.display()),
            Err(reason) => format!("no test can be written: {reason}"),
        }))
    }
}

/// What an adapter says about itself.
pub fn describe(adapter: &str) -> Result<Json> {
    let output = ingest::adapter(adapter)?.arg("describe").output();
    let output = output.map_err(|e| format!("{adapter}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{adapter} describe failed: {}", output.status).into());
    }
    Ok(Json::parse(&String::from_utf8(output.stdout)?)?)
}

/// The value as adapters read it: a record as its fields in order, `{1,2}`.
pub fn plain(value: &Value) -> String {
    match value {
        Value::Bv(_, number) => number.to_string(),
        Value::Rec(_, fields) => {
            let fields: Vec<_> = fields.iter().map(|(_, value)| plain(value)).collect();
            format!("{{{}}}", fields.join(","))
        }
        other => other.to_string(),
    }
}

/// Asks for a test of one counterexample. Returns the call it makes, or why
/// there is no test.
pub fn replay(
    adapter: &str,
    config: &Path,
    out: &Path,
    program: &str,
    check: &str,
    inputs: &[Value],
) -> Result<std::result::Result<String, String>> {
    let text = |s: &str| Json::String(s.into());
    let inputs = inputs.iter().map(|v| Json::String(plain(v))).collect();
    let question = Json::Object(vec![
        ("program".into(), text(program)),
        ("check".into(), text(check)),
        ("inputs".into(), Json::Array(inputs)),
    ]);
    let file = out.with_extension("json");
    std::fs::write(&file, question.to_string() + "\n")?;
    let mut command = ingest::adapter(adapter)?;
    command.arg("replay").arg("--config").arg(config);
    command.arg("--counterexample").arg(&file).arg("--out").arg(out);
    let output =
        command.stderr(Stdio::inherit()).output().map_err(|e| format!("{adapter}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{adapter} failed: {}", output.status).into());
    }
    let answer = Json::parse(&String::from_utf8(output.stdout)?)?;
    let field = |key: &str| answer.get(key).and_then(Json::str).map(str::to_string);
    match (field("call"), field("reason")) {
        (Some(call), None) => Ok(Ok(call)),
        (None, Some(reason)) => Ok(Err(reason)),
        _ => Err(format!("{adapter}: unexpected answer {answer}").into()),
    }
}
