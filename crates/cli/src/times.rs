//! Where the time of `stemma check` goes.

use std::time::Duration;

use serde_json::{Value as Json, json};
use stemma_core::ast::Package;
use stemma_engine::Report;

use crate::check::question;
use crate::specs::Specs;

/// So many functions are listed, with so many of their questions.
const FUNCTIONS: usize = 10;
const QUESTIONS: usize = 3;

/// How long one function took.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Times {
    all: Duration,
    /// Before the first question.
    prepared: Duration,
    /// How many times the solver gave up.
    gave_up: u32,
    slowest: Vec<(Duration, String)>,
}

impl Times {
    pub fn of(package: &Package, specs: &Specs, report: &Report) -> Times {
        let mut findings: Vec<_> = report.findings.iter().collect();
        findings.sort_by_key(|f| std::cmp::Reverse(f.time));
        let slowest = findings.iter().take(QUESTIONS);
        Times {
            all: report.time,
            prepared: report.prepared,
            gave_up: report.findings.iter().map(|f| f.gave_up).sum(),
            slowest: slowest
                .map(|f| (f.time, question(package, &report.instance, specs, f.asked())))
                .collect(),
        }
    }

    pub fn to_json(&self) -> Json {
        let slowest = self.slowest.iter().map(|(time, what)| json!([micros(*time), what]));
        let slowest: Vec<_> = slowest.collect();
        json!([micros(self.all), micros(self.prepared), self.gave_up, slowest])
    }

    pub fn from_json(json: &Json) -> Option<Times> {
        let time = |json: &Json| Some(Duration::from_micros(json.as_u64()?));
        let slowest = json[3].as_array()?.iter();
        let slowest = slowest.map(|one| Some((time(&one[0])?, one[1].as_str()?.to_string())));
        Some(Times {
            all: time(&json[0])?,
            prepared: time(&json[1])?,
            gave_up: json[2].as_u64()?.try_into().ok()?,
            slowest: slowest.collect::<Option<_>>()?,
        })
    }
}

fn micros(time: Duration) -> u64 {
    time.as_micros().try_into().unwrap_or(u64::MAX)
}

/// The slowest functions by name, each with its slowest questions.
pub fn table(mut all: Vec<(String, Times)>) -> Vec<String> {
    all.sort_by_key(|(_, times)| std::cmp::Reverse(times.all));
    let sum: Duration = all.iter().map(|(_, times)| times.all).sum();
    let seconds = |time: Duration| format!("{:>7.1} s", time.as_secs_f64());
    let mut lines = vec!["times:".to_string()];
    if all.len() > 1 {
        lines.push(format!("{}  all functions, one after another", seconds(sum)));
    }
    for (name, times) in all.into_iter().take(FUNCTIONS) {
        lines.push(format!("{}  {name}", seconds(times.all)));
        let gave_up = match times.gave_up {
            0 => String::new(),
            1 => "; the solver gave up once".into(),
            n => format!("; the solver gave up {n} times"),
        };
        let prepared = times.prepared.as_secs_f64();
        lines.push(format!("             {prepared:.1} s to follow the code{gave_up}"));
        for (time, what) in times.slowest {
            // Shorter ones do not matter.
            if time >= Duration::from_millis(100) {
                lines.push(format!("           {}  {what}", seconds(time)));
            }
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn times(seconds: u64, gave_up: u32, slowest: &[(u64, &str)]) -> Times {
        let slowest =
            slowest.iter().map(|(ms, what)| (Duration::from_millis(*ms), what.to_string()));
        Times {
            all: Duration::from_secs(seconds),
            prepared: Duration::from_millis(1500),
            gave_up,
            slowest: slowest.collect(),
        }
    }

    #[test]
    fn a_helper_passes_them_on() {
        let one = times(7, 2, &[(4000, "a.cpp:1:2: it holds"), (90, "b")]);
        assert_eq!(Times::from_json(&one.to_json()), Some(one));
        assert_eq!(Times::from_json(&Json::Null), None);
    }

    #[test]
    fn the_slowest_come_first() {
        let fast = ("fast".to_string(), times(2, 0, &[]));
        let slow = ("slow".to_string(), times(7, 1, &[(4000, "long"), (90, "short")]));
        let lines = table(vec![fast, slow]);
        assert_eq!(
            lines.iter().map(|l| l.trim()).collect::<Vec<_>>(),
            [
                "times:",
                "9.0 s  all functions, one after another",
                "7.0 s  slow",
                "1.5 s to follow the code; the solver gave up once",
                "4.0 s  long",
                "2.0 s  fast",
                "1.5 s to follow the code",
            ]
        );
    }
}
