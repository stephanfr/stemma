//! Requests to the server, from workers and from the command line.

use std::time::Duration;

use serde_json::Value as Json;
use ureq::Agent;

/// Larger answers are cut off. Packages are the largest.
const LIMIT: u64 = 256 << 20;

pub struct Client {
    agent: Agent,
    base: String,
    token: Option<String>,
}

#[derive(Debug)]
pub enum Error {
    /// The server said no: the status and its answer.
    Refused(u16, Json),
    /// There was no answer.
    Failed(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Refused(status, answer) => match answer["error"].as_str() {
                Some(message) => write!(f, "{message}"),
                None => write!(f, "the server answered with status {status}"),
            },
            Error::Failed(message) => write!(f, "{message}"),
        }
    }
}

impl std::error::Error for Error {}

/// The server speaks plain HTTP, so passwords and tokens must not leave this
/// machine except through a tunnel that ends on it.
fn check_address(url: &str) -> Result<String, Error> {
    let wrong = |why: &str| Err(Error::Failed(format!("{url}: {why}")));
    let Some(rest) = url.strip_prefix("http://") else {
        return wrong("the address has to start with http://");
    };
    let host = rest.trim_end_matches('/');
    if host.contains(['/', '@', '?', '#']) {
        return wrong("only a host and a port may follow http://");
    }
    let name = match host.rsplit_once(':') {
        Some((name, port)) if port.parse::<u16>().is_ok() => name,
        _ => host,
    };
    if !matches!(name, "localhost" | "127.0.0.1" | "[::1]") {
        return wrong(
            "the connection is not encrypted, so the server has to be on this machine; reach \
             another one through a tunnel, such as `ssh -L 7300:localhost:7300 HOST`",
        );
    }
    Ok(format!("http://{host}"))
}

impl Client {
    pub fn new(url: &str, token: Option<String>) -> Result<Client, Error> {
        let config = Agent::config_builder()
            .http_status_as_error(false)
            .max_redirects(0)
            .proxy(None)
            .timeout_connect(Some(Duration::from_secs(10)))
            .timeout_global(Some(Duration::from_secs(300)))
            .build();
        Ok(Client { agent: config.into(), base: check_address(url)?, token })
    }

    pub fn base(&self) -> &str {
        &self.base
    }

    pub fn get(&self, path: &str) -> Result<Vec<u8>, Error> {
        let mut request = self.agent.get(format!("{}{path}", self.base));
        if let Some(token) = &self.token {
            request = request.header("authorization", format!("Bearer {token}"));
        }
        self.answer(request.call())
    }

    pub fn post(&self, path: &str, body: &[u8]) -> Result<Vec<u8>, Error> {
        let mut request = self.agent.post(format!("{}{path}", self.base));
        if let Some(token) = &self.token {
            request = request.header("authorization", format!("Bearer {token}"));
        }
        self.answer(request.send(body))
    }

    pub fn get_json(&self, path: &str) -> Result<Json, Error> {
        json(&self.get(path)?)
    }

    pub fn post_json(&self, path: &str, body: &Json) -> Result<Json, Error> {
        json(&self.post(path, body.to_string().as_bytes())?)
    }

    fn answer(
        &self,
        response: Result<ureq::http::Response<ureq::Body>, ureq::Error>,
    ) -> Result<Vec<u8>, Error> {
        let failed = |e: ureq::Error| Error::Failed(format!("{}: {e}", self.base));
        let mut response = response.map_err(failed)?;
        let status = response.status();
        let body = response.body_mut().with_config().limit(LIMIT).read_to_vec().map_err(failed)?;
        match status.is_success() {
            true => Ok(body),
            false => Err(Error::Refused(status.as_u16(), json(&body).unwrap_or(Json::Null))),
        }
    }
}

fn json(body: &[u8]) -> Result<Json, Error> {
    serde_json::from_slice(body).map_err(|_| Error::Failed("the answer is not JSON".into()))
}

/// A text as one part of a path or query.
pub fn escaped(text: &str) -> String {
    let mut all = String::new();
    for b in text.bytes() {
        match b {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'-' | b'_' | b'.' => all.push(b.into()),
            _ => all += &format!("%{b:02X}"),
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secrets_stay_on_this_machine() {
        for good in ["http://localhost:7300", "http://127.0.0.1:1/", "http://[::1]:80"] {
            assert!(check_address(good).is_ok(), "{good}");
        }
        for bad in [
            "https://localhost",
            "http://example.com",
            "http://localhost.example.com",
            "http://localhost@example.com",
            "http://localhost:80@example.com",
            "http://127.0.0.1/x",
            "localhost:7300",
        ] {
            assert!(check_address(bad).is_err(), "{bad}");
        }
    }
}
