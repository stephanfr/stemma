//! The files of the browser application. They are part of the program, hold no
//! secrets, and are the same for everyone; all data comes through the API.

use axum::Router;
use axum::http::header;
use axum::response::IntoResponse;
use axum::routing::get;

/// Scripts and styles only from here, requests only to here. So even text that
/// got into the page as markup could not run or send anything.
const POLICY: &str = "default-src 'none'; script-src 'self'; style-src 'self'; \
                      connect-src 'self'; img-src data:; base-uri 'none'; form-action 'none'; \
                      frame-ancestors 'none'";

const FILES: [(&str, &str, &str); 5] = [
    ("/", "text/html; charset=utf-8", include_str!("app/index.html")),
    ("/app/main.js", "text/javascript; charset=utf-8", include_str!("app/main.js")),
    ("/app/parts.js", "text/javascript; charset=utf-8", include_str!("app/parts.js")),
    ("/app/server.js", "text/javascript; charset=utf-8", include_str!("app/server.js")),
    ("/app/style.css", "text/css; charset=utf-8", include_str!("app/style.css")),
];

pub fn router<S: Clone + Send + Sync + 'static>() -> Router<S> {
    FILES.iter().fold(Router::new(), |router, (path, kind, content)| {
        let answer = move || async move {
            let headers = [
                (header::CONTENT_TYPE, *kind),
                (header::CONTENT_SECURITY_POLICY, POLICY),
                (header::X_CONTENT_TYPE_OPTIONS, "nosniff"),
                (header::REFERRER_POLICY, "no-referrer"),
                // After an update of the server, the old files must not stay.
                (header::CACHE_CONTROL, "no-cache"),
            ];
            (headers, *content).into_response()
        };
        router.route(path, get(answer))
    })
}
