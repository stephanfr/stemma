-- Core packages as the adapters wrote them, one or more per code revision. The
-- newest one for a revision and configuration counts. Rebuildable from the code.
CREATE TABLE package (
  repo_id     uuid NOT NULL REFERENCES repo(id),
  git_sha     text NOT NULL,
  language    text NOT NULL,
  config      bytea NOT NULL,     -- hash of build settings
  hash        bytea NOT NULL,     -- SHA-256 of the content
  content     bytea NOT NULL,
  ingested_by uuid NOT NULL REFERENCES app_user(id),
  ingested_at timestamptz NOT NULL DEFAULT now(),
  PRIMARY KEY (repo_id, git_sha, language, config, hash)
);
CREATE INDEX package_by_hash ON package (hash);

-- Local accounts
CREATE TABLE password (
  user_id    uuid PRIMARY KEY REFERENCES app_user(id),
  hash       text NOT NULL,       -- Argon2id, with its salt and parameters
  changed_at timestamptz NOT NULL DEFAULT now()
);
CREATE TABLE session (
  token_hash bytea PRIMARY KEY,   -- SHA-256; the token itself is never stored
  user_id    uuid NOT NULL REFERENCES app_user(id),
  created_at timestamptz NOT NULL DEFAULT now(),
  expires_at timestamptz NOT NULL
);
CREATE INDEX session_by_user ON session (user_id);
