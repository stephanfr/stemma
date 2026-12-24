-- People and projects
CREATE TABLE app_user (
  id           uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  email        text NOT NULL UNIQUE,
  display_name text NOT NULL,
  active       boolean NOT NULL DEFAULT true
);
CREATE TABLE workspace (          -- one body of specs, one or more repos
  id   uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  name text NOT NULL UNIQUE
);
CREATE TABLE membership (
  workspace_id uuid NOT NULL REFERENCES workspace(id),
  user_id      uuid NOT NULL REFERENCES app_user(id),
  role         text NOT NULL CHECK (role IN
    ('viewer','author','approver','admin')),
  PRIMARY KEY (workspace_id, user_id)
);
CREATE TABLE repo (
  id           uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  workspace_id uuid NOT NULL REFERENCES workspace(id),
  name         text NOT NULL,
  url          text NOT NULL,
  UNIQUE (workspace_id, name)
);
CREATE TABLE code_snapshot (      -- one git SHA per repo
  id           bytea PRIMARY KEY, -- hash of its rows below
  workspace_id uuid NOT NULL REFERENCES workspace(id)
);
CREATE TABLE code_snapshot_repo (
  snapshot_id bytea NOT NULL REFERENCES code_snapshot(id),
  repo_id     uuid NOT NULL REFERENCES repo(id),
  git_sha     text NOT NULL,
  PRIMARY KEY (snapshot_id, repo_id)
);

-- Versioned, human-owned content
CREATE TABLE item (
  id           uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  workspace_id uuid NOT NULL REFERENCES workspace(id),
  kind         text NOT NULL CHECK (kind IN
    ('chapter','prose','definition','contract','type_invariant',
     'loop_invariant','anchor'))
);
CREATE TABLE version (            -- immutable
  hash bytea PRIMARY KEY,         -- SHA-256 of kind + body
  kind text NOT NULL,
  body text NOT NULL              -- canonical JSON
);
CREATE TABLE spec_commit (        -- immutable
  id           bytea PRIMARY KEY,
  workspace_id uuid NOT NULL REFERENCES workspace(id),
  parent1      bytea REFERENCES spec_commit(id),
  parent2      bytea REFERENCES spec_commit(id),
  author_id    uuid NOT NULL REFERENCES app_user(id),
  created_at   timestamptz NOT NULL DEFAULT now(),
  message      text NOT NULL,
  snapshot_id  bytea NOT NULL REFERENCES code_snapshot(id)
);
CREATE TABLE change (             -- relative to parent1
  commit_id    bytea NOT NULL REFERENCES spec_commit(id),
  item_id      uuid NOT NULL REFERENCES item(id),
  version_hash bytea REFERENCES version(hash),  -- NULL = deleted
  PRIMARY KEY (commit_id, item_id)
);
CREATE TABLE branch (
  id           uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  workspace_id uuid NOT NULL REFERENCES workspace(id),
  name         text NOT NULL,
  commit_id    bytea NOT NULL REFERENCES spec_commit(id),
  UNIQUE (workspace_id, name)
);
CREATE TABLE head (               -- current state, rebuildable
  branch_id    uuid NOT NULL REFERENCES branch(id),
  item_id      uuid NOT NULL REFERENCES item(id),
  version_hash bytea NOT NULL REFERENCES version(hash),
  PRIMARY KEY (branch_id, item_id)
);
CREATE TABLE draft (              -- one user's uncommitted edits
  branch_id    uuid NOT NULL REFERENCES branch(id),
  user_id      uuid NOT NULL REFERENCES app_user(id),
  item_id      uuid NOT NULL REFERENCES item(id),
  base_hash    bytea REFERENCES version(hash),  -- NULL = new item
  version_hash bytea REFERENCES version(hash),  -- NULL = delete
  updated_at   timestamptz NOT NULL DEFAULT now(),
  PRIMARY KEY (branch_id, user_id, item_id)
);
CREATE TABLE dependency (         -- which items a version refers to
  version_hash bytea NOT NULL REFERENCES version(hash),
  item_id      uuid NOT NULL REFERENCES item(id),
  PRIMARY KEY (version_hash, item_id)
);
CREATE INDEX dependency_by_item ON dependency (item_id);

-- Derived from the code, rebuildable
CREATE TABLE symbol (
  repo_id    uuid NOT NULL REFERENCES repo(id),
  git_sha    text NOT NULL,
  config      bytea NOT NULL,     -- hash of build settings
  language    text NOT NULL,      -- 'cpp' first
  symbol_id   text NOT NULL,      -- from the adapter; Clang USR for C++
  instance_id text NOT NULL,      -- '' if no body; mangled name for C++
  kind        text NOT NULL,
  file        text NOT NULL,
  begin_line  integer NOT NULL,
  end_line    integer NOT NULL,
  source_hash bytea NOT NULL,     -- normalized source
  core_hash   bytea,              -- NULL if no body; locations removed
  build_hash  bytea,              -- starting IR, matched by the optimizer
  PRIMARY KEY (repo_id, git_sha, config, language, symbol_id, instance_id)
);

-- Keyed by content, shared by all branches
CREATE TABLE approval (
  closure_hash bytea NOT NULL,    -- item + everything it depends on
  item_id      uuid NOT NULL REFERENCES item(id),
  approver_id  uuid NOT NULL REFERENCES app_user(id),
  approved_at  timestamptz NOT NULL DEFAULT now(),
  revoked_at   timestamptz,
  PRIMARY KEY (closure_hash, item_id, approver_id)
);
CREATE TABLE proof (
  query_key      bytea PRIMARY KEY,
  property       text NOT NULL,   -- a contract, or a check such as cpp.signed-overflow
  status         text NOT NULL CHECK (status IN
    ('proved','refuted','unknown','unsupported')),
  counterexample jsonb,
  solver         text NOT NULL,
  duration_ms    integer NOT NULL,
  checked_at     timestamptz NOT NULL DEFAULT now()
);
CREATE TABLE proof_subject (      -- functions a proof covers; identical ones share it
  query_key   bytea NOT NULL REFERENCES proof(query_key),
  repo_id     uuid NOT NULL REFERENCES repo(id),
  language    text NOT NULL,
  symbol_id   text NOT NULL,
  instance_id text NOT NULL,
  PRIMARY KEY (query_key, repo_id, language, symbol_id, instance_id)
);
CREATE TABLE proof_basis (        -- contracts a proof relied on
  query_key    bytea NOT NULL REFERENCES proof(query_key),
  item_id      uuid NOT NULL REFERENCES item(id),
  closure_hash bytea NOT NULL,    -- the contract as it stood
  PRIMARY KEY (query_key, item_id)
);
CREATE TABLE proof_job (          -- queue; row removed when proof is stored
  query_key    bytea PRIMARY KEY, -- identical requests collapse into one
  request      jsonb NOT NULL,
  requested_by uuid NOT NULL REFERENCES app_user(id),
  worker       text,
  lease_until  timestamptz,       -- expired lease = job is free again
  attempts     integer NOT NULL DEFAULT 0,  -- raised on each claim; at the limit, result is unknown
  created_at   timestamptz NOT NULL DEFAULT now()
);
