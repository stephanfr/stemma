-- Requests to look at some items. Who has approved what is in `approval` alone.
CREATE TABLE review (
  id           uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  branch_id    uuid NOT NULL REFERENCES branch(id),
  commit_id    bytea NOT NULL REFERENCES spec_commit(id),  -- where the text can be found
  requested_by uuid NOT NULL REFERENCES app_user(id),
  requested_at timestamptz NOT NULL DEFAULT now(),
  message      text NOT NULL,
  closed_by    uuid REFERENCES app_user(id),
  closed_at    timestamptz,       -- NULL = open
  CHECK ((closed_by IS NULL) = (closed_at IS NULL))
);
CREATE INDEX review_by_branch ON review (branch_id);
CREATE TABLE review_item (
  review_id    uuid NOT NULL REFERENCES review(id),
  item_id      uuid NOT NULL REFERENCES item(id),
  closure_hash bytea NOT NULL,    -- exactly what the request is about
  PRIMARY KEY (review_id, item_id)
);
CREATE TABLE review_person (      -- who has been asked
  review_id uuid NOT NULL REFERENCES review(id),
  user_id   uuid NOT NULL REFERENCES app_user(id),
  PRIMARY KEY (review_id, user_id)
);

-- Source code for reading, sent along with a package. Rebuildable from git.
CREATE TABLE source_file (
  repo_id uuid NOT NULL REFERENCES repo(id),
  git_sha text NOT NULL,
  path    text NOT NULL,          -- as locations in packages name it
  content text NOT NULL,
  sent_by uuid NOT NULL REFERENCES app_user(id),
  sent_at timestamptz NOT NULL DEFAULT now(),
  PRIMARY KEY (repo_id, git_sha, path)
);
