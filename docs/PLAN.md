# Stemma: build plan

Dec 23, 2026 · @Stephan

## Goal and scope

Build Stemma, a tool with the command `stemma`, that proves properties of unmodified source code and presents code, prose and contracts as one readable document. C++ comes first. Rust, Python and Go follow through adapters, without redesigning the core. For C++, the first property is absence of undefined behavior (UB). The end goal is functional correctness.

The first targets are minimalstdlib and, on top of it, minimaltcpip.

**Fixed decisions**

- Source code is never edited or annotated. It stays in git.
- C++ is built first. Everything specific to a language lives in its adapter.
- Adapters translate code into one shared internal language, called **Core**. The rest of the system knows only Core.
- Stemma itself is written in two languages. The C++ adapter and Clang plugin are C++; everything on the other side of Core, including the server, is Rust.
- Prose, contracts, approvals and proof results live in PostgreSQL, with simple version tracking built on top.
- Several users work at once, each with their own identity, role and drafts.
- Prose explains; small formal blocks decide. Prose is never translated into logic.
- We write our own engine that turns Core and contracts into solver queries. We do not write a solver.
- A timeout or unsupported construct is never reported as a pass.
- C++ release builds move from GCC to Clang, so the same front end is used for proving and shipping.
- Proofs can drive optimization in release builds, without changing the source.
- The project is released under the MIT license.

**Defaults chosen for this plan, open to change**

- C++20 or later with CMake for the C++ parts; stable Rust in one Cargo workspace for the rest. The engine is Rust too, since it never touches Clang and gains from the compiler rejecting unhandled cases.
- PostgreSQL 16 or later.
- A `stemma` server owns the database and enforces permissions. The command line, browser and proof workers go through it, and users get no database credentials.
- A command-line tool first, then the browser view.

**Out of scope for now**

- Adapters for languages other than C++, until the M5 checkpoint has passed.
- Proving lock-free code. Those functions get assumed contracts, later discharged through Concord and GenMC.
- Inline assembly, MMIO and DMA, which also get assumed contracts.
- C++ exceptions. Core can express them, but the C++ adapter reports them as unsupported.
- Proving that a compiler’s optimized binary matches what was verified.
- Termination. Results are partial correctness: *if* the function returns, the contract holds.

## Architecture

Core is the boundary that keeps the system extensible. Adapters write it; the engine, specs, database and weave depend on it and on nothing below it.

*Diagram: Every language reaches the engine through Core (architecture)*

Source code in git · never modified\
Versioned database · prose, contracts, proofs\
C++ adapter · Clang and LLVM IR\
Later adapters · Rust, Python, Go\
Spec front end · parse, resolve names\
Core package · one format for every language\
Engine · one function at a time\
Z3 · cvc5 as a cross-check\
Weave · read, edit, approve\
names, types\
edits, approvals, results

| Part | Takes in | Produces | Knows the language? |
| --- | --- | --- | --- |
| Adapter | Source code and its build settings | A Core package | Yes, one per language |
| Store | Packages, edits, approvals, results | Versioned specs and history | No |
| Spec front end | Formal blocks, plus names and types from a package | Checked contracts | No |
| Engine | Core and contracts | Solver queries, one function at a time | No |
| Solver adapter | Queries | Proved, refuted or unknown, plus a model | No |
| Weave | All of the above | A readable chapter to edit and approve | Syntax highlighting only |

**Repository layout**

```text
stemma/
  LICENSE            MIT
  CLAUDE.md          working rules
  Cargo.toml         Rust workspace
  docs/PLAN.md       this plan
  docs/CORE.md       Core language and package format
  schema/            Protocol Buffers: Core packages and facts files
  db/migrations/     numbered PostgreSQL migrations

  adapters/cpp/      C++: Clang and LLVM integration, C++ rules
  adapters/cpp-opt/  C++: Clang plugin that applies proven facts

  crates/core/       Rust: Core reader, writer, validator, text form
  crates/spec/       Rust: parser, name resolution, English restatement
  crates/engine/     Rust: query generation from Core
  crates/solver/     Rust: Z3 and cvc5 bindings
  crates/store/      Rust: commits, drafts, merge, anchors, export
  crates/server/     Rust: API, sign-in, roles, proof queue
  crates/worker/     Rust: runs queued ingest and proof jobs
  crates/weave/      Rust: chapter rendering
  crates/cli/        Rust: the stemma command

  targets/           pinned commits and Clang flags of the verified projects

  tests/core/        handwritten Core programs
  tests/conformance/ checks every adapter must pass
  tests/cpp/         paired broken and corrected C++ functions
```

**Where C++ meets Rust**

The two sides share files, never memory. Each adapter is a separate program that writes a Core package; the Rust side reads it. The Clang plugin reads a facts file that the Rust side wrote. There is no direct calling between the languages.

- Both formats are defined once in `schema/`, and the code for each language is generated from it.
- The Rust side validates every package before using it, and treats it as untrusted input.
- A crash in Clang fails one ingest job. Solvers run inside worker processes, so a crash there fails one proof job. Neither can take down the server.

The verified projects stay in their own repositories; `stemma` is pointed at them by path.

## Language adapters

An adapter is a separate program that reads one language and writes a Core package. Adding a language means writing an adapter. The engine changes only where Core already reserves a feature it has not implemented yet.

**What an adapter does**

| Command | Purpose |
| --- | --- |
| `describe` | Reports its language, version, supported Core format and built-in checks |
| `ingest` | Turns a repository and build configuration into a Core package |
| `run` | Executes a function, compiled for its real target, on given inputs, for differential testing |
| `replay` | Turns a counterexample into a test in the original language |

**What a Core package contains**

- **Programs:** one per function, or per instantiation for templates and generics.
- **Symbols:** a stable ID, kind, signature, location and a hash of the normalized source.
- **Types:** mapped to neutral types, so contracts can refer to them.
- **Source map:** a file, line and column, plus display names, for every Core statement.
- **Checks:** every built-in assertion tagged with the rule it enforces, such as `cpp.signed-overflow`.
- **Gaps:** every construct the adapter could not translate, with the reason.

The package format is versioned. Use Protocol Buffers for storage, plus a readable text form that people can write by hand in tests.

**What Core provides**

- Assign, assume, assert, havoc, branch, loop and call.
- Fixed-width and mathematical integers, booleans, sequences and records.
- Two ways for a function to end: normally, or exceptionally. Exceptional exits cover Python exceptions and Rust and Go panics.
- Two views of memory: raw byte regions for C++ and unsafe code, and objects with typed fields for the others.

Core has no notion of UB, poison, overflow rules or panics. Each adapter turns its language’s rules into explicit assertions or exceptional exits. Signed overflow, for example, is an assertion failure in C++ and defined wrapping in Go.

Both exit kinds and both memory views are part of the format from the start. The object view is only implemented when the first language needs it.

**The C++ adapter**

- Compile with Clang using the project’s own `compile_commands.json`, target, defines and release optimization level (at least -O1), so the starting IR matches the release build. Add `-Xclang -disable-llvm-passes -g`. This gives unoptimized IR but keeps lifetime markers and avoids `optnone`.
- Keep the raw IR for source mapping. Run SROA to get a second view for contract proofs, since locals in registers are far easier to reason about.
- Produce a third view with `-fsanitize=undefined -fsanitize-trap=undefined` for UB checks. Clang inserts explicit checks, and the engine proves the traps unreachable.
- Check uninitialized reads and general pointer bounds in the adapter’s own translation, on IR no optimization pass has touched. The sanitizer does not cover these fully, and passes may remove UB.
- Model `poison` and `undef` explicitly when translating to Core, and assert that no branch depends on poison.
- Turn `llvm.assume` and `[[assume]]` into assertions, never assumptions.

The sanitizer view matters because plain IR has already lost some C++ UB. Indexing past an array inside a struct, for example, can still be in bounds of the whole object.

Report the exact UB classes checked, not a blanket “UB-free”. Start with signed overflow, division by zero, invalid shifts, null and out-of-bounds access, misalignment, uninitialized reads and reaching the end of a non-void function. Strict aliasing, data races and unsequenced side effects are not covered.

**Languages planned next**

| Language | Read from | Checked with no spec | Hardest part |
| --- | --- | --- | --- |
| Rust | The compiler’s MIR | Panics, and later UB in `unsafe` code | Unstable compiler interface, traits |
| Python, typed subset | Syntax tree plus a type checker | Unexpected exceptions | Dynamic behavior, C extensions |
| Go | The `go/ssa` library | Panics | Goroutines, interfaces |

Calls between languages are out of scope at first. Later, both sides of a C-compatible interface must agree on one contract.

## Specification language

A spec must read well to someone who has never used a solver. The syntax below is a starting point; milestone 3 begins with a handwritten chapter that decides the real grammar.

A chapter alternates prose with formal blocks. This one covers TCP sequence number comparison:

> Sequence numbers wrap around, so “less than” means “a short distance behind”. At exactly half the number space the order is ambiguous. TCP’s window limit keeps valid traffic away from that point, so we leave it unspecified.

```text
define distance(a: uint32, b: uint32) = uint32(b - a)

contract seq_lt(a: uint32, b: uint32)
  let ahead = distance(a, b)
  when ahead == 0:          returns false
  when 0 < ahead < 2^31:    returns true
  when ahead == 2^31:       unspecified
  when ahead > 2^31:        returns false
```

**Constructs**

| Construct | Meaning |
| --- | --- |
| `define name(a: type) = expr` | A named concept, reusable in any contract in scope |
| `let name = expr` | A name for a value within one contract |
| `requires expr` | What the caller must guarantee |
| `when expr: …` / `otherwise: …` | One outcome per case |
| `returns expr` | Constrains the return value |
| `changes object` | What the function may change. Without it, no caller-visible state is modified |
| `leaves expr` | Relates the state after the call to the state before, `old x` |
| `always expr` | Type invariant: holds for every object that a function is given, returns or leaves behind |
| `loop … keeps expr` | Loop invariant, attached to an anchored loop |
| `assumed because "…"` | Contract taken on trust, with a mandatory reason |
| `unspecified` | A deliberate gap, listed in every report |
| raises Name | The function ends exceptionally: a Python exception, or a Rust or Go panic |

**Rules**

- Expressions have one syntax for every language. Names and types come from the adapter’s package, alongside built-in mathematical integers, sequences and `old`.
- Arithmetic in specs is mathematical unless a fixed-width type is written, as in `uint32(b - a)`.
- Cases must be exhaustive and must not overlap. The tool proves both.
- Any caller-visible state a contract does not mention must be unchanged.
- Built-in safety checks, such as UB in C++, need no spec.

**Guarding against wrong specs**

- Restate each contract in plain English generated from the formal block, shown beside the author’s prose.
- Show sample inputs and outputs the contract allows.
- Report contracts whose `requires` can never be true, and contracts that any implementation would satisfy.

## Database and versioning

Version small typed items, not lines of text. A merge is then a three-way comparison per item, and a commit is one transaction.

```sql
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
     'loop_invariant','requirement','anchor'))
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
```

**Working together**

- **Workspaces:** one workspace can hold several repositories, so minimaltcpip contracts can refer to minimalstdlib’s. A spec commit records one git SHA per repository.
- **Drafts:** edits stay private to their author until committed.
- **Commits:** in one transaction, move the branch only if it still points at the commit the author started from. If it has moved, nothing is written and the author merges first.
- **Merges:** compare each item three ways. It conflicts only if both sides changed that item. Approvals that no longer match their dependencies lapse on their own.
- **Roles:** viewers read, authors edit and commit, approvers also approve, admins also manage members.
- **Proof workers:** claim jobs with `FOR UPDATE SKIP LOCKED` and a time-limited lease. Only workers may record proof results.
- **History:** the server never updates or deletes a version, commit or change. Withdrawing an approval sets `revoked_at`.

**Proof key.** `query_key` hashes everything that can change the answer:

- the function’s Core program, and the types and constant globals it uses
- the same for every callee inlined into it, and the inlining limits
- its own contract, and those of its callees
- every definition those contracts reach
- the build configuration, property, Core format and engine versions, and solver version and options

**What a change triggers**

| Change | Approve again | Prove again |
| --- | --- | --- |
| Formatting or comments in source code | No | No |
| Function body | No | Yes, and callers that inline it |
| Contract, or a definition it uses | Yes | Yes, and callers |
| Prose only | Flag for review | No |

**Finding specs for a code revision.** Use the latest spec commit on the branch whose SHAs are all equal to, or git ancestors of, the revisions checked out. After a rebase or squash, offer to re-link and let the user confirm.

**Anchors.** Functions, types and fields use the adapter’s stable symbol ID, which is the Clang USR for C++. Loops use the enclosing function, their AST path and a hash of normalized code. An anchor is *matched*, *moved*, *changed* or *orphaned*. Only *matched* is automatic; an orphaned contract fails the check.

**Backup.** Use PostgreSQL’s own backup tools. `stemma spec export` also writes the specs as text for reading and review. It is output only, never read back as a second source of truth.

## Verification engine

The engine proves one function at a time. It sees callees through their contracts, except that small, non-recursive callees without a contract may be inlined at the Core level. That is what lets it scale and lets results be cached.

Inlining is needed because the starting IR has had no LLVM passes run, so every accessor, constructor and `operator[]` is still a call. A callee with a contract is never inlined. Size and depth limits are engine options, and a callee over the limit is *unsupported*.

**Turning Core into queries**

1. Read and validate the function’s Core program.
2. Cut each loop at its invariant: holds on entry, preserved by the body, assumed afterwards.
3. Inline small, non-recursive callees that have no contract. At every other call, assert the callee’s `requires`, havoc what it may modify, then assume its outcome, normal or exceptional.
4. Generate one query per assertion and send it to Z3 with a time and memory limit.
5. Map any counterexample through the package’s source map to names and lines in the original language.

Core is deliberately close to Boogie’s language, so the back end can be replaced.

**Semantics that must be right**

- Fixed-width integers are bit-vectors. Mathematical integers are unbounded.
- A call that has no contract and cannot be inlined makes the result *unsupported*. Its effects are never guessed.
- Anything in a package’s list of gaps makes the function *unsupported*, unless it carries an assumed contract. For C++ that includes fences, volatile access and inline assembly. Atomic operations of an order other than sequentially consistent are *unsupported* too.
- An exceptional exit the contract does not allow is a failure.
- A contract is shown as *proved* only if the function’s built-in safety checks, such as UB in C++, are proved too. Contract proofs may use a view that has already lost some UB.
- Byte memory starts as one array per allocation region. Possible aliasing between pointer parameters is assumed unless a contract excludes it.
- The engine never branches on which language a program came from.

**Trusting the engine**

A wrong “proved” is the worst possible bug. From the first engine commit, maintain:

- a corpus of deliberately broken functions, each of which must be refuted
- differential tests that run functions on random inputs and compare the results with the meaning of their Core. They run compiled for the real target, so AArch64 code runs under QEMU on other machines
- replay of every counterexample as a real test, where the inputs can be constructed
- periodic re-checks with cvc5, and comparison with SMACK or SeaHorn on shared C++ examples

Adapters are trusted code too. Each one must pass the conformance suite before its proofs count:

- output is valid, repeatable, and maps every statement to source
- every check it declares has a broken example and a corrected twin
- differential tests find no mismatch
- unsupported constructs are reported, never dropped

## Proof-guided optimization

A release build can drop a runtime check wherever the check is proved unnecessary. The source keeps the check, and callers without a proof still get it.

```cpp
uint8_t read(const Buf& b, size_t i) {
  if (i >= b.len) return error();   // removed only where i < b.len is proved
  return b.data[i];
}
```

**How it works**

1. For each call site, the engine tries to prove which branches inside of the callee never go one way. Each result is a **fact**. [FACTS.md](FACTS.md) has the details.
2. `stemma facts export` writes the usable facts for one code snapshot and build configuration to a file. The build reads that file, never the database.
3. A Clang pass plugin, loaded with `-fpass-plugin`, runs before any other optimization. It clones the callee and folds the branches that the fact decides.
4. It redirects only the proven call sites to the clone. The original keeps its check for everyone else, including function pointers and code outside the project.
5. LLVM’s normal passes delete the dead code. With link-time optimization, an original that nothing can reach disappears too.

**Safety rules**

- Apply a fact only if the starting IR of both caller and callee matches the `build_hash` that was proved. Otherwise do nothing.
- Use only facts marked *proved*. By default, reject any fact whose basis, followed all the way down, includes an assumed contract.
- Never use a fact about memory that hardware or another thread can change, such as a DMA buffer, unless the value was copied first.
- Prove each clone equivalent to its original for the allowed inputs, by following both side by side. This needs no solver, and also covers pointers and loops, which `stemma diff` does not.
- List every removed check in a build report, with its source line and proof.
- Deleting the facts file must always give a correct, unoptimized-by-proof build.

**Audit builds.** The same plugin can keep each “removed” check and trap if it ever fires. Run the full test suites this way. A trap means a wrong proof, which is the most serious bug there is.

Checks on untrusted input survive on their own, because nothing can prove that an arriving packet is well formed.

**Later uses.** Contracts can also prove that pointers do not overlap, are aligned or are not null, and that values stay in a range. Non-overlap may gain more than bounds checks, since it can unlock vectorization.

LLVM already removes checks that are redundant within a function or after inlining. Always compare against a normal optimized Clang build, not an unoptimized one.

This part belongs to the C++ adapter. Rust could reuse the approach, since its compiler also uses LLVM. Go’s standard compiler and Python cannot.

## Milestones

Build in this order. M0 to M8 deliver C++; M9 to M11 add languages, and can start any time after M5 passes. A milestone is done only when every acceptance check passes in CI. The numeric thresholds are initial targets.

### M0: Skeleton

- [x] Cargo workspace for Rust and CMake project for the C++ adapter, driven by one top-level build command
- [x] Dev container with PostgreSQL, and pinned versions of Rust, LLVM/Clang, Z3 and PostgreSQL
- [x] Choice of Rust libraries for the web server, database and solver, proposed for approval
- [x] MIT `LICENSE`, plus a list of dependency licenses checked for compatibility
- [x] First draft of `docs/CORE.md`: Core language, package format and adapter commands
- [x] Core package reader, writer, validator and text form in Rust; package writer in C++
- [x] Round-trip test: C++ writes a package, Rust reads it, and the contents match
- [x] Database migrations that create the schema from empty
- [x] GitHub Actions CI running unit tests, database tests and the test corpus
- [x] `compile_commands.json` generated by Stemma, with Clang for the AArch64 target, for minimalstdlib and minimaltcpip. Their own AArch64 builds use Arm GCC 15.2 and are not changed. Pinned commits and Clang flags live in `targets/`

**Accept when** a clean checkout builds, starts its database and passes its tests with one command, both target projects can be compiled to IR, and CI builds everything outside `adapters/` on a machine with no Clang or LLVM libraries.

### M1: Correlate and anchor

- [x] C++ adapter `describe` and `ingest`, producing symbols, types and source maps
- [x] `stemma ingest` runs an adapter and writes its package to a local file. The command line works on local package files, without a server or database, until M3
- [x] `stemma show <function>` prints source lines beside their IR
- [x] `stemma anchors --history <range>` replays git history and reports how anchors fare

Results: [M1-RESULTS.md](M1-RESULTS.md).

**Accept when** at least 95% of non-debug instructions in the targets map to a source line, the rest are explained, and no anchor in a hand-checked sample attaches to the wrong code. Record the survival rate. If many anchors are lost, revisit the design before continuing.

### M2: First proofs, no specs needed

- [x] Engine for loop-free integer Core, with normal and exceptional exits
- [x] Core-level inlining of small, non-recursive callees
- [x] C++ adapter translates loop-free integer functions to Core
- [x] `stemma check` for the UB classes that apply
- [x] `stemma diff <old> <new>` proves two versions equivalent or shows a differing input
- [x] Counterexamples in C++ terms, replayed as tests
- [x] Adapter conformance suite, run against the C++ adapter
- [x] Handwritten Core for one small function each in Rust, Python and Go, including a panic and an exception

**Accept when** the broken corpus is fully refuted, its corrected twins are proved, and differential testing finds no mismatch over one million random inputs. The handwritten Rust, Python and Go examples must also be checked correctly with no language-specific code in the engine. If they fit badly, change Core now, while it is cheap.

**Memory experiment, before M3:** write the checksum loop and an IPv4 header check in Core by hand and send their queries to Z3. The code is thrown away. Record solver times and use them to decide early whether the back end should be Boogie. *Done: see `docs/M2-RESULTS.md`.*

### M3: Spec language and store

- [x] Handwrite the sequence number chapter and agree that it reads well, **before** writing a parser: `docs/chapters/sequence-numbers.md`. The language it settled on is in `docs/SPEC.md`
- [x] Moved here from M5: the C++ adapter translates classes that hold only integers, fit in one register, and are passed by value and never reached through a pointer. The TCP operators need it
- [x] Parser, name resolution and checks for exhaustive, non-overlapping cases
- [x] Contracts in the engine: proved for a function, and used instead of its code at every call. `stemma check --spec FILE` works on local files
- [x] Server with sign-in, workspaces and roles
- [x] Table for ingested packages, with a migration, and `stemma ingest` sending packages to the server
- [x] Versioned store with drafts, commit, branch, diff, merge, log and export
- [x] Approvals and content-keyed proof caching
- [x] Proof queue and workers
- [x] Read-only `stemma weave` producing an HTML chapter. How to use the server, the workers and the command line is in `docs/SERVER.md`

**Accept when** all of these hold:

- Sequence number comparison is proved against its contract, and a deliberately wrong version is refuted.
- Re-running unchanged code makes no solver calls.
- Changing a definition lapses exactly the approvals that depend on it.
- When two users commit to one branch at once, exactly one succeeds and the other is asked to merge. No edit is lost.
- Every write is refused for a role that lacks permission.
- If a worker is killed mid-proof, another worker finishes the job.

### M4: Loops, with the Internet checksum

- [x] Read-only byte memory: a single region per buffer, with bounds checks
- [x] Moved here from M5: writes to a function’s own local variables, also through pointers. Even simple loops over a class need them
- [x] Loop anchoring and invariants
- [x] Sequences and sums in specs
- [x] Automatic invariants for simple counters and bounds

**Accept when** the checksum is proved against the one’s complement sum in RFC 1071 for all lengths up to 65,535 bytes, including odd lengths.

### M5: Memory, with IPv4 header parsing

- [x] Extend M4’s memory to writes through pointers that a function is given, several regions and aliasing
- [x] Type invariants
- [x] Contracts for the minimalstdlib code the parser calls

**Accept when** the parser is proved free of the covered UB for every input buffer and length, and each accepted header satisfies its contract.

**Checkpoint:** if our engine cannot do this, switch the back end to Boogie and keep everything above it.

Once this passes, freeze Core format version 1. Later changes must add to it or come with a version bump and a migration.

### M5b: Proof-guided optimization

The first two items can start any time after M0, and the small demo any time after M3.

- [x] Clang release builds of minimalstdlib and minimaltcpip, covering linker scripts, runtime support library and inline assembly
- [ ] Clang and GCC builds compared on tests, code size and speed, with GCC kept in CI until Clang matches
- [x] Small demo: remove one integer check at a proven call site and keep it at an unproven one
- [x] `stemma facts export`, the pass plugin, audit builds and the build report
- [x] Full demo on IPv4 parsing: validate the header once, then remove the later field checks that this makes redundant

**Accept when** all of these hold:

- The IPv4 demo shows before-and-after AArch64 assembly, code size and timings on a Raspberry Pi, against a normal optimized Clang build.
- Every removed check is listed with its proof, and every clone is proved equivalent to its original.
- Editing a function without re-proving it restores its checks.
- A planted false fact makes the audit build trap, and a deliberately wrong clone fails its equivalence proof. The equivalence proof alone cannot catch a false fact, because it assumes the fact.
- Audit builds pass the full test suites without a trap.

If the gain is small, record that and keep the feature optional.

### M6: Interactive weave

- [x] Browser view of prose, contracts, live C++ and proof status
- [x] Edit, preview generated English and examples, then approve
- [x] Side-by-side review for merges, moved anchors and lapsed approvals
- [x] Review requests, showing who has approved what
- [x] A notice when someone else has a draft of the same item

**Accept when** one user can write, check and commit a contract and a second user can review and approve it, both without leaving the browser.

### M7: TCP segments and state machine

- [x] Segment and option parsing
- [x] State transitions specified against RFC 9293, with numbered requirements linked to contracts
- [x] Report listing unproven requirements and every assumption beneath each proof

Decided on 2026-12-25:

- A requirement is an item of a chapter, with an approval of its own. It names the contracts that meet it, or says why it is not met.
- A definition may use itself if it names a number that gets smaller, with `decreases`. The tool proves that it does.
- A call of a virtual function without a body can use a contract. That contract can only be assumed. Other virtual calls stay unsupported.
- Taken on trust, and named in each report: `send_tcp` changes nothing in the connection; until M8, the lock-free functions of the byte ring, the receive buffer and the wake flag do what their contracts say; and while the stack works on a connection, no other task changes its ordinary fields.
- A contract of a transition gives the new state, the ending, the event and the fields that may change. Retransmission and congestion control are covered as far as the transitions need, and for safety.
- `apart(a, b)` with two objects says that they share no bytes.

The proofs in the chapters about a connection are by Z3 alone. cvc5 did not finish them in 10 minutes. Where several tasks share an object, a hard question also gets a try with Z3's older solver for arithmetic, so these proofs rely on that one too. The chapters on sequence numbers, the IPv4 header and the checksum are still checked by both.

**Accept when** every state transition function has an approved contract that is proved or explicitly marked otherwise.

### M8: Stream delivery and concurrency

- [ ] Prove that delivered bytes are always a prefix of the bytes sent
- [ ] Connect lock-free assumptions and “eventually” properties to Concord

Steps:

- [x] Atomic operations in Core, the engine and the C++ adapter, and what another task may do in between
- [x] The byte ring, both TCP buffers and the wake flag proved, in place of the 8 assumed contracts
- [ ] The connection: each segment sent carries the right part of the stream, and each one received is stored in the right place
- [ ] Both ends together: what is read is always a prefix of what was written
- [ ] Tasks and properties exported to Concord, with its results in the reports

Decided on 2026-12-26:

- Core gets atomic load, store, exchange, compare-and-exchange, and fetch-or and fetch-add. Only sequentially consistent ones are supported at first.
- A contract can name a whole stream of bytes and a position in it, and a type can say which task may change which field. The owner sees the exact syntax before it is built, and approved the one for streams, positions, rings and tasks on 2026-12-26. The same day, the owner approved `by a, b`, `holds(data[a .. b])` and `type … always writable(p, n)`. On 2026-12-27, the owner approved `a is r of f`, `a owns f`, `waits(flag, condition)` and `nobody_waits(flag, condition)`. All of it is described in `docs/SPEC.md`. `apart(this, p, n)` says that bytes lie outside of an object.
- Taken on trust: hardware and compiler keep sequential consistency where there is no data race, and the tool proves that there is none; one task writes to a buffer and one reads from it, and the lock of the stack works; the network may lose, repeat and reorder segments, but does not forge them, damage them unnoticed, or deliver one so late that its sequence number is in use again.
- “Eventually” is proved as: no wake-up is missed. That a task which was woken runs at some time is up to the scheduler, and assumed.
- What Concord or GenMC finds is reported as *checked up to a limit*, never as *proved*.

**Accept when** the prefix property is proved for every size of buffer, the 8 assumed contracts are gone, and a broken twin of each part is refuted.

### M9: Rust adapter

- [ ] `adapters/rust/`, reading MIR from a pinned compiler version
- [ ] Object view of memory in the engine
- [ ] Panic checks for safe Rust; `unsafe` code reported as unsupported at first

**Accept when** the adapter passes the conformance suite, a small safe Rust library is proved panic-free with at least one contract proved, and the spec language, store, server and database schema needed no changes. Record any that did: each is a leak in the boundary to fix.

### M10: Python adapter

- [ ] `adapters/python/`, for fully type-annotated functions
- [ ] Checks for unexpected exceptions
- [ ] Dynamic features and C extensions reported as unsupported

**Accept when** the adapter passes the conformance suite and one business-rule module has its contracts proved.

### M11: Go adapter

- [ ] `adapters/go/`, for sequential code
- [ ] Panic checks
- [ ] Goroutines and channels reported as unsupported

**Accept when** the adapter passes the conformance suite and one sequential package has its contracts proved.

## Risks

| Risk | Early sign | Response |
| --- | --- | --- |
| Anchors do not survive refactoring | Low survival rate in M1 | Improve matching; allow optional source annotations as a last resort |
| Memory proofs time out | M5 parser stalls | Switch the back end to Boogie |
| Checksum mixes bit-vectors and sums badly | M4 queries return *unknown* | Prove a helper lemma once, in Lean if needed |
| Specs are still hard to read | The M3 handwritten chapter disappoints | Change the language before building it |
| Moving release builds from GCC to Clang changes behavior, size or speed | Tests or benchmarks differ between the two | Keep GCC in CI until Clang matches; investigate each difference, since it may be hidden UB |
| Core fits C++ but not other languages | Handwritten M2 examples are awkward | Change Core before M3 builds on it |
| Generality slows the C++ work | Features built that no C++ milestone uses | Specify in the format, implement when needed |
| A wrong proof removes a check that was needed | An audit build traps | Turn the optimizer off, fix the engine, re-prove everything it affected |

## Open questions

- [x] Must someone other than the author approve a contract? Decided on 2026-12-25: no. Authors may approve their own, and reports flag it.
- [x] How do users sign in: local accounts, or an identity provider through OpenID Connect? Decided on 2026-12-25: local accounts, with passwords hashed by Argon2id.
- [x] Which minimaltcpip functions implement checksum, IPv4 parsing and sequence comparison? At commit `53dee45`: `internet_checksum` in `include/net_bytes.h`, `ipv4_header::parse` in `src/ipv4.cpp`, and the `tcp_sequence` comparison in `include/tcp.h`.
- [x] Does Concord’s Clang correlator contain code worth reusing in M1? Decided on 2026-12-24: no, M1 was written fresh.

## Working rules for Claude Code

Save this plan as `docs/PLAN.md` and copy these rules into `CLAUDE.md`.

1. Work on one milestone at a time, and stop for review when its acceptance checks pass.
2. Never modify the code being verified. Report suspected bugs instead.
3. Never report *proved* for a timeout, a crash or an unsupported construct.
4. Never weaken a contract, delete a broken-corpus case or raise a timeout to make a check pass. Ask.
5. Keep language-specific code inside its adapter, and keep C++ and Rust apart: they exchange files, not function calls. Avoid \`unsafe\` Rust outside the solver bindings. If the engine, spec language, store or server seems to need a special case for C++, stop and ask.
6. Do not start another language’s adapter before M5 passes.
7. Add a broken example and its corrected twin with every new engine or adapter feature.
8. Never record an approval on the user’s behalf.
9. Ask before changing Core, the spec syntax, database schema or trusted assumptions, or adding a dependency.
10. Look up LLVM and Z3 API details for the pinned versions; do not rely on memory.

One more rule for the optimizer: when any safety rule is in doubt, keep the check. A missed optimization is not a bug; a wrongly removed check is.

**First prompt**

```text
Read docs/PLAN.md. Implement milestone M0 only. First list the open
questions that affect M0 and ask me about them. Then propose the file
layout and pinned dependency versions, and wait for my approval before
writing code.
```
