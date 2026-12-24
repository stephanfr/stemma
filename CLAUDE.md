# Working rules

The plan is `docs/PLAN.md`. Tool versions are pinned in `tools/versions.env` and `rust-toolchain.toml`.

1. Work on one milestone at a time, and stop for review when its acceptance checks pass.
2. Never modify the code being verified. Report suspected bugs instead.
3. Never report *proved* for a timeout, a crash or an unsupported construct.
4. Never weaken a contract, delete a broken-corpus case or raise a timeout to make a check pass. Ask.
5. Keep language-specific code inside its adapter, and keep C++ and Rust apart: they exchange files, not function calls. Avoid `unsafe` Rust outside the solver bindings. If the engine, spec language, store or server seems to need a special case for C++, stop and ask.
6. Do not start another language’s adapter before M5 passes.
7. Add a broken example and its corrected twin with every new engine or adapter feature.
8. Never record an approval on the user’s behalf.
9. Ask before changing Core, the spec syntax, database schema or trusted assumptions, or adding a dependency.
10. Look up LLVM and Z3 API details for the pinned versions; do not rely on memory.

One more rule for the optimizer: when any safety rule is in doubt, keep the check. A missed optimization is not a bug; a wrongly removed check is.
