#!/usr/bin/env bash
# Builds and tests Stemma.
#
#   ./build.sh          everything
#   ./build.sh core     everything outside adapters/; needs no Clang or LLVM
#   ./build.sh cpp      the C++ adapter, and its exchange of packages with Rust
#   ./build.sh targets  compile the verified projects to IR; downloads them once
#
# Tools come from the dev container, or from tools/install-tools.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
source tools/versions.env

step() { printf '\n== %s\n' "$*"; }

core() {
  step "Rust: format, lints, licenses"
  cargo fmt --check
  cargo clippy --locked --workspace --all-targets -- -D warnings
  cargo deny --locked check --hide-inclusion-graph licenses bans sources

  step "Rust: tests, with a temporary PostgreSQL server"
  # Not local: the trap runs after this function has returned.
  bin="/usr/lib/postgresql/$POSTGRES_MAJOR/bin"
  scratch=$(mktemp -d)
  trap '"$bin/pg_ctl" -D "$scratch/data" -m immediate stop >/dev/null 2>&1 || true
        rm -rf "$scratch"' EXIT
  "$bin/initdb" -D "$scratch/data" -U stemma -A trust --no-sync >/dev/null
  # Reachable only through a socket in a private directory. Durability is off:
  # the data never outlives the tests.
  "$bin/pg_ctl" -D "$scratch/data" -l "$scratch/log" -w start >/dev/null \
    -o "-c listen_addresses='' -c unix_socket_directories='$scratch' -c fsync=off" ||
    { cat "$scratch/log" >&2; return 1; }
  DATABASE_URL="postgresql://stemma@localhost/postgres?host=$scratch" \
    cargo test --locked --workspace
}

cpp() {
  step "C++: format, build, tests"
  local llvm="/usr/lib/llvm-$LLVM_MAJOR/bin"
  "$llvm/clang-format" --dry-run --Werror \
    $(find adapters/cpp -name '*.cpp' -o -name '*.h')
  cmake -S adapters/cpp -B build/cpp -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_COMPILER="$llvm/clang++" -DCMAKE_PREFIX_PATH=/opt/protobuf
  cmake --build build/cpp
  ctest --test-dir build/cpp --output-on-failure

  step "C++ writes a package, Rust reads it"
  build/cpp/write_sample build/cpp/sample.corepkg
  cargo run --locked --quiet --bin stemma -- \
    package compare build/cpp/sample.corepkg tests/core/sample.core
}

targets() {
  step "Verified projects: compile_commands.json and IR"
  local name
  for name in minimalstdlib minimaltcpip; do
    adapters/cpp/target.py fetch "$name" --root build/checkouts
    echo "$name: $(adapters/cpp/target.py ir "$name" --root build/checkouts)"
  done
}

case "${1:-all}" in
  all) core; cpp; targets ;;
  core | cpp | targets) "$1" ;;
  *) sed -n '2,9p' "$0"; exit 1 ;;
esac
step "All checks passed"
