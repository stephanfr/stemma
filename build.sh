#!/usr/bin/env bash
# Builds and tests Stemma.
#
#   ./build.sh          everything
#   ./build.sh core     everything outside adapters/; needs no Clang or LLVM
#   ./build.sh cpp      the C++ adapter, and its exchange of packages with Rust
#   ./build.sh targets  compile and ingest the verified projects; downloads them once
#   ./build.sh history  replay their git history and report how anchors fare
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
  # The end-to-end tests run the programs themselves.
  cargo build --locked --workspace --bins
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
    -DCMAKE_CXX_COMPILER="$llvm/clang++" -DCMAKE_PREFIX_PATH="/opt/protobuf;/usr/lib/llvm-$LLVM_MAJOR"
  cmake --build build/cpp
  ctest --test-dir build/cpp --output-on-failure

  step "C++ writes a package, Rust reads it"
  build/cpp/write_sample build/cpp/sample.corepkg
  cargo run --locked --quiet --bin stemma -- \
    package compare build/cpp/sample.corepkg tests/core/sample.core

  step "Ingest, show and anchors, on a small project"
  adapters/cpp/test/ingest_test.py target/debug/stemma "$PWD/build/cpp/stemma-adapter-cpp" "$llvm/clang++"

  step "Conformance suite, check, replay and diff, on the corpus"
  cargo build --locked --quiet --release --bin stemma
  adapters/cpp/test/check_test.py target/release/stemma "$PWD/build/cpp/stemma-adapter-cpp" "$llvm/clang++" 1000000
}

# Every contract in a chapter about minimaltcpip is proved: so many of them.
proved_chapter() {
  local out=build/targets/minimaltcpip
  { target/release/stemma check --cross-check --spec "docs/chapters/$1.md" \
    "$out/minimaltcpip.corepkg" || [ $? = 1 ]; } | tee "$out/contracts.txt"
  [ "$(grep -c '^proved ' "$out/contracts.txt")" = "$2" ]
  ! grep -Eq '^(refuted|unknown|unsupported) |counts only if' "$out/contracts.txt"
}

targets() {
  step "Verified projects: IR, packages and source lines"
  cargo build --locked --quiet --release --bin stemma
  local name out
  for name in minimalstdlib minimaltcpip; do
    out="build/targets/$name"
    adapters/cpp/target.py fetch "$name" --root build/checkouts
    echo "$name: $(adapters/cpp/target.py ir "$name" --root build/checkouts)"
    adapters/cpp/target.py config "$name" --root build/checkouts
    target/release/stemma ingest --adapter build/cpp/stemma-adapter-cpp \
      --config "$out/ingest.json" --out "$out/$name.corepkg" --listing "$out/$name.listing"
    target/release/stemma show --coverage --at-least 95 \
      --package "$out/$name.corepkg" --listing "$out/$name.listing"
    # Most functions are unsupported until M5, so only the count of the others
    # says something. None may be refuted or unknown.
    { target/release/stemma check --cross-check "$out/$name.corepkg" || [ $? = 1 ]; } |
      tee "$out/check.txt"
    grep -q ' proved, 0 refuted, 0 unknown, ' "$out/check.txt"
    if [ "$name" = minimaltcpip ]; then
      # The chapters are about this code, so each of their contracts is proved.
      proved_chapter sequence-numbers 5
      proved_chapter internet-checksum 3
      # Padding with a one instead of a zero is a wrong chapter, and refuted.
      sed 's/ else 0)$/ else 1)/' docs/chapters/internet-checksum.md >"$out/wrong.md"
      if cmp -s docs/chapters/internet-checksum.md "$out/wrong.md"; then return 1; fi
      { target/release/stemma check --cross-check --spec "$out/wrong.md" \
        "$out/$name.corepkg" || [ $? = 1 ]; } >"$out/contracts.txt"
      grep '^refuted .*checksum_add' "$out/contracts.txt"
    fi
  done
}

history() {
  step "Verified projects: anchors through their git history"
  cargo build --locked --quiet --release --bin stemma
  local name first pin
  for name in minimalstdlib minimaltcpip; do
    adapters/cpp/target.py fetch-history "$name" --root build/history
    pin=$(sed -n "s/^$name = \"\(.*\)\"/\1/p" "targets/$name.toml")
    first=$(git -C "build/history/$name" rev-list --first-parent "$pin" | tail -1)
    target/release/stemma anchors --history "$first..$pin" --repository "build/history/$name" \
      --adapter build/cpp/stemma-adapter-cpp \
      --configure "$PWD/adapters/cpp/target.py history-config $name --root $PWD/build/history" \
      --work "build/anchors/$name" --details "build/anchors/$name.tsv" 2>"build/anchors-$name.log" ||
      { tail -20 "build/anchors-$name.log" >&2; return 1; }
  done
}

case "${1:-all}" in
  all) core; cpp; targets; history ;;
  core | cpp | targets | history) "$1" ;;
  *) sed -n '2,10p' "$0"; exit 1 ;;
esac
step "All checks passed"
