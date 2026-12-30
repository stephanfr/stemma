#!/usr/bin/env bash
# Builds and tests Stemma.
#
#   ./build.sh          everything
#   ./build.sh core     everything outside adapters/; needs no Clang or LLVM
#   ./build.sh browser  the browser application, with two people in a real browser
#   ./build.sh cpp      the C++ adapter, and its exchange of packages with Rust
#   ./build.sh targets  compile and ingest the verified projects; downloads them once
#   ./build.sh history  replay their git history and report how anchors fare
#   ./build.sh release  release builds of the projects, without checks that are proved needless
#
#   ./build.sh quick FUNCTION [SECONDS]
#                       only this function of minimaltcpip, with Z3 alone and in 60 seconds
#                       at most. Not what its proof relies on, so it is no replacement for
#                       `targets`.
#
# Tools come from the dev container, or from tools/install-tools.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
source tools/versions.env

# Each step says how long the one before it took, and the end lists them all.
stage="" times=()
step() {
  if [ -n "$stage" ]; then
    times+=("$(printf '%6d s  %s' $((SECONDS - since)) "$stage")")
    echo "($((SECONDS - since)) s)"
  fi
  stage=$* since=$SECONDS
  printf '\n== %s\n' "$stage"
}

core() {
  step "Rust: format, lints, licenses"
  cargo fmt --check
  cargo clippy --locked --workspace --all-targets -- -D warnings
  cargo deny --locked check --hide-inclusion-graph licenses bans sources

  step "Rust: tests, with a temporary PostgreSQL server"
  # The end-to-end tests run the programs themselves.
  cargo build --locked --workspace --bins
  postgres
  cargo test --locked --workspace
}

# Starts a server that ends with this script, and sets DATABASE_URL to it. One
# that is set already may be somebody's real database.
postgres_runs=no
postgres() {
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
  export DATABASE_URL="postgresql://stemma@localhost/postgres?host=$scratch"
  postgres_runs=yes
}

browser() {
  step "The browser application, used by several people"
  cargo build --locked --workspace --bins
  [ "$postgres_runs" = yes ] || postgres
  tests/browser/app_test.py target/debug
}

adapter() {
  local llvm="/usr/lib/llvm-$LLVM_MAJOR"
  cmake -S adapters/cpp -B build/cpp -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_COMPILER="$llvm/bin/clang++" -DCMAKE_PREFIX_PATH="/opt/protobuf;$llvm"
  cmake --build build/cpp
}

cpp() {
  step "C++: format, build, tests"
  local llvm="/usr/lib/llvm-$LLVM_MAJOR/bin"
  "$llvm/clang-format" --dry-run --Werror \
    $(find adapters/cpp adapters/cpp-opt -name '*.cpp' -o -name '*.h')
  adapter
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

  step "Facts for release builds, on a small file"
  adapters/cpp-opt/test/facts_test.py target/release/stemma build/cpp "$llvm/clang++"
}

# Compiles and ingests a verified project.
ingest() {
  local name=$1 out=build/targets/$1
  adapters/cpp/target.py fetch "$name" --root build/checkouts
  echo "$name: $(adapters/cpp/target.py ir "$name" --root build/checkouts)"
  adapters/cpp/target.py config "$name" --root build/checkouts
  target/release/stemma ingest --adapter build/cpp/stemma-adapter-cpp \
    --config "$out/ingest.json" --out "$out/$name.corepkg" --listing "$out/$name.listing"
}

# The chapters that are checked together. The ring that two tasks use at once,
# the flag to wake one of them, and the buffers around both:
buffers=(tcp-send-buffer tcp-receive-buffer byte-ring wake-flag ipv4-header internet-checksum)
connection=(sequence-numbers ipv4-header internet-checksum
  tcp-segment tcp-connection tcp-connection-parts tcp-requirements
  tcp-send-buffer tcp-receive-buffer byte-ring wake-flag)

quick() {
  local function=${1:?which function?} seconds=${2:-60} group=("${connection[@]}") specs=()
  local package=build/targets/minimaltcpip/minimaltcpip.corepkg chapter
  for chapter in "${buffers[@]}"; do
    if grep "^contract " "docs/chapters/$chapter.md" | grep -F -- "$function" >/dev/null; then
      group=("${buffers[@]}")
    fi
  done
  step "Only $function: what it relies on is not checked"
  cargo build --locked --quiet --release --bin stemma
  if [ ! -x build/cpp/stemma-adapter-cpp ] ||
    [ -n "$(find adapters/cpp schema -newer build/cpp/stemma-adapter-cpp \
      \( -name '*.cpp' -o -name '*.h' -o -name '*.txt' -o -name '*.proto' \) -print -quit)" ]; then
    adapter
  fi
  if [ ! -f "$package" ] ||
    [ -n "$(find build/cpp/stemma-adapter-cpp targets tools/versions.env -newer "$package" -type f -print -quit)" ]; then
    ingest minimaltcpip
  fi
  for chapter in "${group[@]}"; do specs+=(--spec "docs/chapters/$chapter.md"); done
  if ! target/release/stemma check --only --times --within "$seconds" "${specs[@]}" \
    "$package" "$function"; then
    echo "Not proved." >&2
    exit 1
  fi
  echo "This was a quick check. Only ./build.sh targets proves everything that it relies on."
}

# Every contract in some chapters about minimaltcpip is proved: so many of them,
# by both solvers or by Z3 alone.
proved_chapters() {
  local out=build/targets/minimaltcpip solvers=$1 wanted=$2 specs=()
  shift 2
  if [ "$solvers" = both ]; then specs+=(--cross-check); fi
  for chapter in "$@"; do specs+=(--spec "docs/chapters/$chapter.md"); done
  { target/release/stemma check --contracts --times "${specs[@]}" \
    "$out/minimaltcpip.corepkg" || [ $? = 1 ]; } | tee "$out/contracts.txt"
  [ "$(grep -c '^proved ' "$out/contracts.txt")" = "$wanted" ]
  ! grep -Eq '^(refuted|unknown|unsupported) |counts only if' "$out/contracts.txt"
}

# A chapter that is wrong on purpose is refuted: the change, the chapter, the
# function, and other chapters that it needs.
wrong_chapter() {
  local out=build/targets/minimaltcpip change=$1 chapter=docs/chapters/$2.md function=$3 specs=()
  shift 3
  for other in "$@"; do specs+=(--spec "docs/chapters/$other.md"); done
  sed "$change" "$chapter" >"$out/wrong.md"
  if cmp -s "$chapter" "$out/wrong.md"; then return 1; fi
  { target/release/stemma check --cross-check --spec "$out/wrong.md" "${specs[@]}" \
    "$out/minimaltcpip.corepkg" "$function" || [ $? = 1 ]; } >"$out/contracts.txt"
  grep "^refuted .*$function" "$out/contracts.txt"
}

targets() {
  step "Verified projects: IR, packages and source lines"
  cargo build --locked --quiet --release --bin stemma
  local name out
  for name in minimalstdlib minimaltcpip; do
    out="build/targets/$name"
    ingest "$name"
    target/release/stemma show --coverage --at-least 95 \
      --package "$out/$name.corepkg" --listing "$out/$name.listing"
    step "Verified projects: all functions of $name"
    # A function that takes objects is checked for all valid ones, and often
    # needs a contract to say more. No other may be refuted or unknown but these:
    # `after` overflows if the clock is about to, in 292 million years, and
    # `interface_set::only` needs a number below 32, which its callers give it.
    { target/release/stemma check --cross-check --times "$out/$name.corepkg" || [ $? = 1 ]; } >"$out/check.txt"
    sed -n '/^[0-9]* proved, /,$p' "$out/check.txt"
    awk '/^refuted +minimaltcpip::(\(anonymous namespace\)::after|interface_set::only)$/ { next }
         /^(refuted|unknown) / { getline next_line
           if (next_line !~ /has no contract, so this is about all valid/) { print; bad = 1 } }
         END { exit bad }' "$out/check.txt"
    if [ "$name" = minimaltcpip ]; then
      step "Verified projects: the chapters about $name"
      # The chapters are about this code, so each of their contracts is proved.
      proved_chapters both 5 sequence-numbers
      proved_chapters both 9 ipv4-header internet-checksum
      # The buffers are by Z3 alone.
      proved_chapters z3 46 "${buffers[@]}"
      # cvc5 cannot answer most of the questions about a whole connection. This
      # also reports how each requirement of RFC 9293 stands.
      proved_chapters z3 76 "${connection[@]}"
      step "Verified projects: chapters that are wrong on purpose"
      # Padding with a one instead of a zero.
      wrong_chapter 's/ else 0)$/ else 1)/' internet-checksum checksum_add
      # The time to live is one byte further on.
      wrong_chapter 's/ttl_) == data\[8\]/ttl_) == data[7]/' ipv4-header ipv4_header::parse internet-checksum
      # The protocol is missing in the pseudo-header.
      wrong_chapter 's/ + protocol + length$/ + length/' tcp-segment ip_pseudo_header_sum \
        ipv4-header internet-checksum
      # There may be less in the ring than the consumer gives up.
      wrong_chapter 's/(\(this.start == old this.start + length\) or .*)$/\1/' byte-ring byte_ring::consume \
        ipv4-header internet-checksum
      # The first piece would not be what was asked for.
      wrong_chapter 's/== this.data\[this.start + offset \.\. this.start + offset + /== this.data[this.start .. this.start + /' \
        byte-ring byte_ring::pieces ipv4-header internet-checksum
      # Nobody said that the consumer may give up places.
      wrong_chapter 's/^  consumer changes start_, read_/  consumer changes read_/' byte-ring byte_ring::consume \
        ipv4-header internet-checksum
      # Nobody said that the bytes are there before the end is moved past them.
      wrong_chapter '/^  requires holds(this.data/d' byte-ring byte_ring::extend ipv4-header internet-checksum
      # The buffer would never be sealed.
      wrong_chapter 's/(not r or uint32(this.ring_.end_) >= 2^31)/not r/' tcp-send-buffer \
        tcp_send_buffer::sealed byte-ring wake-flag ipv4-header internet-checksum
      # Somebody would always be waiting.
      wrong_chapter 's/ or nobody_waits(this.set_, true)//' wake-flag wake_flag::take
      # A finished stream could go on.
      wrong_chapter 's/uint32(finished_) == 1 or/uint32(finished_) == 0 or/' tcp-receive-buffer \
        tcp_receive_buffer::finish byte-ring wake-flag ipv4-header internet-checksum
      # The ranges of a new buffer have values, but not the padding after them.
      wrong_chapter 's/elements_ + 96, 20)/elements_ + 96, 24)/' tcp-receive-buffer \
        tcp_receive_buffer::tcp_receive_buffer byte-ring wake-flag ipv4-header internet-checksum
      # A ring that is sealed takes nothing, even if there is room.
      wrong_chapter 's/uint64(n) == uint64(bytes.length_) or uint32(this.end_) >= 2^31 or offset/uint64(n) == uint64(bytes.length_) or offset/' \
        byte-ring byte_ring::put_past_end ipv4-header internet-checksum
      # A FIN in FIN-WAIT-1 would end the connection before ours is acknowledged.
      wrong_chapter 's/fin_wait_1 then closing/fin_wait_1 then time_wait/' tcp-connection close_peers_side \
        sequence-numbers ipv4-header internet-checksum tcp-connection-parts \
        tcp-send-buffer tcp-receive-buffer byte-ring wake-flag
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

release() {
  step "Release builds: facts about the verified projects"
  adapter >/dev/null
  cargo build --locked --quiet --release --bin stemma
  local name out suites=adapters/cpp-opt/test/suites.py
  for name in minimalstdlib minimaltcpip; do
    out="build/release/$name" specs=()
    adapters/cpp/target.py fetch "$name" --root build/checkouts
    adapters/cpp/target.py release-config "$name" --root build/checkouts
    if [ "$name" = minimaltcpip ]; then
      for chapter in sequence-numbers ipv4-header internet-checksum; do
        specs+=(--spec "docs/chapters/$chapter.md")
      done
    fi
    target/release/stemma facts export --adapter build/cpp/stemma-adapter-cpp \
      --config "$out/ingest.json" --out "$out/facts" --work "$out/work" "${specs[@]}" >"$out/facts.txt"
    grep -E '^[0-9]+ (functions|branches) ' "$out/facts.txt"
  done
  grep -q '^in _ZN12minimaltcpip11ipv4_header5parseEN6minstd9byte_viewE$' build/release/minimaltcpip/facts.txt

  step "Release builds: the projects' own tests, with Clang and GCC"
  # Nothing is decided in minimalstdlib, so its audit build is the plain one.
  for name in minimalstdlib minimaltcpip; do
    "$suites" "$name" --root build/checkouts --compiler gcc
    "$suites" "$name" --root build/checkouts --compiler clang --facts "build/release/$name/facts" --audit
  done
  "$suites" minimaltcpip --root build/checkouts --compiler clang
  "$suites" minimaltcpip --root build/checkouts --compiler clang --facts build/release/minimaltcpip/facts
  target/release/stemma facts report --facts build/release/minimaltcpip/facts \
    build/release/minimaltcpip/clang-facts/reports >build/release/minimaltcpip/report.txt
  tail -2 build/release/minimaltcpip/report.txt

  step "Release builds: the IPv4 parser"
  adapters/cpp-opt/test/ipv4_demo.py --root build/checkouts --facts build/release/minimaltcpip/facts
}

case "${1:-all}" in
  all) core; browser; cpp; targets; history; release ;;
  core | browser | cpp | targets | history | release) "$1" ;;
  quick) shift; quick "$@"; exit ;;
  *) sed -n '2,15p' "$0"; exit 1 ;;
esac
step "All checks passed"
printf '%s\n' "${times[@]}"
