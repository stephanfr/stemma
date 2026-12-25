#!/usr/bin/env bash
# Installs pinned tools on Ubuntu 24.04, x86-64. Run as root.
# Usage: install-tools.sh <group>...
#   base      compiler, CMake, download tools
#   rust      Rust and cargo-deny
#   solvers   Z3 and cvc5
#   postgres  PostgreSQL server and client
#   protobuf  Protocol Buffers for C++, into /opt/protobuf (built from source)
#   cpp       LLVM/Clang, the AArch64 cross-compiler and QEMU
#   release   Arm's bare-metal GCC and CppUTest for AArch64 Linux, into /opt;
#             needs cpp. Only for tests of release builds
#   browser   Playwright and Chromium without a window, into /opt/playwright.
#             Only for tests of the browser application
# Only adapters/ needs protobuf, cpp and release.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/versions.env"
source /etc/os-release
[[ "$VERSION_ID" == 24.04 && $(uname -m) == x86_64 ]] ||
  { echo "install-tools.sh supports Ubuntu 24.04 on x86-64 only" >&2; exit 1; }

export DEBIAN_FRONTEND=noninteractive
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

apt_install() {
  apt-get update -qq
  apt-get install -y -qq --no-install-recommends "$@"
}

fetch() { # url sha256 file
  curl -fsSL --retry 3 -o "$3" "$1"
  echo "$2  $3" | sha256sum -c --quiet -
}

expect() { # name wanted-prefix actual
  [[ "$3" == "$2" || "$3" == "$2".* ]] || { echo "$1: expected $2, got $3" >&2; exit 1; }
  echo "$1 $3"
}

install_base() {
  apt_install build-essential ca-certificates cmake curl git ninja-build pkg-config \
    python3 unzip xz-utils
}

install_rust() {
  export RUSTUP_HOME=/usr/local/rustup CARGO_HOME=/usr/local/cargo
  local toolchain
  toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$here/../rust-toolchain.toml")
  fetch "https://static.rust-lang.org/rustup/archive/$RUSTUP_VERSION/x86_64-unknown-linux-gnu/rustup-init" \
    "$RUSTUP_SHA256" "$tmp/rustup-init"
  chmod +x "$tmp/rustup-init"
  "$tmp/rustup-init" -y -q --no-modify-path --profile minimal --default-toolchain "$toolchain" \
    -c clippy -c rustfmt -c rust-src -c rust-analyzer
  local deny="cargo-deny-$CARGO_DENY_VERSION-x86_64-unknown-linux-musl"
  fetch "https://github.com/EmbarkStudios/cargo-deny/releases/download/$CARGO_DENY_VERSION/$deny.tar.gz" \
    "$CARGO_DENY_SHA256" "$tmp/deny.tar.gz"
  tar -xzf "$tmp/deny.tar.gz" -C "$tmp"
  install -m 755 "$tmp/$deny/cargo-deny" "$CARGO_HOME/bin/"
  chmod -R a+rwX "$RUSTUP_HOME" "$CARGO_HOME"
  expect rustc "$toolchain" "$("$CARGO_HOME/bin/rustc" --version | cut -d' ' -f2)"
}

install_solvers() {
  fetch "$Z3_URL" "$Z3_SHA256" "$tmp/z3.zip"
  unzip -q "$tmp/z3.zip" -d "$tmp/z3"
  install -m 755 "$(find "$tmp/z3" -type f -name z3)" /usr/local/bin/z3
  install -m 755 "$(find "$tmp/z3" -type f -name 'libz3.so*' | head -1)" /usr/local/lib/libz3.so
  install -m 644 "$tmp"/z3/z3/include/*.h /usr/local/include/
  ldconfig
  expect z3 "$Z3_VERSION" "$(z3 --version | cut -d' ' -f3)"

  fetch "https://github.com/cvc5/cvc5/releases/download/cvc5-$CVC5_VERSION/cvc5-Linux-x86_64-static.zip" \
    "$CVC5_SHA256" "$tmp/cvc5.zip"
  unzip -q "$tmp/cvc5.zip" -d "$tmp/cvc5"
  install -m 755 "$(find "$tmp/cvc5" -type f -path '*/bin/cvc5')" /usr/local/bin/cvc5
  expect cvc5 "$CVC5_VERSION" "$(cvc5 --version | awk 'NR == 1 {print $2}')"
}

install_postgres() {
  fetch https://www.postgresql.org/media/keys/ACCC4CF8.asc "$POSTGRES_KEY_SHA256" /usr/share/keyrings/pgdg.asc
  echo "deb [signed-by=/usr/share/keyrings/pgdg.asc] https://apt.postgresql.org/pub/repos/apt noble-pgdg main" \
    > /etc/apt/sources.list.d/pgdg.list
  # Tests start their own temporary server, so no system-wide one is created.
  mkdir -p /etc/postgresql-common
  echo "create_main_cluster = false" > /etc/postgresql-common/createcluster.conf
  apt-get update -qq
  local version
  version=$(apt-cache madison "postgresql-$POSTGRES_MAJOR" | awk '{print $3}' |
    grep -m1 "^${POSTGRES_VERSION//./\\.}-") ||
    { echo "PostgreSQL $POSTGRES_VERSION is not available" >&2; exit 1; }
  apt-get install -y -qq --no-install-recommends "postgresql-$POSTGRES_MAJOR=$version"
  expect postgres "$POSTGRES_VERSION" \
    "$("/usr/lib/postgresql/$POSTGRES_MAJOR/bin/postgres" --version | awk '{print $3}')"
}

install_protobuf() {
  fetch "https://github.com/protocolbuffers/protobuf/releases/download/v$PROTOBUF_VERSION/protobuf-$PROTOBUF_VERSION.tar.gz" \
    "$PROTOBUF_SHA256" "$tmp/protobuf.tar.gz"
  tar -xzf "$tmp/protobuf.tar.gz" -C "$tmp"
  cmake -S "$tmp/protobuf-$PROTOBUF_VERSION" -B "$tmp/build" -G Ninja \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_STANDARD=20 -DCMAKE_POSITION_INDEPENDENT_CODE=ON \
    -DCMAKE_INSTALL_PREFIX=/opt/protobuf -Dprotobuf_FORCE_FETCH_DEPENDENCIES=ON \
    -Dprotobuf_WITH_ZLIB=OFF -DABSL_PROPAGATE_CXX_STD=ON > "$tmp/configure.log" ||
    { cat "$tmp/configure.log" >&2; exit 1; }
  ninja -C "$tmp/build" -j "${BUILD_JOBS:-$(nproc)}" --quiet install
  expect protoc "$PROTOBUF_VERSION" "$(/opt/protobuf/bin/protoc --version | cut -d' ' -f2)"
}

install_cpp() {
  fetch https://apt.llvm.org/llvm-snapshot.gpg.key "$LLVM_KEY_SHA256" /usr/share/keyrings/llvm.asc
  echo "deb [signed-by=/usr/share/keyrings/llvm.asc] https://apt.llvm.org/noble llvm-toolchain-noble-$LLVM_MAJOR main" \
    > /etc/apt/sources.list.d/llvm.list
  apt_install "clang-$LLVM_MAJOR" "llvm-$LLVM_MAJOR-dev" "libclang-$LLVM_MAJOR-dev" \
    "clang-format-$LLVM_MAJOR" "lld-$LLVM_MAJOR" g++-aarch64-linux-gnu qemu-user
  expect clang "$LLVM_VERSION" "$("/usr/lib/llvm-$LLVM_MAJOR/bin/llvm-config" --version)"
}

install_release() {
  local arm="arm-gnu-toolchain-$ARM_GCC_VERSION-x86_64-aarch64-none-elf"
  fetch "https://developer.arm.com/-/media/Files/downloads/gnu/$ARM_GCC_VERSION/binrel/$arm.tar.xz" \
    "$ARM_GCC_SHA256" "$tmp/arm.tar.xz"
  rm -rf "/opt/$arm"
  tar -xJf "$tmp/arm.tar.xz" -C /opt --no-same-owner
  expect aarch64-none-elf-gcc "${ARM_GCC_VERSION%.rel*}" \
    "$("/opt/$arm/bin/aarch64-none-elf-gcc" -dumpfullversion)"

  # The verified projects are tested as AArch64 programs, under QEMU.
  fetch "https://github.com/cpputest/cpputest/releases/download/v$CPPUTEST_VERSION/cpputest-$CPPUTEST_VERSION.tar.gz" \
    "$CPPUTEST_SHA256" "$tmp/cpputest.tar.gz"
  tar -xzf "$tmp/cpputest.tar.gz" -C "$tmp"
  cmake -S "$tmp/cpputest-$CPPUTEST_VERSION" -B "$tmp/cpputest" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_POLICY_VERSION_MINIMUM=3.5 -DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64 \
    -DCMAKE_C_COMPILER=aarch64-linux-gnu-gcc -DCMAKE_CXX_COMPILER=aarch64-linux-gnu-g++ \
    -DCMAKE_INSTALL_PREFIX=/opt/cpputest-aarch64 -DTESTS=OFF > "$tmp/configure.log" 2>&1 ||
    { cat "$tmp/configure.log" >&2; exit 1; }
  ninja -C "$tmp/cpputest" --quiet install
  echo "cpputest $CPPUTEST_VERSION"
}

install_browser() {
  # What the browser is linked with, and one font.
  apt_install python3 unzip fontconfig fonts-dejavu-core libasound2t64 libatk-bridge2.0-0t64 \
    libatk1.0-0t64 libatspi2.0-0t64 libdbus-1-3 libgbm1 libnspr4 libnss3 libx11-6 libxcb1 \
    libxcomposite1 libxdamage1 libxext6 libxfixes3 libxkbcommon0 libxrandr2
  rm -rf /opt/playwright
  mkdir -p /opt/playwright/python
  fetch "$PLAYWRIGHT_URL" "$PLAYWRIGHT_SHA256" "$tmp/playwright.whl"
  fetch "$GREENLET_URL" "$GREENLET_SHA256" "$tmp/greenlet.whl"
  fetch "$PYEE_URL" "$PYEE_SHA256" "$tmp/pyee.whl"
  fetch "$TYPING_EXTENSIONS_URL" "$TYPING_EXTENSIONS_SHA256" "$tmp/typing_extensions.whl"
  local wheel shell=chrome-headless-shell-linux64
  for wheel in playwright greenlet pyee typing_extensions; do
    unzip -q "$tmp/$wheel.whl" -d /opt/playwright/python
  done
  chmod a+x /opt/playwright/python/playwright/driver/node
  fetch "https://cdn.playwright.dev/builds/cft/$CHROMIUM_VERSION/linux64/$shell.zip" \
    "$CHROMIUM_SHA256" "$tmp/chromium.zip"
  unzip -q "$tmp/chromium.zip" -d "$tmp/chromium"
  mv "$tmp/chromium/$shell" /opt/playwright/chromium
  chmod -R a+rX /opt/playwright
  expect playwright "$PLAYWRIGHT_VERSION" \
    "$(/opt/playwright/python/playwright/driver/node /opt/playwright/python/playwright/driver/package/cli.js --version | awk '{print $2}')"
  expect chromium "$CHROMIUM_VERSION" \
    "$(/opt/playwright/chromium/chrome-headless-shell --version | grep -oE '[0-9.]+[0-9]' | head -1)"
}

[[ $# -gt 0 ]] || { sed -n '2,15p' "$0"; exit 1; }
for group in "$@"; do
  case "$group" in
    base|rust|solvers|postgres|protobuf|cpp|release|browser) "install_$group" ;;
    *) echo "unknown group: $group" >&2; exit 1 ;;
  esac
done
