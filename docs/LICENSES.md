# Dependency licenses

Stemma is released under the MIT license. Everything it is built from or linked with allows that. This list covers what Stemma uses directly.

## Rust libraries

`cargo deny` checks every Rust dependency, direct and indirect, on each build. [deny.toml](../deny.toml) lists the accepted licenses: MIT, Apache-2.0, BSD-3-Clause, Unicode-3.0 and Zlib. A dependency under any other license fails the build.

## Linked into Stemma's programs

| Component | License | Used by |
| --- | --- | --- |
| Z3 | MIT | `crates/solver` |
| Protocol Buffers for C++ | BSD-3-Clause | `adapters/cpp` |
| Abseil, part of Protocol Buffers | Apache-2.0 | `adapters/cpp` |
| LLVM and Clang (from M1) | Apache-2.0 with LLVM exceptions | `adapters/cpp`, `adapters/cpp-opt` |
| GCC runtime libraries | GPL-3.0 with the Runtime Library Exception, which permits this use | C++ code and Z3 |

## Run as separate programs

These are neither linked into Stemma nor distributed with it.

| Program | License |
| --- | --- |
| cvc5, in the build without GPL components | BSD-3-Clause, with bundled libraries under their own licenses |
| PostgreSQL | PostgreSQL License |
| QEMU, Ubuntu's AArch64 GCC and Arm's GCC toolchain, for tests | GPL |
| Playwright with its Python packages, for tests | Apache-2.0, MIT, PSF-2.0 |
| Chromium, for tests | BSD-3-Clause, with bundled libraries under their own licenses |
| CppUTest, linked with the projects' own tests | BSD-3-Clause |

## If Stemma is distributed as binaries

The Apache-2.0 and BSD licenses require their notices to be shipped along. The Rust part of that list can be generated from the lock file. Nothing is distributed yet, so this has not been set up.
