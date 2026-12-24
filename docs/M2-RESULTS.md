# M2 results

Measured on 2026-12-24. `./build.sh cpp` and `./build.sh targets` repeat the measurements, and CI runs them. The memory experiment was thrown away, as planned.

## Acceptance

| | Result |
| --- | --- |
| Broken C++ functions | 29 of 29 refuted, each by the expected check |
| Corrected twins | 29 of 29 proved, by Z3 and cvc5 |
| Counterexamples, run as compiled AArch64 code | All fail the same check |
| Counterexamples written as C++ tests | 35 written. 33 trap. The other two read an uninitialized variable, for which Clang has no check |
| Unsupported code | 17 of 17 functions reported, none proved |
| Differential test | 1,000,038 random inputs for 65 functions, no mismatch |
| Handwritten Rust, Python and Go | Broken versions refuted, corrected ones proved, with no code for these languages in the engine |

- Core needed no change.
- The differential test compares three things: Core in the interpreter, the machine code with checks, and the machine code optimized with `-O2` without checks.
- To see whether the suite notices mistakes in the adapter, two were planted: an arithmetic shift translated as a logical one, and no check for uninitialized reads. It found both, the first only through the differential test.

## The two projects

| | minimalstdlib | minimaltcpip |
| --- | --- | --- |
| Translated and proved | 1 | 39 |
| Refuted or unknown | 0 | 0 |
| Functions with a gap | 1,994 | 2,703 |

Almost every function there uses a pointer, a reference or `this`, so this is as expected before M5. The 40 include `rotl`, `tcp_receive_buffer::before` and the ICMP error classification.

## Memory experiment

The checksum loop and the IPv4 header parser of minimaltcpip were written in Core by hand, which fits as it is. Their proof conditions were then written for both solvers, with a limit of 10 seconds. Each had a broken variant, which was found in under a second.

| Proof condition | Z3 | cvc5 |
| --- | --- | --- |
| Checksum loop: accesses in bounds and initialized | 1.1 s | no answer |
| Checksum loop: the sum stays in range | 0.3 s | 0.0 s |
| Checksum loop: the sum is right, as integers with `mod` | timeout | timeout |
| … as 64-bit numbers with `urem` | timeout | timeout |
| … as 64-bit numbers with the quotient as a witness | 0.6 s | 1.1 s |
| … split into a step on bits and a step on integers | 0.1 s | 0.1 s |
| IPv4 header: all loads, initialized bytes given by a quantifier | timeout | no answer |
| … each load in a query of its own | 0.1 s | no answer |
| … all loads, initialized bytes given as a range | 0.9 s | 1.6 s |
| IPv4 header: the payload lies in the packet | 0.8 s | 0.7 s |
| Ten fields written, packet unchanged: a map of regions | 0.0 s | 6.4 s |
| … one flat memory with addresses | timeout | timeout |

**Recommendation: keep our own back end.** What decides between milliseconds and a timeout is how a condition is stated, and Boogie would hand Z3 the same conditions. M4 and M5 should therefore:

1. keep regions apart as a map from region to bytes, never as one flat memory
2. describe initialized memory by ranges, without quantifiers where possible
3. send each check as a query of its own
4. let a proof give a witness for `mod`, or split a statement into a bit-level and an integer-level step

The checkpoint after M5 stays: if our engine cannot do the parser, the back end changes to Boogie.

## Findings

- **Mixing bit-vectors with mathematical integers is slow.** The Rust and Go examples first stated their results with `uint(…)` and timed out. In 33 and 16 bits, which say the same, they take milliseconds. Contracts in M3 will be written with mathematical integers, so the engine should turn them into wide enough bit-vectors itself.
- **Wide multiplications are slow too.** Overflow of a product is now tested with only as many bits as the operands need.
- **Clang folds constants early.** `INT_MAX + 1` leaves no trace of the overflow in plain IR. Only the sanitizer's version shows it.

## Known limits

- An enumeration without a fixed underlying type can hold values that C++ does not allow. As a parameter it is a gap, until a contract can rule them out.
- A project could test for the sanitizer with `__has_feature` and compile other code under it. That would not be noticed.
- `run` executes only AArch64 code.
