# M5b results

Measured on 2026-12-25. `./build.sh release` repeats the measurements, and CI runs it. [FACTS.md](FACTS.md) explains the terms.

**The gain is real for the IPv4 parser and tiny for the project as a whole, so facts stay optional.** Clang already removes most needless checks once it has inlined a function.

## Acceptance

| | Result |
| --- | --- |
| IPv4 demo: assembly and code size | Below |
| IPv4 demo: timings on a Raspberry Pi | **Open.** The program is ready, but it has not run on one |
| Every removed check listed with its proof | 53 checks in 18 functions of minimaltcpip, in the report of the build |
| Every copy proved equivalent | 25 of 25 |
| Editing a function restores its checks | Tested for the function with the check, the caller, and a type that both use |
| Planted false fact | The audit build traps: in the small demo, and in 120 groups of minimaltcpip's own tests |
| Deliberately wrong copy | Refused by the equivalence proof |
| Audit builds of the projects' tests | No trap in 1,369 tests of minimaltcpip and 588 of minimalstdlib |

The tests were minimalstdlib's correctness and lock-free suites and all three configurations of minimaltcpip. They ran as AArch64 programs under QEMU.

## IPv4 parser

All builds use `-O2` with inlining, for the Cortex-A53.

| | Clang | Clang with facts | GCC 15.2 |
| --- | --- | --- | --- |
| Instructions for a 20-byte header | 243 | 192 (−21 %) | 195 |
| Instructions for a header with options | 315 | 264 (−16 %) | 301 |
| Instructions for a packet that is too short | 41 | 23 (−44 %) | 26 |
| Bytes of code in `ipv4.cpp` | 1,512 | 1,404 (−7 %) | 764 |

Instructions are counted under QEMU, include the checksum and a few for the loop around the call, and are not a measure of time.

Reading the two addresses shows the difference. Once the parser has tested the length of the header, no later field can lie outside of it. Before, Clang calls a function that tests this again, and has to keep the view in memory for it:

```asm
mov  x0, sp
mov  w1, #0xc
bl   minimaltcpip::byte_view::be32(unsigned long) const   // tests the length
mov  w20, w0
mov  x0, sp
mov  w1, #0x10
bl   minimaltcpip::byte_view::be32(unsigned long) const   // and again
```

With facts it reads the bytes where they are. This is the source address, without the instructions in between:

```asm
ldrb w13, [x25, #0xc]
ldrb w14, [x25, #0xd]
ldrb w16, [x25, #0xf]
ldrb w15, [x25, #0xe]
lsl  w13, w13, #24
orr  w13, w13, w14, lsl #16
orr  w14, w13, w16
orr  w14, w14, w15, lsl #8
```

The view no longer has to be in memory, so a packet that is too short is refused without touching the stack. The loop of the checksum is the same before and after, because Clang removes the checks there by itself.

The complete listings are in `build/release/ipv4-demo`. To time the builds, copy `ipv4_timing` from there to a Raspberry Pi with a 64-bit system and run it.

## The two projects

| | GCC 15.2 | Clang 23 | Clang with facts |
| --- | --- | --- | --- |
| minimaltcpip, bytes of code | 270,341 | 332,213 | 332,045 |
| minimalstdlib, bytes of code | 14,552 | 15,878 | no facts |
| Image for the bare metal, minimaltcpip | 283,641 | 344,580 | 344,516 |
| Tests | All pass but two | The same | The same |

- Code from Clang is 23 % larger for minimaltcpip, so GCC stays in CI.
- The projects have no linker script of their own. The images are linked by LLD with a small one, to see that nothing is missing. No runtime library of the compiler is needed.
- Of the 2,394 functions of minimaltcpip, 696 cannot be followed, 669 of them because of a call to something that has no usable program. 1,671 have no branch that a call decides.
- Exporting facts takes about 2 minutes for minimaltcpip and 9 seconds for minimalstdlib, on 8 processors.

## Found in the projects

Neither is a fault in the code that is shipped. Nothing was changed.

- **Two random tests of minimaltcpip fail on AArch64, and with Clang everywhere.** `FrameClassifierIpv6FuzzTests` and `NetworkStackIpv6FuzzTests` draw several random numbers in the arguments of one call. C++ leaves the order open: GCC for x86-64 uses another one than GCC for AArch64 and Clang. That is confirmed with a test of three lines. The two tests then see too few packets of some kind. They fail the same way with GCC and Clang, after the same number of checks. `targets/minimaltcpip.toml` lists the two messages; any other failure counts.
- **Clang 23 refuses to compile `lockfree_single_arena_resource.h`** where it is used with statistics. It calls a protected member of a base class as `this->extensions::memory_resource_statistics::…`, which GCC accepts. The tests are compiled with `-fno-access-control` for that reason.
