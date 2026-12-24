# M1 results

Measured on 2026-12-24 at the commits pinned in `targets/`. `./build.sh targets` and `./build.sh history` repeat the measurements, and CI runs them.

## Source lines

| | minimalstdlib | minimaltcpip |
| --- | --- | --- |
| Compiled functions | 155 | 4,380 |
| Instructions, without debug records | 4,111 | 101,499 |
| Have a source line | 99.8% | 99.8% |
| … recorded by Clang | 76.7% | 71.4% |
| … made up by Clang, given the nearest line and flagged | 23.0% | 28.4% |
| Have none | 10 | 180 |

- The flagged ones are storage for variables and temporaries, saving parameters on entry, clean-up after `return`, and implicit jumps. `stemma show` prints the reason beside each.
- Those without a line sit in blocks that contain nothing from the source.
- No line that Clang recorded lies outside the function it belongs to, or that function's default member values.
- Only 155 functions of minimalstdlib are compiled, because most of it is templates. minimaltcpip compiles the ones it uses. All of them have symbols.

Two settings affect these numbers:

- Clang's `-Og` adds reads that keep variables visible in a debugger. GCC's does not. `-fextend-variable-liveness=none` turns them off.
- Five headers need a hosted standard library and are not read at all: `skiplist`, `epoch_policy`, `epoch_reclaimer_core`, `slot_policy` and `malloc_free_wrapper_memory_resource.h`.

## Anchors

Every anchor of each commit, looked up in the next. The first commit of each project is left out, since it has no `src` directory.

| minimalstdlib, 20 steps | Total | Matched | Moved | Changed | Orphaned | Survival |
| --- | --- | --- | --- | --- | --- | --- |
| Functions | 22,401 | 22,073 | 82 | 211 | 35 | 98.5% |
| Loops | 2,357 | 2,320 | 4 | 20 | 13 | 98.4% |
| Types | 9,131 | 9,076 | 16 | 32 | 7 | 99.4% |
| Fields | 4,163 | 4,106 | 4 | 13 | 40 | 98.6% |
| Globals | 5,752 | 5,711 | 17 | 12 | 12 | 99.3% |

| minimaltcpip, 4 steps | Total | Matched | Moved | Changed | Orphaned | Survival |
| --- | --- | --- | --- | --- | --- | --- |
| Functions | 3,704 | 2,954 | 47 | 548 | 155 | 79.8% |
| Loops | 532 | 392 | 6 | 67 | 67 | 73.7% |
| Types | 874 | 748 | 7 | 91 | 28 | 85.6% |
| Fields | 2,387 | 2,219 | 14 | 64 | 90 | 93.0% |
| Globals | 1,210 | 1,115 | 17 | 57 | 21 | 92.1% |

- *Survival* is the share that needs nobody's attention. minimaltcpip's is lower because its four steps are large rewrites, such as adding IPv6. A function whose body was edited counts as *changed*, as it should.
- At many of the older minimalstdlib commits, up to 41 files do not compile with Clang, mainly because of `<tuple>`. They are left out there, so the totals are for the rest.
- A separate script compared the first tokens of all matched and moved anchors with the text in git. It found 14 differences, all because it read past the end of a one-line function.
- 35 anchors were picked at random from the risky cases, meaning loops in changed functions and everything not *matched*, and read by hand. None attached to the wrong code.

## Known limits

- A renamed function is *orphaned*, since its name is one of its tokens.
- A function whose tokens stayed the same is *matched* even if a type or macro it uses changed. Its proof is still run again, because the compiled code differs.
