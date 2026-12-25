# Facts for release builds

A release build can leave out a runtime check at a call that is proved not to need it. The source keeps the check, and every other caller still gets it. This is optional: a build without a facts file is an ordinary Clang build.

## Use

```sh
# The configuration names compile commands with the flags of the release
# build, and says "release": true.
stemma facts export --adapter build/cpp/stemma-adapter-cpp --config ingest.json \
  --spec docs/chapters/ipv4-header.md --work work --out project.facts

clang++ -O2 … -fplugin=stemma-facts.so -fpass-plugin=stemma-facts.so \
  -mllvm -stemma-facts=project.facts -mllvm -stemma-report=reports

stemma facts report --facts project.facts reports
```

- The plugin is `build/cpp/cpp-opt/stemma-facts.so`. It has to be loaded by the Clang version it was built with.
- `--spec` is needed where a function is only safe under its contract. Without it that function counts as not proved safe and keeps its checks.
- `--cross-check` asks cvc5 as well and drops each fact that it does not confirm.
- `-mllvm -stemma-audit` makes an **audit build**. It keeps every check that would go, and traps if one is ever needed. Run the test suites with it. A trap means a wrong proof.

## What a fact says

> In this caller, along this path of calls, the branch at the end of this block never goes this way.

A path can be several calls long, so a check deep inside a parser can go for one caller only. A fact is about branches in functions that are called. What Clang can decide within one function it decides without help.

The engine finds facts by running the caller with everything it calls inlined, and asking the solver about each branch. For this it knows less than when it checks a function:

- Checks (`assert`) that were passed on the way say nothing. An assumption, or a construct that is not supported, ends the search: the function then has no facts.
- Nothing is assumed about parameters. No contract of a called function is used.
- Memory that the function was given may change at any time. Each read gives a new value, because another thread or a device may have written there. Only local variables keep their value, and only while nobody else knows where they are.
- An answer of *unknown* is no fact. A question gets 2 seconds.

A fact is used only if its caller is itself proved free of undefined behavior, with no assumed or unproved contract underneath. Code with undefined behavior may do anything, so nothing proved about it would count.

A function is copied only if the copy decides at least twice as many branches as are already decided in the function itself. Otherwise copies would make the program larger for nothing.

## From fact to build

1. `stemma facts export` has the adapter translate the release code: the plain IR of the real flags, before any optimization.
2. It works out the facts and which copies they need, and sends that list to the adapter.
3. The adapter makes the copies in the IR, with the same code that the plugin uses. It translates the results to Core again and adds the hashes.
4. The Rust side proves that each copy and each changed caller does the same as its original, and drops those that do not.
5. The plugin repeats step 3 in the real build, before any other pass.

The equivalence proof uses no solver. It follows original and copy side by side. Each step has to be the same, except that a decided branch has to go the way that is left, and a changed call has to go to the copy that was asked for. This covers pointers and loops, about which `stemma diff` can say nothing yet.

## When a fact is dropped

The file names a hash for every function that a proof looked at. It covers the function's IR, attributes, types and constants, but not debug information. In a build:

- If the hash of any of these functions is another one, the caller keeps all its checks. The report says which function changed.
- If a copy comes out differently from the one that was proved equivalent, it is not used.
- If the linker could replace a function by another one, it is not used.
- A facts file that is missing or damaged stops the build.

So editing a function brings its checks back until the facts are exported again. The same holds when flags change in a way that changes the code.

## What is trusted

| | Guarded by |
| --- | --- |
| The engine and the solver, for each fact | Audit builds, and cvc5 with `--cross-check` |
| The adapter's translation of release code | The same differential tests as for all of Core, and audit builds |
| The plugin | It shares its code with the adapter; hashes of each copy and each changed caller |
| Clang and LLVM | Trusted, as in any build |

The equivalence proof cannot find a false fact, because it assumes the fact. That is what audit builds are for.

The format is in [facts.proto](../schema/facts.proto).
