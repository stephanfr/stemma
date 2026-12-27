# Core

**Format version 1**, frozen after milestone M5. Later changes only add to it, or come with a new version and a way to convert old packages.

Core is the language that every adapter writes and the engine reads. This document defines the language, the package that carries it, and the commands an adapter must offer. The design decisions behind it are at the end.

## Principles

1. **Core knows no source language.** It has no undefined behavior, poison, overflow rules or panics. An adapter turns each such rule into an explicit assertion or an exceptional exit.
2. **Every operation has one defined result.** Where a source language has none, the adapter asserts that the case cannot happen before it uses the operation.
3. **Nothing is dropped silently.** Whatever an adapter cannot translate becomes a gap, and a gap makes the function *unsupported*.
4. **Packages are untrusted input.** The Rust side validates the whole package before using any of it.

## Types

| Type | Text form | Meaning |
| --- | --- | --- |
| Unit | `{}` | Has one value, also written `{}`. A function without a result returns it |
| Boolean | `bool` | `true` or `false` |
| Fixed-width integer | `bv8`, `bv32`, any width from 1 to 65536 | A bit pattern. It has no sign: operations choose signed or unsigned |
| Mathematical integer | `int` | Unbounded |
| Sequence | `seq<T>` | Finite, immutable, indexed by `int` from 0 |
| Record | `rec Name` | Named fields, immutable as a value |
| Pointer | `ptr` | A region and a `bv64` offset. Byte view of memory |
| Memory bytes | `mem16`, any size | Bytes as they sit in memory. Each keeps its initialized flag, and pointers keep their region |
| Reference | `ref` | An object identity, or `null`. Object view of memory |

Core has no floating-point type. An adapter reports floating-point code as a gap.

## Programs

A program is one function, or one instantiation of a template or generic. It is a graph of basic blocks.

```text
program "_Z3addii" symbol "c:@F@add#I#I#" {
  params  a: bv32, b: bv32
  returns bv32
  raises  none

  locals  sum: bv32

  block entry:
    assert !sadd_overflows(a, b)  check cpp.signed-overflow  @1
    sum := bvadd(a, b)  @1
    return sum  @2
}
```

- The first block is the entry. No block may jump to it.
- Variables are mutable, typed and declared once. Parameters cannot be assigned. The validator rejects any read of a local that is not assigned on every path. An adapter that needs an arbitrary value uses `havoc`.
- A pointer parameter can say what it refers to, as in `this: ptr to rec Range`. See *References* below.
- Every statement and block ending carries `@n`, an index into the source map.
- Every block can be reached from the entry. An adapter leaves out blocks that cannot.
- Expressions have no side effects and never read memory. A load is a statement.

### Statements

| Statement | Meaning |
| --- | --- |
| `x := e` | Assign |
| `havoc x` | Give `x` any value of its type |
| `assert e check c` | Prove `e`. `c` names a check that the adapter declares. After the assertion, `e` is assumed |
| `assume e reason r` | Assume `e` without proof. `r` is one of the reasons below |
| `x := call f(args)` | Call `f`. Both exits can be handled, as shown under *Exits* |
| `x := load T, p` | Read `T` from byte memory |
| `store T, p, e` | Write `T` to byte memory |
| `x := atomic A order T, p, …` | Read and change `T` in one step, as described under *Atomic operations* |
| `x := alloc size, align, kind` | Create a region. `kind` is `stack`, `heap` or `global` |
| `copy dst, src, n` | Copy `n` bytes of byte memory, with their flags and pointers. The adapter asserts that the ranges do not overlap where its language needs that |
| `fill dst, b, n` | Set `n` bytes to `b` |
| `free p` | End the life of a region |
| `x := get r.f in Name` and `set r.f in Name := e` | Read and write a field of an object. `Name` is the object's type, since `ref` does not say it |
| `x := new Name` | Create an object |
| `gap g` | Marks a construct that was not translated. `g` is an index into the list of gaps |

An assumption is part of what has to be trusted, so an adapter may use it only for these reasons:

| Reason | Example |
| --- | --- |
| `type-range` | A C++ `bool` loaded from memory is 0 or 1, *after* an assertion has checked it |
| `abi` | The stack pointer is aligned on entry |
| `allocation` | A new region does not overlap an older one |

`llvm.assume` and `[[assume]]` are always translated to `assert`. A report lists every assumption that a proof relied on.

### Block endings

| Ending | Meaning |
| --- | --- |
| `goto b` | Jump |
| `if e then b1 else b2` | Branch |
| `switch e { v1: b1, …, else: b }` | Branch on a fixed-width integer |
| `return e` | Normal exit |
| `raise "kind", e` | Exceptional exit, with a payload |
| `unreachable check c` | Prove that control never gets here |

### Loops

A block that is the target of a backward jump must be marked `loop "id"`. The ID is stable: the adapter builds it from the enclosing function and the loop's syntax tree path. Invariants attach to it. The validator rejects a cycle with more than one entry, so an adapter reports irreducible control flow as a gap.

### Exits

A program declares the kinds it can raise, such as `python.ValueError` or `rust.panic`. A call names where each exit continues:

```text
    x := call "parse"(p) raises to handler  @7
```

In `handler`, `raised_kind() == "kind"` tests which exit it was, and `raised_value("kind")` is the payload of that kind. A kind has the same payload type in the whole package: `raises python.ValueError(seq<bv8>)` names it, and without one the payload is `{}`. Without `raises to`, an exceptional exit leaves the calling program with the same kind and payload, so the program must declare that kind. If a call raises, its target `x` is not assigned.

## Operations

### Fixed-width integers

| Group | Operations |
| --- | --- |
| Arithmetic, wrapping | `bvadd` `bvsub` `bvmul` `bvneg` |
| Division | `udiv` `urem` `sdiv` `srem` |
| Bits | `bvand` `bvor` `bvxor` `bvnot` `shl` `lshr` `ashr` |
| Comparison | `==` `!=` `ult` `ule` `slt` `sle` |
| Width | `zext` `sext` `trunc` `concat` `extract` |
| Overflow tests | `uadd_overflows` `sadd_overflows` `usub_overflows` `ssub_overflows` `umul_overflows` `smul_overflows` `sdiv_overflows` |
| Conversion | `uint(e)` and `sint(e)` to `int`; `bv<N>(i)` from `int`, modulo 2^N |

Cases that source languages often leave undefined have the meanings SMT-LIB gives them:

- `udiv(x, 0)` is all ones, and `urem(x, 0)` is `x`.
- `sdiv` and `srem` follow from the unsigned versions by sign. The smallest value divided by −1 wraps to itself.
- `shl` and `lshr` by the width or more give 0, and `ashr` fills with the sign bit.

A C++ adapter therefore asserts `y != 0` with `check cpp.division-by-zero` before it uses `sdiv`.

### Other types

- **Booleans:** `!`, `&&`, `||`, `==>`, `==` and `ite(c, a, b)`.
- **Integers:** `+`, `-`, `*`, comparison, and `div` and `mod` in SMT-LIB's Euclidean sense, where the remainder is never negative. An adapter asserts that the divisor is not zero.
- **Sequences:** `len`, `at`, `slice`, `++`, `==` and `update`. An adapter asserts that indexes are in range.
- **Memory bytes:** `mem_slice`, `mem_concat`, and conversion to and from integers and pointers. Converting asserts nothing, so the adapter first asserts `mem_initialized`.
- **Records:** construction `rec Name { f: a, g: b }`, field read `r.f`, and copy with one field changed `r with { f: a }`.
- **Comparison:** `==` and `!=` work on every type except memory bytes and types that contain them.

## Memory

A program states which views it uses. One program may use both.

### Bytes

- Memory is a set of regions. A region has a size, an alignment, a kind, and a state of *live* or *freed*.
- A pointer is a region and an offset. `ptr_add` moves the offset, `region(p)`, an `int` that identifies the region, and `offset(p)` read the parts. `global(g)` is the address of a global, and `null:ptr` is a pointer to a region of size 0 at address 0.
- `addr(p)` gives the `bv64` machine address. Live regions do not overlap, and their addresses respect their alignment. Turning an integer back into a pointer is a gap.
- Each byte is a `bv8` with a flag that says whether it was initialized. `load` and `store` use the byte order in the package header.
- A pointer in memory keeps its region. Interpreting only some of its bytes, or interpreting it as an integer, is a gap.
- Bytes that are all zero can be read as a pointer. It is then null.
- Moving bytes without interpreting them is always allowed, through `mem` values.

The last rule matters for C++. Clang passes and returns small classes as raw integers: on AArch64 a class holding a pointer and a length travels as `[2 x i64]`. If all such a class holds is integers and pointers, the adapter translates it to a record, so that a contract can name its fields and a pointer keeps its region. The padding is not in the record, and code that uses the padding is a gap. Any other small class is a gap so far.

`load` and `store` check nothing themselves. The adapter first asserts what its language requires, using these predicates:

| Predicate | True when |
| --- | --- |
| `live(p)` | The region is live |
| `in_bounds(p, n)` | The `n` bytes from `p` lie inside the region |
| `aligned(p, n)` | `addr(p)` is a multiple of `n` |
| `initialized(p, n)` | All `n` bytes have been written |

A load outside a live region gives an arbitrary value, and such a store changes nothing.

Pointer parameters may alias unless a contract says otherwise. If two of them lead to the same bytes, what is written through one is read through the other.

The engine does not support everything that the format can say. A function is *unsupported* if the place at which a loop in it writes to given memory changes from round to round, or if it copies a number of bytes that is not constant to memory of its own.

### Atomic operations

| Statement | Writes |
| --- | --- |
| `x := atomic load seq_cst T, p` | Nothing |
| `atomic store seq_cst T, p, e` | `e` |
| `x := atomic exchange seq_cst T, p, e` | `e` |
| `x := atomic add seq_cst T, p, e` | The old value plus `e`, wrapping |
| `x := atomic or seq_cst T, p, e` | The old value with the bits of `e` set |
| `x := atomic compare_exchange seq_cst else acquire T, p, old, new` | `new`, if the value was `old` |

`x` is always the value from before. A `compare_exchange` therefore wrote exactly if `x == old`, and never fails for another reason. `T` is a fixed-width integer of whole bytes, or `ptr` where nothing is calculated or compared. The orders are `relaxed`, `acquire`, `release`, `acq_rel` and `seq_cst`; the one after `else` applies when the comparison fails. As for `load` and `store`, the adapter asserts first what its language requires.

The engine only supports `seq_cst`. A function is *unsupported* if it can get to an operation with another order. One that is there but never reached does no harm.

An atomic operation is a moment at which other tasks may have run:

- Memory that the function was given, and global variables, then hold unknown values. Constants stay, regions stay live, and what was written stays written.
- Memory that the program allocated itself stays as it was.
- The same happens at a call of a function with a proved contract, if its code can get to an atomic operation. An assumed contract is taken at its word.
- So a result can depend on what the others do. If a check fails only because of them, it is *unknown* and not *refuted*, unless a type says what they may do.

Between two such moments, the engine takes it that no other task changes what the function uses. That is right only if there is no data race.

- For a type with `tasks` in its rules, the engine proves this. At an atomic operation, the others may then only do what the rules allow, and the rules hold again afterwards. See *Objects that several tasks use* in `docs/SPEC.md`.
- For any other memory, **nothing proves it**: a proof about a function that shares such memory rests on it.

In both cases it is taken on trust that hardware and compiler keep sequential consistency where there is no data race.

### References

A pointer parameter of a program or declaration can carry a note on what it refers to when the program starts:

| Note | The pointer leads to |
| --- | --- |
| `p: ptr to T` | A complete object of type `T` |
| `p: ptr to place T` | Memory for a `T` that is not made yet, such as `this` in a constructor |
| `p: ptr to result T` | The same, for the function's result. It shares no memory with anything else the function can reach |

The note says that the memory exists, is large enough and is aligned, and for an object that its fields have values. The engine proves this at every call and assumes it in the program itself, so *proved* always means for such arguments. An adapter writes one only where its language asks for this. Fields that overlap others, and arrays, are not covered by the statement about values.

### Objects

An object has a type and named, typed fields, and two references are equal when they name the same object. `get` and `set` need a reference that is not null, which the adapter asserts. The format includes this view from the start; the engine implements it in M9.

## Calls and inlining

The engine handles a call in the first way that applies:

1. **Contract.** If the callee has a contract, use it. The body is not looked at.
2. **Inlining.** If the callee has a body in a package, is not recursive, and is within the size and depth limits, put its body in place of the call. Its assertions are proved again in the caller's context.
3. **Unsupported.** Otherwise the caller is *unsupported*.

An adapter never inlines. It writes every call as a call, and the engine decides. The query key includes the Core hash of each inlined body and the limits.

A call through a function pointer is written `call indirect e(args)` and is *unsupported*. A virtual call of a function without a body is an ordinary call of a program that has parameters but no body. It can only be proved with a contract, and that contract can only be assumed. Any other virtual call stays *unsupported*.

## Packages

A package is one Protocol Buffers message, defined in `schema/core.proto`.

| Part | Contents |
| --- | --- |
| Header | Format version, adapter name and version, language, target, byte order, pointer width, build configuration and its hash, repository revision |
| Checks | Each check the adapter can emit, with an ID and a one-line description |
| Types | Records and objects, with source names. Byte-view records include size, alignment and field offsets |
| Symbols | Functions, types, fields, globals and loops: stable ID, kind, signature, location and normalized source hash. A loop names its function as `owner`, and a field its type |
| Globals | Constants with their bytes. Other globals with type, size and alignment only |
| Declarations | Signature and symbol of each function that is called but has no program in the package |
| Programs | The programs, each with its symbol, instance ID, view and `build_hash` |
| Source map | File, begin and end line and column, and a display name for each variable |
| Gaps | Reason code, explanation, location, and the program it belongs to |

A C++ function can have more than one program, because UB checks and contract proofs start from different IR:

| View | Starts from | Used for |
| --- | --- | --- |
| `safety` | IR with checks inserted, before any optimization pass | Built-in checks |
| `contract` | IR after SROA | Contracts |
| `contract`, with a `build_hash` | IR of the release build, before any optimization pass | [Facts for release builds](FACTS.md) |

The C++ adapter writes the `contract` view only for release builds, when its configuration says `"release": true`. It then starts from the plain IR, since that is what the optimizer gets. Where a function has no `contract` view, its contract is proved from the `safety` view, which has lost nothing. So far no contract has needed the second one, including those about memory.

A contract is shown as *proved* only when every check in the `safety` view is proved too. A language that needs one view uses it for both.

### Hashes

All hashes are SHA-256.

- `core_hash` is not stored. The Rust side computes it, so that all adapters share one implementation. It covers a program in canonical form: blocks in reverse postorder, variables and blocks renumbered, and source locations, display names and gap explanations removed. Callees appear by symbol and instance ID.
- `source_hash` covers the symbol's tokens, without comments and white space. For a type it covers the head and the fields, not the member functions, which have symbols of their own.
- `build_hash` covers the starting IR, without debug information. Only the optimizer uses it, and only programs of a release build have one.

Files in locations are named relative to the repository. `@name/path` is a file of another repository that the project includes, and `@compiler/name` a header of the compiler.

A loop's ID is its function's ID and its place: `<function>/1.0` is the first loop inside the function's second loop. Where Clang gives several definitions one ID, the C++ adapter adds `~2`, `~3` and so on, in the order they are written.

Protocol Buffers does not promise the same bytes for the same message, so hashes are computed from the canonical form and never from the serialized file.

### Validation

The reader rejects a package unless all of these hold:

- the format version is supported
- every index and reference points at something that exists
- every expression, assignment, call and return has the right type
- locals are assigned before use on every path, and loops have one entry and are marked
- every check and assumption reason is declared
- every statement has a source location; one the compiler made up points at the nearest source and is flagged
- sizes, nesting depth and counts are within the reader's limits

The limits are in `crates/core/src/limits.rs`. The most noticeable one is that expressions nest at most 64 deep, so adapters split long ones into assignments. A file with fields that the format does not define is rejected too, since skipping them would drop something silently.

An invalid package is rejected as a whole. No part of it is used.

### Text form

The text form shown above holds everything the binary form does, and tests are written in it. Printing a package and parsing it again gives an equal package. Files end in `.core`, and binary packages in `.corepkg`. `tests/core/sample.core` uses every construct.

- `//` starts a comment.
- Constants carry their type: `5:bv32`, `null:ptr`. A bare `5` is an `int`.
- A name that is not a plain word, or is a reserved word, is written in quotes: `"x.addr"`.
- `@n` and `gap n` count from 1, and the entries they refer to are numbered in the file.

## How the C++ adapter fills the safety view

- It compiles each file a second time with `-fsanitize=undefined -fsanitize-trap=undefined`. A branch to one of Clang's traps becomes an assertion.
- It also asserts each rule at the operation itself, such as the divisor before `sdiv`. A check that Clang leaves out is then still made.
- No value is therefore ever poison. What remains of decision 1 is a flag beside each variable that is not clearly written before it is read. Each read asserts it. This is stricter than C++ for copies of an uninitialized `unsigned char`.
- A variable whose address is not used becomes a local. A variable of a class that holds only integers and pointers becomes one local for each field, if its address is only used to reach the fields. Copying or passing such a class while a field may have no value is a gap.
- Any other variable becomes a region, which `alloc` makes where the variable's life begins and `free` ends where that ends.
- Each read and write through a pointer asserts that the pointer is not null, that the region is live, that the bytes are inside, that the address is aligned, and for a read that they were written. Moving a pointer asserts that it stays inside the region or right behind it.
- A function that is given a reference, or `this`, asserts at its start that it refers to something, and the parameter carries a note on what that is. C++ asks for this where the reference is made. A result that is written to memory the caller provides is a parameter with the note `result`.
- A small class that holds other small classes becomes one local, or one parameter, for each field inside. A class that is passed or returned as raw bytes is put together from its fields, or is a gap.
- The address of a constant is a region of its own with the constant's bytes. That a program changes a constant through a cast is not noticed there. Other global variables are gaps.
- Clang makes the elements of an array in a loop that is not in the source. If it runs a constant number of times, it is written out.
- An atomic operation is checked like a read or write, and the read that an exchange or comparison makes counts too. Gaps are fences, volatile ones, comparisons that may fail for no reason (*weak*), comparisons of pointers, and any change other than an exchange, adding, or setting bits.
- Copying an object asserts that the source and the target are the same or have no bytes in common. If the number of bytes is not constant, nothing is asserted for 0 bytes, since such a copy does nothing according to LLVM.
- The captures of a lambda are the fields of its class, named after what they capture.
- A loop made with `goto` is a gap. Every other loop gets the ID of its statement.
- A function that two files compile differently, that is weak, or that is marked `no_sanitize` is a gap.
- Every function without a program has at least one gap that says why.

Clang's sanitizer does not see every kind of undefined behavior. Two changes of one variable without an order between them, for example, are not found. Neither are these:

- memory used as a type that it does not have (*strict aliasing*)
- a pointer that leaves one member of an object for the next one, as long as it stays inside the whole object

## Adapter commands

An adapter is a program named `stemma-adapter-<language>`.

| Command | Input | Output |
| --- | --- | --- |
| `describe` | None | Language, versions, checks and supported features |
| `ingest --config FILE --out FILE [--listing FILE]` | Repository path, revision and build settings | A package, and a listing if asked |
| `run --config FILE --program ID` | Argument values on standard input, one set per line | For each line, the return value, exceptional exit or trap |
| `replay --config FILE --counterexample FILE --out FILE` | A counterexample | A test in the source language, or the reason none could be built |

- `run` and `replay` take the configuration given to `ingest`, since a package does not hold the source.
- `describe`, `run` and `replay` write JSON to standard output, `run` one object per line. Messages for people go to standard error.
- `describe` lists each check with `traps`, which says whether the compiled code stops when the check fails, and each reason for a gap.
- `run` reads whole numbers as unsigned decimals, and a record as its fields in order: `{1,2}`. Its answer is `{"returned": "42"}` or `{"trapped": ["cpp.signed-overflow"]}` with the checks that the trap can stand for. A pointer is the bytes it points to, `[1,2,?]`, or `null`; `tests/conformance/README.md` describes the rest. A crash without a trap is reported as `"a crash"`. It also runs the optimized code, and adds `"optimized"` if that returned something else. `"memory"` and `"optimized_memory"` list what each buffer that the function was given holds after the two runs, which both start from the same memory.
- Exit code 0 means the command finished, even if the package has gaps. Exit code 1 means bad input, and 2 means the adapter itself failed.
- A listing is the compiler's code as text, each instruction with its source line or the reason it has none. It is defined in `schema/listing.proto` and is for people only: nothing that decides whether a contract is proved may read it.
- Output files are written under a temporary name and renamed when complete, so a crash never leaves half a package.
- `ingest` gives the same package for the same input, whatever the directory or time.
- `run` executes code built for the package's own target. On a different machine it uses an emulator.

## Example: a panic

This is Rust's `a / b` for `u32`. The engine needs no knowledge of Rust to check it.

```text
program "div" symbol "rust:demo::div" {
  params  a: bv32, b: bv32
  returns bv32
  raises  rust.panic

  block entry:
    if b == 0:bv32 then zero else ok  @1
  block zero:
    raise "rust.panic", {}  @1
  block ok:
    return udiv(a, b)  @1
}
```

With no contract that allows `rust.panic`, the engine reports `b = 0` as a counterexample.

## Decisions

Accepted by the project owner on 2026-12-24.

1. **How should poison be represented?** *Accepted:* the adapter keeps a separate `bool` beside each value that may be poison, and asserts that it is false at branches, at memory accesses, and at calls and returns as decision 2 says. `undef` is treated as poison, which is stricter than LLVM and never accepts wrong code. Core stays free of poison, at the cost of larger programs. The alternative, a poison type in Core, would break the first principle.
2. **Should returning or passing poison be an error?** *Accepted:* only where Clang marks the value `noundef`, which it does for ordinary scalars. Small classes passed as raw integers are not marked, since they may contain padding. Those that hold only integers and pointers become records without the padding; the others are gaps so far.
3. **Should turning an integer into a pointer be a gap?** *Accepted:* yes, for now, except where Clang only does it to pass or return a class, which `mem` values cover. A survey of both libraries’ source files found six conversions inside functions, and all six are of that kind. Code that lives only in minimalstdlib’s headers was not covered.
4. **Should Core leave out floating point?** *Accepted:* yes. The same survey found no floating-point code, and adding a type later does not break existing packages.
