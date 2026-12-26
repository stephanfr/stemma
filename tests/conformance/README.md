# Conformance suite

An adapter is trusted code: a mistake in it can make a wrong proof look right. Its proofs count only once it passes this suite. The suite knows no language and is part of the `stemma` command:

```text
stemma conformance --adapter ADAPTER --config FILE --cases FILE --work DIR
```

Each adapter brings a small project, a configuration for `ingest`, and a file with cases. Those of the C++ adapter are in `tests/cpp/corpus`.

## What it checks

1. **Repeatable output.** Ingesting twice gives the same bytes.
2. **Valid output.** The package passes the reader's validation, which includes a source location for every statement. It uses only checks and gaps that `describe` declares.
3. **Every check works.** Each declared check has a broken function, which this check must refute, and a corrected twin, which must be proved. A timeout is not a pass.
4. **Nothing is dropped silently.** Each declared gap has a function that is reported with it and not proved.
5. **Counterexamples are real.** `run` executes the compiled function on every counterexample, and it must trap for the reason given. `replay` must write a test for it.
6. **Core means what the code does.** Each function that can run gets random inputs, one million in total by default. Core, read by the interpreter, and the compiled code must return the same value or fail the same check. The optimized code must agree wherever Core returns a value. The same goes for what each buffer that the function was given holds afterwards. Bytes of which Core does not know the value, such as padding, are not compared.

A record travels to and from the adapter as its fields in order, such as `{1,2}`, or `{1,{2,3}}` if one of them is a record itself. Memory between the fields has no defined value, so an adapter fills it with something other than zeros before it runs a function.

A pointer travels as the bytes that it points to, such as `[1,2,?]`, where `?` is a byte that was never written. `[1,2,3]+1` points to the second of them, `@4` after that gives the address modulo 16, and `null` is a null pointer. Random inputs contain such buffers too. A function has no contract here. One with references gets valid objects, but for any other pointer nothing says what is there. So where the engine cannot say what happens, the input is left out and not counted. If the compiled code crashes, for example because it follows a null pointer, the answer is `a crash` in place of a check.

For a check that the compiled code cannot notice, such as a read of an uninitialized variable, `describe` says `"traps": false`. Points 5 and 6 then leave out the inputs that fail it. Functions that return a pointer, or whose result is written to memory that the caller provides, are not run. `replay` writes tests for member functions too, but not for constructors and destructors.

## The file with cases

One case per line. `#` starts a comment. Functions are given by the name of their symbol.

| Line | Meaning |
| --- | --- |
| `check CHECK BROKEN FIXED` | `CHECK` refutes `BROKEN`, and `FIXED` is proved |
| `gap REASON FUNCTION` | `FUNCTION` is reported with this gap |
| `unsupported FUNCTION` | `FUNCTION` is translated, but the engine cannot decide it, for example because of what it calls |
| `unknown FUNCTION` | `FUNCTION` is neither proved nor refuted, for example because it depends on what other tasks do |
