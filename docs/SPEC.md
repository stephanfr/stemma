# The spec language

Contracts and definitions stand in the chapters of a document, in code blocks marked `stemma`. The text around them is ordinary Markdown. `docs/chapters/sequence-numbers.md` is an example, and `docs/chapters/internet-checksum.md` one with loops and memory.

```text
stemma check PACKAGE --spec CHAPTER.md [--spec OTHER.md] [FUNCTION]
```

## Definitions

```text
define distance(a: uint32, b: uint32) = uint32(b - a)
define half = 2^31
```

A definition can use others, in any order, but never itself. Names are shared by all chapters.

## Contracts

```text
contract minimaltcpip::operator<(first: tcp_sequence, second: tcp_sequence)
  let ahead = distance(first.value_, second.value_)
  requires …
  when ahead == 0:         returns false
  when 0 < ahead < 2^31:   returns true
  when ahead == 2^31:      unspecified
  otherwise:               returns false
```

The function's name is written as in its own language, with everything around it. The parameters come in the order of the code. They can have other names, but one that belongs to a different parameter is refused.

| Part | Meaning |
| --- | --- |
| `let name = value` | A name for use below |
| `requires condition` | What the caller must guarantee. The proof of the function may rely on it, and every call has to show it |
| `when condition: outcome` | One case. Exactly one case must apply to each input; the tool proves this |
| `otherwise: outcome` | All inputs that no `when` covers. Comes last |
| an outcome on its own | The only case |
| `assumed because "reason"` | Nothing is proved. Each report says that the contract is taken on trust |

| Outcome | Meaning |
| --- | --- |
| `returns value` | It returns exactly this |
| `returns some r where condition` | It returns something that meets the condition. `r` stands for the result there, and callers know no more than that |
| `raises Name` | It ends with this exception or panic, by the name the adapter gives it |
| `unspecified` | It returns, but callers may not rely on what. Listed in each report |

An exception in any other case refutes the contract. Nothing is said about whether a function ends at all.

## Values

| Written | Meaning |
| --- | --- |
| `+` `-` `*` `2^31` | Calculations with whole numbers of any size. They never overflow |
| `uint32(x)`, `int8(x)`, any width | The lowest bits of a number, read without or with a sign |
| `==` `!=` `<` `<=` `>` `>=` | Comparison. `0 < x <= y` compares each with the next |
| `and` `or` `not` | In the order `not`, `and`, `or`; use parentheses if in doubt |
| `object.field` | A field of an object |
| `a div 2` `a mod 2` | Division by a constant above 0. The remainder is never negative, so `-1 div 2` is −1 |
| `if c then a else b` | One of two values |
| `sum of f(k) for 0 <= k < n` | A sum. It is 0 if the range is empty |
| `#` | Starts a comment |

Types are `bool`, `int` for a number of any size, `uint32`, `int32` and other widths, and the names of types in the code. A definition can also take a `sequence of uint8`.

Two rules prevent silent mistakes:

- **A result needs its size.** `returns a + b` is refused for a function that returns 32 bits. `returns uint32(a + b)` says what happens when the sum does not fit.
- **A field needs a sign.** Core keeps the bits of a field but not whether the source reads them as signed. Pass the field to a definition with a typed parameter, or write `uint32(object.field)`.

For the same reason, the tool cannot tell whether `uint32` in a contract is the type in the source, only that it has 32 bits. A chapter shows the function's own signature beside the contract, so that a reader can compare them.

## Memory

```text
contract minimaltcpip::internet_checksum(bytes: byte_view)
  let data = memory(bytes.data_, bytes.length_)
  requires readable(bytes.data_, bytes.length_)
  returns …
```

| Written | Meaning |
| --- | --- |
| `memory(p, n)` | The `n` bytes at the pointer `p`, as a `sequence of uint8` |
| `size(data)` | The number of bytes |
| `data[i]` | The byte at `i`, counted from 0. **It is 0 if `i` is outside of the sequence** |
| `readable(p, n)` | There are `n` bytes at `p`, they still exist, and all have been written. If `n` is 0, `p` can be anything. Stands only after `requires`, by itself or joined to others with `and` |

A function that is given a pointer needs a contract, since nothing else says what is there. The number of bytes may be a field without a sign, which is read as unsigned.

`data[i]` outside of the sequence says nothing about the code: every byte that the code reads has to be there, which is checked separately.

## Loops

```text
loop 1 of minimaltcpip::checksum_finish(sum: uint32)
  keeps carried(sum) == carried(old sum)
```

`keeps` says what is true each time the loop begins or starts over. The tool proves that it is, and uses it for whatever comes after the loop.

- Loops are counted from 1, in the order they are written in the function.
- A name stands for the variable of the code as it is at that moment. Its type is needed, as in `uint32(i)`, unless it is a parameter. `old x` is what the parameter `x` was when the function was called.
- `let` works as in a contract, and stands before `keeps`.
- Simple facts need not be written: that a counter stays within its bounds, or remains even.

A claim about a loop is a step of a proof, not a promise. Nobody approves it, and callers never see it. A wrong one is refuted, and one that is too weak leaves the function *unknown*. Without any claim, a function that needs one is *unsupported*.

## What is reported about a contract itself

These make a contract useless, and nothing is proved with it:

- no case applies to some input
- two cases apply at once
- no caller can meet what it requires

A case that never applies, and a contract that any implementation would satisfy, are remarks.

## Calls

Where a function has a contract, the proof of its callers uses the contract and never looks at the code. Such a proof counts only if the contract is proved too, or assumed openly. `stemma check` proves those contracts as well, and says so if one is still open.
