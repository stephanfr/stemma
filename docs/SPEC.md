# The spec language

Contracts and definitions stand in the chapters of a document, in code blocks marked `stemma`. The text around them is ordinary Markdown. `docs/chapters/sequence-numbers.md` is an example, `docs/chapters/internet-checksum.md` one with loops and memory, `docs/chapters/ipv4-header.md` one with objects and rules for types, `docs/chapters/byte-ring.md` one with an object that two tasks use at the same time, and `docs/chapters/tcp-requirements.md` one with numbered requirements.

```text
stemma check PACKAGE --spec CHAPTER.md [--spec OTHER.md] [FUNCTION | --contracts]
```

Without a function, everything in the package is checked. `--contracts` checks only the functions with contracts, and what they rely on.

## Definitions

```text
define distance(a: uint32, b: uint32) = uint32(b - a)
define half = 2^31
```

A definition can use others, in any order. Names are shared by all chapters.

It can use itself only if it says what gets smaller each time:

```text
define options_fit(data: sequence of uint8, at: int, stop: int) =
  at >= stop or
  (option_fits(data, at, stop) and options_fit(data, at + option_size(data, at, stop), stop))
  decreases stop - at
```

The tool proves that this number is never negative where the definition uses itself, and that it really gets smaller. Otherwise nothing is proved with the definition. Two definitions cannot use each other. A sequence has to be passed on as it is.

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
| `changes object` | What the function may change, apart from its own memory. Several are separated by commas. Without this line, it changes nothing |
| `when condition: outcome` | One case. Exactly one case must apply to each input; the tool proves this |
| `otherwise: outcome` | All inputs that no `when` covers. Comes last |
| an outcome on its own | The only case |
| `assumed because "reason"` | Nothing is proved. Each report says that the contract is taken on trust |

| Outcome | Meaning |
| --- | --- |
| `returns value` | It returns exactly this |
| `returns some r where condition` | It returns something that meets the condition. `r` stands for the result there, and callers know no more than that |
| `leaves condition` | It returns nothing, but this is true afterwards. `old x` is what `x` was before the call |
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
| `p + n`, `p - n`, `p == q` | A pointer moved by `n` bytes, and whether two pointers are the same |
| `a div 2` `a mod 2` | Division by a constant above 0. The remainder is never negative, so `-1 div 2` is −1 |
| `if c then a else b` | One of two values |
| `sum of f(k) for 0 <= k < n` | A sum. It is 0 if the range is empty |
| `#` | Starts a comment |

Types are `bool`, `int` for a number of any size, `uint32`, `int32` and other widths, `pointer`, and the names of types in the code. A definition can also take a `sequence of uint8`.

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
| `writable(p, n)` | There are `n` bytes at `p`, they still exist and are no constants, but they may hold nothing yet. Otherwise like `readable` |
| `readable(p, n)` | There are `n` bytes at `p`, they still exist, and all have been written. If `n` is 0, `p` can be anything. Stands only after `requires` or `always`, by itself or joined to others with `and` |
| `apart(p, m, q, n)` | The `m` bytes at `p` and the `n` bytes at `q` have none in common |
| `apart(a, b)` | The same for two objects in memory: they do not overlap |
| `apart(a, p, n)` | The same for an object and the `n` bytes at `p` |

Two pointers or references can lead to the same bytes unless the contract says `apart`. It is a condition like any other: the function can rely on it, and every caller has to prove it.

A function that is given a pointer needs a contract, or a rule for the type that holds the pointer, since nothing else says what is there. The number of bytes may be a field without a sign, which is read as unsigned.

`data[i]` outside of the sequence says nothing about the code: every byte that the code reads has to be there, which is checked separately.

## Objects in memory

```text
contract Counter::add(this, other: const Counter&)
  changes this
  leaves uint32(this.count) == uint32(uint32(old this.count) + uint32(old other.count))
```

A parameter that is a reference stands for the object it refers to, and `this` for the object that a member function belongs to. `this` is written without a type.

- A contract always requires that a reference refers to an existing object of its type, at a suitable address, whose fields all have values. This is not written down, and every call has to show it. Fields that share their bytes with others, and arrays, are left out: nothing says that they have values.
- While a constructor runs there is no object yet, only the place for one. So its `this` has no values that the contract could use, except after `leaves`.
- Two references of suitable types can refer to the same object. In `Counter::add` above, `other` can be `this`, which is why it says `old other.count`.
- After `leaves`, a parameter without `old` means what is there after the call.
- `changes` is a promise about everything else. A function that also changes something it does not name is refuted, and callers may rely on the rest staying as it was.

## What always holds for a type

```text
type minstd::byte_view
  always readable(data_, length_)
```

This holds for each object of the type that a function is given, returns or leaves behind, also when the object is a field of another one. Functions may rely on it, and have to make sure of it. The names are the fields of the type, and `type` takes the rest of the line as its name.

- The rule can be broken for a while inside a function, but not at a call that is given the object, and not at the end.
- Whoever approves a contract does not approve these rules with it. Each has an approval of its own, and a report on a proof names the rules it relied on.
- One type has its rules in one place.
- A class does not have the rules of its base class. Where one of its objects is used as an object of the base class, the call has to show them.

## Objects that several tasks use

```text
type minimaltcpip::byte_ring
  tasks producer, consumer
  stream data
  position start is uint32(start_) every uint32(indices_.span_)
  position end   is uint32(end_) mod 2^31 every uint32(indices_.span_)
  always start <= end <= start + uint64(storage_.length_)
  ring memory(storage_.data_, storage_.length_) holds data[start .. end]
  consumer changes start_
  producer changes end_
  consumer changes end_ where uint32(end_) mod 2^31 == uint32(old end_) mod 2^31
                          and uint32(end_) >= uint32(old end_)

contract minimaltcpip::byte_ring::append(this, bytes: byte_view)
  by producer
  changes this
  requires apart(this, bytes.data_, bytes.length_)
  requires memory(bytes.data_, bytes.length_) == this.data[this.end .. this.end + uint64(bytes.length_)]
  returns some n where uint64(n) <= uint64(bytes.length_) and this.end == old this.end + uint64(n)
```

| Written | Meaning |
| --- | --- |
| `tasks a, b` | The roles that may use an object at the same time. There is never more than one task in each |
| `stream data` | All bytes that will ever pass through the object, as one endless sequence. It exists only in the proof |
| `position p is x every n` | A count that never wraps around and only moves forward. The code keeps `x`, the rest after dividing it by `n` |
| `ring memory(q, n) holds data[a .. b]` | The bytes of the stream from `a` up to but not including `b` are in this memory: byte `i` of the stream is at `i` modulo `n` |
| `a changes f, g` | Only the tasks named like this may change these fields |
| `a changes f where condition` | The same, but only in this way. `old f` is the field right before the change |
| `by a` | In a contract: which task calls the function. `by a, b` is for one that either of them may call. It then has to be right for each |
| `data[a .. b]` | The bytes of a stream from `a` up to but not including `b`. It can only be compared with `memory(p, n)`, by `==`, and not inside of a condition |
| `holds(data[a .. b])` | These bytes are at their places in the ring, even if they are not between its two positions yet. Stands where such a comparison can stand |

What the tool proves with these:

- Each change that a function makes is allowed for its task, and the rules hold after every single one, not only at the end. Another task may look at any moment.
- Whenever the function looks at such a field, the other tasks may have done anything that they are allowed to, any number of times.
- No function loses bytes that `holds` could be said of, except by giving up their places. So what was put into the ring ahead of the others is still there after other calls.
- There are no data races. What another task may use at that moment is only read and written with atomic operations, and only the task that fills the ring may write to the part that holds nothing.
- After the call, `old` means what was true when it began, and a name without `old` what is true when it ends. In between, others may have been at work. So a contract about them says *at least* and *at most*.

What it takes on trust: that there really is only one task in each role, and what `docs/CORE.md` says about atomic operations.

More about such objects:

- The memory of the ring belongs to the object. So `changes this` covers it, and `apart(this, p, n)` says that the bytes at `p` lie outside of it too. It never overlaps with the object itself.
- Other memory that a function with `by` is given is used by the calling task alone during the call.
- A function that gets to an atomic operation on such an object needs a contract with `by`. Without one it is *unsupported*, and so is one that calls a function belonging to another task. There is one exception: a function that changes nothing may be called by another task as well, if the rules of an object around it say something about the object. The contract does not count then. The tool looks at the code instead, as the task that really calls it.
- So far, a type has one stream and one ring.

### Objects inside of others

```text
type minimaltcpip::tcp_receive_buffer<>
  tasks application, stack
  application is consumer of ring_, waiter of reader_waiting_
  stack is producer of ring_, waker of reader_waiting_
  stack owns ranges_, writes_
  always ring_.start <= ring_.read <= ring_.end
```

| Written | Meaning |
| --- | --- |
| `a is r of f, s of g` | The task `a` of this type is the task `r` of the object `f` inside of it, and the task `s` of `g`. A role of the same name need not be written |
| `a owns f, g` | Only this task reads or changes these fields. The code may use them like any other memory |

- Two tasks cannot have the same role in one object.
- A rule about fields that a task owns only has to hold between its calls, and only its functions can rely on it. All other rules hold at every moment, also those about the objects inside.
- Whoever changes an object inside knows nothing of the rules around it. If these could be broken by what the task may do there, the tool looks at the code of the call, and not only at its contract.

### Wake-ups

A task that finds nothing to do sets a flag and sleeps, and another one wakes it. These two stand after `leaves` or `returns some … where`, by themselves or joined to others with `and` and `or`:

| Written | Meaning |
| --- | --- |
| `waits(flag, condition)` | The function has set the flag, and found **after that** that the condition was false |
| `nobody_waits(flag, condition)` | After the function last made the condition true, it found that the flag was not set or the condition false |

If the one who sleeps promises the first and the one who wakes the second, then no wake-up is missed, whatever the order. The contracts do not say that the second function is called each time there is something new. That has to be proved for the code that calls it. That a task which was woken runs at some time is up to the scheduler.

## Functions without a contract

A function that takes only numbers, references, and types whose pointers have a rule is checked even without a contract. *Proved* then means that nothing goes wrong **for valid arguments**: references to existing objects with values, for which the rules of their types hold. Each report says so.

If such a function is refuted, that is often no bug: it may count on something that is written nowhere, for example that an index is small enough. A contract or a rule for the type says it.

The tool spends no more than about 10 seconds on such a function. What is open by then is not proved. With a contract, each question gets 10 seconds of its own. A hard one is asked in several ways, with fewer or more of the known facts, and each way gets that long.

## Loops

```text
loop 1 of minimaltcpip::checksum_finish(sum: uint32)
  keeps carried(sum) == carried(old sum)
```

`keeps` says what is true each time the loop begins or starts over. The tool proves that it is, and uses it for whatever comes after the loop.

- Loops are counted from 1, in the order they are written in the function.
- A name stands for the variable of the code as it is at that moment, also if the code uses its address. Its type is needed, as in `uint32(i)`, unless it is a parameter. `old x` is what the parameter `x` was when the function was called, also for the fields and positions of an object.
- `let` works as in a contract, and stands before `keeps`.
- Simple facts need not be written: that a counter stays within its bounds, or remains even.

- A name can also stand for an object of the function's own, and for its fields, such as `found.value_`.

Some loops need no claim:

- A loop that always ends within 8 rounds is followed step by step.
- A loop that waits for another task is only followed for 2 rounds. After that it needs a claim.
- For other loops, the tool guesses some simple facts, such as that a list is filled up to the counter. A guess is only used after it is proved like a claim.

A loop may write to memory that the function was given. It is *unsupported* if the place in that memory changes from round to round.

A claim about a loop is a step of a proof, not a promise. Nobody approves it, and callers never see it. A wrong one is refuted, and one that is too weak leaves the function *unknown*. Without any claim, a function that needs one is *unsupported*.

## Requirements

```text
requirement "RFC 9293 MUST-1"
  says "The window size MUST be treated as an unsigned number"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-23"
  says "…"
  not met because "…"
```

A requirement links a rule from another document to the contracts that meet it.

- The tool reports it as *proved* only if every contract it names is proved. If one of them is proved with something taken on trust, the report names that too.
- The tool cannot judge whether the contracts really say what the rule asks for. Whoever approves the requirement does, so each has an approval of its own. It lapses when the requirement or a contract it names changes.
- `not met because` is for rules that nothing covers yet. They are listed in each report with their reason.

## What is reported about a contract itself

These make a contract useless, and nothing is proved with it:

- no case applies to some input
- two cases apply at once
- no caller can meet what it requires

A case that never applies, and a contract that any implementation would satisfy, are remarks.

## Calls

Where a function has a contract, the proof of its callers uses the contract and never looks at the code. Such a proof counts only if the contract is proved too, or assumed openly. `stemma check` proves those contracts as well, and says so if one is still open.

That can take much longer than the function itself. While working on one function, `--only` leaves those contracts out and lists them in the report: the proof counts only if they are proved as well. `--within 60` gives each function 60 seconds, and what is open by then is *unknown*. `--question chapter.md:31:` asks only the questions with this text in their line of the report, to try again what is still open. It says how many it left out, and never calls the function *proved*. `--times` lists the slowest functions and questions. `./build.sh quick FUNCTION` does all three for a function of minimaltcpip.
