# Contracts for objects.core

A range goes from a lower number to a higher one. `Loose` has the same fields without that rule. A view says where some bytes are, and how many.

```stemma
type Range
  always uint32(low) <= uint32(high)
type View
  always readable(data, length)
```

Only what a contract names may change. The broken one also writes to the second object.

```stemma
contract broken.changes(a: Range&, b: Range&)
  changes a
  leaves uint32(a.high) == uint32(old a.high)
contract fixed.changes(a: Range&, b: Range&)
  changes a
  leaves uint32(a.high) == uint32(old a.high)
```

A wrong value.

```stemma
contract broken.leaves(r: Loose&, n: uint32)
  changes r
  leaves uint32(r.high) == uint32(uint32(old r.high) + n) and r.low == old r.low
contract fixed.leaves(r: Loose&, n: uint32)
  changes r
  leaves uint32(r.high) == uint32(uint32(old r.high) + n) and r.low == old r.low
```

A changed object has to keep the rule of its type. The broken one can make a range end before it starts.

```stemma
contract broken.always(r: Range&, n: uint32)
  changes r
  leaves r.low == old r.low
contract fixed.always(r: Range&, n: uint32)
  changes r
  leaves r.low == old r.low and uint32(r.high) >= uint32(old r.high)
```

`broken.valid`, `fixed.valid`, `broken.view` and `fixed.view` have no contract. They are checked for all valid arguments.

Both references may lead to the same object, and then the first write changes what is read next.

```stemma
contract broken.alias(a: Loose&, b: const Loose&)
  changes a
  leaves uint32(a.low) == 0 and a.high == old b.low
contract fixed.alias(a: Loose&, b: const Loose&)
  changes a
  leaves uint32(a.low) == 0 and a.high == old b.low
```

Two pointers can be equal, unless the contract says that they lead to separate bytes.

```stemma
contract broken.apart(p: const uint8_t*, n: uint64, q: const uint8_t*, m: uint64)
  requires n > 0 and m > 0
  requires readable(p, n)
  requires readable(q, m)
  unspecified
contract fixed.apart(p: const uint8_t*, n: uint64, q: const uint8_t*, m: uint64)
  requires n > 0 and m > 0
  requires readable(p, n)
  requires readable(q, m)
  requires apart(p, n, q, m)
  unspecified
```

```stemma
contract broken.plus(p: const uint8_t*, n: uint64)
  returns p + n
contract fixed.plus(p: const uint8_t*, n: uint64)
  returns p + n
```

Two references can lead to the same object too, unless the contract says that they are apart. Both programs are the wrong one from above, that writes to `a` before it reads `b`.

```stemma
contract broken.separate(a: Loose&, b: const Loose&)
  changes a
  leaves uint32(a.low) == 0 and a.high == old b.low
contract fixed.separate(a: Loose&, b: const Loose&)
  requires apart(a, b)
  changes a
  leaves uint32(a.low) == 0 and a.high == old b.low
```

Who calls it has to show that. `broken.together` passes on two references that it knows nothing about.

```stemma
contract broken.together(a: Loose&, b: const Loose&)
  changes a
  leaves uint32(a.low) == 0
contract fixed.together(b: const Loose&)
  returns 0
```

Copying or clearing only half of an object.

```stemma
contract broken.copy(a: Loose&, b: const Loose&)
  changes a
  leaves a == old b
contract fixed.copy(a: Loose&, b: const Loose&)
  changes a
  leaves a == old b
contract broken.fill(r: Loose&)
  changes r
  leaves uint32(r.low) == 0 and uint32(r.high) == 0
contract fixed.fill(r: Loose&)
  changes r
  leaves uint32(r.low) == 0 and uint32(r.high) == 0
```

An object that is returned has a value in every field. The broken one sometimes leaves one out.

```stemma
contract broken.makes(n: uint32)
  returns some r where uint32(r.low) == 0
contract fixed.makes(n: uint32)
  returns some r where uint32(r.low) == 0
```

One that is built in place keeps the rule of its type too.

```stemma
contract broken.places(this, n: uint32)
  changes this
  leaves uint32(this.low) + uint32(this.high) == n
contract fixed.places(this, n: uint32)
  changes this
  leaves uint32(this.low) + uint32(this.high) == n
```

The other programs call `fixed.always`. `broken.object` gives it an object without a value in one field, and `broken.rule` one that breaks the rule. `broken.after` relies on more than the contract promises.
