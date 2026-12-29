# Contracts and claims for loops.core

Every loop that adds something up needs a claim. That a counter stays below the length is found without one.

```stemma
define total(data: sequence of uint8, n: int) = sum of data[k] for 0 <= k < n
```

Reading one byte too many.

```stemma
contract broken.bounds(p: const uint8_t*, n: uint64)
  requires readable(p, n)
  unspecified
contract fixed.bounds(p: const uint8_t*, n: uint64)
  requires readable(p, n)
  unspecified
```

Leaving out the first byte.

```stemma
contract broken.total(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of broken.total(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) == uint32(total(data, uint64(i)))
contract fixed.total(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of fixed.total(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) == uint32(total(data, uint64(i)))
```

A claim that is right at first and wrong later, and one that is wrong from the start.

```stemma
contract broken.claim(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of broken.claim(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) <= 300
  keeps uint32(s) == uint32(total(data, uint64(i)))
contract fixed.claim(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of fixed.claim(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) == uint32(total(data, uint64(i)))
```

```stemma
contract broken.start(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of broken.start(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint64(i) >= 1
  keeps uint32(s) == uint32(total(data, uint64(i)))
contract fixed.start(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  returns uint32(total(data, n))
loop 1 of fixed.start(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) == uint32(total(data, uint64(i)))
```

Reading from an empty buffer, whose pointer may be null, and reading two bytes at once.

```stemma
contract broken.first(p: const uint8_t*, n: uint64)
  requires readable(p, n)
  returns memory(p, n)[0]
contract fixed.first(p: const uint8_t*, n: uint64)
  requires readable(p, n)
  returns memory(p, n)[0]
```

```stemma
contract broken.wide(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 2:  returns uint16(data[0] + 256 * data[1])
  otherwise:    returns 0
contract fixed.wide(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 2:  returns uint16(data[0] + 256 * data[1])
  otherwise:    returns 0
```

Losing a bit while carrying.

```stemma
define carried(n: int) = if n == 0 then 0 else 1 + (n - 1) mod 65535
```

```stemma
contract broken.fold(s: uint32)
  returns uint16(65535 - carried(s))
loop 1 of broken.fold(s: uint32)
  keeps carried(uint32(t)) == carried(old s)
contract fixed.fold(s: uint32)
  returns uint16(65535 - carried(s))
loop 1 of fixed.fold(s: uint32)
  keeps carried(uint32(t)) == carried(old s)
```

A result that is not fully known.

```stemma
contract some(n: uint32)
  returns some r where uint32(r) <= n
```

Giving a function fewer bytes than it was told.

```stemma
contract broken.passes(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  unspecified
contract fixed.passes(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  unspecified
```

A write is not supported yet.

```stemma
contract unsupported.write(p: const uint8_t*, n: uint64)
  requires readable(p, n)
  unspecified
```

Counting records, each of which starts with its length. How many there are can only be said by a definition that uses itself. A record that claims to be empty takes one byte.

```stemma
define step(data: sequence of uint8, at: int) = if data[at] == 0 then 1 else data[at]
define records(data: sequence of uint8, at: int) =
  if at >= size(data) then 0 else 1 + records(data, at + step(data, at))
  decreases size(data) - at
contract broken.records(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires n < 2^32
  requires readable(p, n)
  returns some r where uint32(r) == records(data, 0)
loop 1 of broken.records(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) <= uint64(i)
  keeps uint64(i) < 2^33
  keeps uint32(s) + records(data, uint64(i)) == records(data, 0)
contract fixed.records(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires n < 2^32
  requires readable(p, n)
  returns some r where uint32(r) == records(data, 0)
loop 1 of fixed.records(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  keeps uint32(s) <= uint64(i)
  keeps uint64(i) < 2^33
  keeps uint32(s) + records(data, uint64(i)) == records(data, 0)
```

A loop that changes an object. `old c.level` is what the level was when the function was called, not when the loop starts over.

```stemma
contract broken.pour(c: Cup&, n: uint32)
  changes c.level
  leaves uint32(c.level) == uint32(uint32(old c.level) + n)
loop 1 of broken.pour(c: Cup&, n: uint32)
  keeps uint32(i) <= n
  keeps uint32(c.level) == uint32(uint32(old c.level) + uint32(i))
contract fixed.pour(c: Cup&, n: uint32)
  changes c.level
  leaves uint32(c.level) == uint32(uint32(old c.level) + n)
loop 1 of fixed.pour(c: Cup&, n: uint32)
  keeps uint32(i) <= n
  keeps uint32(c.level) == uint32(uint32(old c.level) + uint32(i))
```

Four bytes put together with shifts and `or`, the most significant one first. The broken one reads them in the opposite order.

```stemma
contract broken.four(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 4:  returns uint32(2^24 * data[0] + 2^16 * data[1] + 2^8 * data[2] + data[3])
  otherwise:    returns 0
contract fixed.four(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 4:  returns uint32(2^24 * data[0] + 2^16 * data[1] + 2^8 * data[2] + data[3])
  otherwise:    returns 0
```

Four bytes that are loaded at once. This target puts the least significant one first, and the broken one says that it is the last one.

```stemma
contract broken.little(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 4:  returns uint32(2^24 * data[0] + 2^16 * data[1] + 2^8 * data[2] + data[3])
  otherwise:    returns 0
contract fixed.little(p: const uint8_t*, n: uint64)
  let data = memory(p, n)
  requires readable(p, n)
  when n >= 4:  returns uint32(data[0] + 2^8 * data[1] + 2^16 * data[2] + 2^24 * data[3])
  otherwise:    returns 0
```

`broken.sixteen` and `fixed.sixteen` have no contract. They give 16 bytes to a function that reads each of them, and free them after that. The broken one has only written 3 of them. To show that, the loop is followed for a few rounds, which never get to its end.
