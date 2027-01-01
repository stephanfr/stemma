# A ring for two tasks

One task writes bytes into the ring while another one reads them. Neither waits for the other, so each of them may only touch bytes that are its own at that moment.

```stemma
type shared::Ring
  tasks writer, reader
  stream data
  position start is uint32(first) every 2 * uint32(size)
  position end is uint32(next) every 2 * uint32(size)
  always 0 < uint32(size) <= 2^30
  always start <= end <= start + uint32(size)
  ring memory(bytes, uint32(size)) holds data[start .. end]
  reader changes first
  writer changes next
```

The writer adds a byte if there is room. It can go wrong by saying that the byte is there before it is, and by not looking for room.

```stemma
contract broken::put(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint32(n) and uint32(n) <= 1
contract fixed::put(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint32(n) and uint32(n) <= 1
contract broken::fill(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint32(n) and uint32(n) <= 1
contract fixed::fill(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint32(n) and uint32(n) <= 1
```

Bytes can also come out of order. Then one of them may be in the ring already, past a gap. Once the gap is filled, the end moves past both of them at once.

```stemma
contract broken::join(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  requires r.end + 2 <= r.start + uint32(r.size) and holds(r.data[r.end + 1 .. r.end + 2])
  leaves r.end == old r.end + 2
contract fixed::join(r: shared::Ring&, from: const u8*)
  by writer
  changes r
  requires apart(r, from, 1) and memory(from, 1) == r.data[r.end .. r.end + 1]
  requires r.end + 2 <= r.start + uint32(r.size) and holds(r.data[r.end + 1 .. r.end + 2])
  leaves r.end == old r.end + 2
```

The reader takes a byte if there is one. It must not give up the place before it has read it.

```stemma
contract broken::take(r: shared::Ring&, to: shared::Cell&)
  by reader
  changes r, to
  requires apart(r, to)
  returns some n where r.start == old r.start + uint32(n) and uint32(n) <= 1 and
    memory(to.bytes, n) == r.data[old r.start .. r.start]
contract fixed::take(r: shared::Ring&, to: shared::Cell&)
  by reader
  changes r, to
  requires apart(r, to)
  returns some n where r.start == old r.start + uint32(n) and uint32(n) <= 1 and
    memory(to.bytes, n) == r.data[old r.start .. r.start]
```

A function can also say where a byte is. Whoever asks it knows that this is a byte of the ring, and may read it for as long as its place is not given up. A ring of one byte is enough to show this.

```stemma
contract shared::front(r: const shared::Ring&)
  by reader
  requires r.start < r.end
  returns some p where
    p.at == r.bytes + (if uint32(r.first) < uint32(r.size) then uint32(r.first) else uint32(r.first) - uint32(r.size)) and
    memory(p.at, 1) == r.data[r.start .. r.start + 1]
contract broken::first(r: shared::Ring&)
  by reader
  changes r
  requires r.start < r.end and uint32(r.size) == 1
  returns some b where r.start == old r.start + 1 and uint8(b) <= 255
contract fixed::first(r: shared::Ring&)
  by reader
  changes r
  requires r.start < r.end and uint32(r.size) == 1
  returns some b where r.start == old r.start + 1 and uint8(b) <= 255
```

Nobody changes a constant, so it can be read at any time. Other bytes could be a part of the ring.

```stemma
contract broken::name(r: shared::Ring&, notes: const u8*)
  by reader
  requires readable(notes, 4)
  returns some b where uint8(b) <= 255
contract fixed::name(r: shared::Ring&, notes: const u8*)
  by reader
  requires readable(notes, 4)
  returns some b where uint8(b) <= 255
```

How many bytes are copied at once can depend on what somebody asks for. They have to fit, and must not be copied onto each other.

```stemma
contract broken::shift(b: shared::Block&, n: uint32)
  changes b
  requires n <= 4
  unspecified
contract broken::fit(b: shared::Block&, from: const u8*, n: uint32)
  let data = memory(from, n)
  changes b
  requires readable(from, n) and apart(b, from, n)
  returns some last where n < 8 or uint8(last) == data[7]
contract fixed::shift(b: shared::Block&, n: uint32)
  changes b
  requires n <= 4
  unspecified
contract fixed::fit(b: shared::Block&, from: const u8*, n: uint32)
  let data = memory(from, n)
  changes b
  requires readable(from, n) and apart(b, from, n)
  returns some last where n < 8 or uint8(last) == data[7]
contract unsupported::local(n: uint32, from: const u8*)
  requires readable(from, n)
  unspecified
```

A new ring gets memory that may hold nothing yet. It must not use more of it than there is.

```stemma
contract broken::Fresh::Fresh(this, memory: u8*, length: uint32)
  requires writable(memory, length) and 0 < length <= 2^30
  changes this
  leaves uint32(this.ring.first) == 0 and uint32(this.ring.next) == 0
contract fixed::Fresh::Fresh(this, memory: u8*, length: uint32)
  requires writable(memory, length) and 0 < length <= 2^30
  changes this
  leaves uint32(this.ring.first) == 0 and uint32(this.ring.next) == 0
```

Whoever lends memory to somebody who will write to it needs to know that it is no constant. That bytes can be read does not say so.

```stemma
contract shared::lend(to: shared::Loan&, memory: u8*)
  requires writable(memory, 4)
  changes to
  leaves to.at == memory
contract broken::lend_names(to: shared::Loan&)
  changes to
  unspecified
contract fixed::lend_names(to: shared::Loan&, own: fixed::Notes&)
  requires apart(to, own) and writable(own.bytes, 4)
  changes to, own
  unspecified
contract broken::hand_on(to: shared::Loan&, memory: u8*)
  requires readable(memory, 4)
  changes to
  unspecified
contract fixed::hand_on(to: shared::Loan&, memory: u8*)
  requires writable(memory, 4)
  changes to
  unspecified
```

A claim about a loop can also be about a variable whose address the code uses.

```stemma
contract broken::climb(n: uint32)
  returns n
loop 1 of broken::climb(n: uint32)
  keeps uint32(at) <= n
contract fixed::climb(n: uint32)
  returns n
loop 1 of fixed::climb(n: uint32)
  keeps uint32(at) <= n
```
