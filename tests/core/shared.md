# Contracts for shared.core

Two tasks use a ring at the same time: the writer puts bytes in, and the reader takes them out. The code only keeps where the bytes start and end, and starts over after twice the size. So a full ring is not taken for an empty one.

```stemma
type Ring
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

The writer adds one byte if there is room. It can go wrong by not looking for room, by saying that the byte is there too early, by putting it in the wrong place or nowhere, and by reading what the reader changes as if nobody else did.

```stemma
contract broken.full(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract fixed.full(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract broken.early(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract fixed.early(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract broken.place(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract fixed.place(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract broken.lost(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract fixed.lost(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract broken.plain(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
contract fixed.plain(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end + uint8(n) and uint8(n) <= 1
```

The reader takes one byte. Once it has said so, the byte may be overwritten at any time.

```stemma
contract broken.take(r: Ring&)
  by reader
  changes r
  returns some b where old r.start <= r.start <= old r.start + 1
contract fixed.take(r: Ring&)
  by reader
  changes r
  returns some b where old r.start <= r.start <= old r.start + 1
```

Or it only looks where the first byte is.

```stemma
contract broken.peek(r: const Ring&, v: View)
  by reader
  requires r.start < r.end
  returns some w where memory(w.data, 1) == r.data[r.start .. r.start + 1]
contract fixed.peek(r: const Ring&, v: View)
  by reader
  requires r.start < r.end
  returns some w where memory(w.data, 1) == r.data[r.start .. r.start + 1]
```

It may drop all there is, but not by moving the end.

```stemma
contract broken.clear(r: Ring&)
  by reader
  changes r
  leaves old r.end <= r.start <= r.end
contract fixed.clear(r: Ring&)
  by reader
  changes r
  leaves old r.end <= r.start <= r.end
```

A gate has a number that never gets lower.

```stemma
type Gate
  tasks owner, guest
  guest changes state where uint32(state) >= uint32(old state)
```

The guest raises it, or tries to.

```stemma
contract broken.opens(g: Gate&)
  by guest
  changes g
  unspecified
contract fixed.opens(g: Gate&)
  by guest
  changes g
  unspecified
contract broken.writes(g: Gate&)
  by guest
  changes g
  unspecified
contract fixed.writes(g: Gate&)
  by guest
  changes g
  unspecified
```

The owner looks at it twice, or until it is no longer 0.

```stemma
contract broken.watch(g: const Gate&)
  by owner
  unspecified
contract fixed.watch(g: const Gate&)
  by owner
  unspecified
contract open.watch(g: const Gate&)
  by owner
  unspecified
contract broken.wait(g: const Gate&)
  by owner
  unspecified
contract fixed.wait(g: const Gate&)
  by owner
  unspecified
contract broken.reads(g: const Gate&)
  by owner
  unspecified
contract fixed.reads(g: const Gate&)
  by owner
  unspecified
```

Some functions belong to both tasks. Then they have to be right whichever task calls them. The writer must not give up places.

```stemma
contract broken.drop(r: Ring&)
  by reader, writer
  changes r
  unspecified
contract fixed.drop(r: Ring&)
  by reader, writer
  changes r
  unspecified
```

The writer can also put a byte at its place first, and move the end later. In between, `holds` says that the byte is there.

```stemma
contract broken.ahead(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end and uint8(n) <= 1 and holds(r.data[r.end .. r.end + uint8(n)])
contract fixed.ahead(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  returns some n where r.end == old r.end and uint8(n) <= 1 and holds(r.data[r.end .. r.end + uint8(n)])
```

```stemma
contract broken.move(r: Ring&)
  by writer
  changes r
  requires r.end < r.start + uint32(r.size) and holds(r.data[r.end .. r.end + 1])
  leaves r.end == old r.end + 1
contract fixed.move(r: Ring&)
  by writer
  changes r
  requires r.end < r.start + uint32(r.size) and holds(r.data[r.end .. r.end + 1])
  leaves r.end == old r.end + 1
```

No function may overwrite a byte that is already at its place. Nothing has to be said for that. So a byte that was put further ahead is still there after another one was added before it.

```stemma
contract broken.keep(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  unspecified
contract fixed.keep(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  unspecified
```

```stemma
contract fixed.later(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1) and memory(p, 1) == r.data[r.end .. r.end + 1]
  requires holds(r.data[r.end + 1 .. r.end + 2]) and r.end + 2 <= r.start + uint32(r.size)
  leaves old r.end <= r.end <= old r.end + 2
```

A new ring needs memory, which may hold nothing yet. It must not take more of it than there is.

```stemma
contract broken.make(r: Ring&, p: uint8_t*, n: uint32)
  requires writable(p, uint32(n)) and 0 < uint32(n) <= 2^30
  changes r
  leaves r.start == r.end
contract fixed.make(r: Ring&, p: uint8_t*, n: uint32)
  requires writable(p, uint32(n)) and 0 < uint32(n) <= 2^30
  changes r
  leaves r.start == r.end
```

One contract can rest on another. A task does not call what belongs to another one, and somebody has to say which task it is.

```stemma
contract fixed.twice(r: Ring&, p: const uint8_t*)
  by writer
  changes r
  requires apart(r, p, 1)
  requires memory(p, 1) == r.data[r.end .. r.end + 1] and memory(p, 1) == r.data[r.end + 1 .. r.end + 2]
  returns some n where old r.end <= r.end <= old r.end + 2
contract unsupported.calls(r: Ring&)
  by writer
  changes r
  unspecified
contract unsupported.nobody(r: Ring&)
  changes r
  unspecified
```
