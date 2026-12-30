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

## Objects inside of others

A room has a lamp and a bell, and each of the two says who may do what with it. The room says which of its tasks is which one there. The keeper also has a note that nobody else looks at. What is said about the note only has to be true between two calls, but what is said about the lamp has to be true all the time.

```stemma
type Lamp
  tasks lighter, watcher
  lighter changes level
type Bell
  tasks sleeper, ringer
  sleeper changes up where uint32(up) == 1 or uint32(up) == uint32(old up)
  ringer changes up where uint32(up) == 0 or uint32(up) == uint32(old up)
type Room
  tasks keeper, visitor
  keeper is watcher of lamp, sleeper of bell
  visitor is lighter of lamp, ringer of bell
  keeper owns note
  always uint32(note) <= 10
  always uint32(lamp.level) <= 100
```

```stemma
contract broken.notes(r: Room&)
  by keeper
  changes r.note
  unspecified
contract fixed.notes(r: Room&)
  by keeper
  changes r.note
  unspecified
contract broken.meddles(r: const Room&)
  by visitor
  unspecified
contract fixed.meddles(r: const Room&)
  by keeper
  unspecified
```

Whoever lights the lamp knows nothing of the room. So the room looks at what the code does with its lamp.

```stemma
contract fixed.light(l: Lamp&, to: uint32)
  by lighter
  changes l
  unspecified
contract broken.brighten(r: Room&)
  by visitor
  changes r
  unspecified
contract fixed.brighten(r: Room&)
  by visitor
  changes r
  unspecified
contract unsupported.lights(r: Room&)
  by keeper
  changes r
  unspecified
```

Only the lighter can say exactly how bright the lamp is. The keeper may look as well, since that changes nothing, and knows from the room how bright it can be at most. So the tool looks at what the code does then.

```stemma
contract fixed.glance(l: const Lamp&)
  by lighter
  returns some n where uint32(n) == uint32(l.level)
contract broken.sees(r: const Room&)
  by keeper
  unspecified
contract fixed.sees(r: const Room&)
  by keeper
  unspecified
```

A flash of the lamp ends with the lamp out. All of its steps are still looked at, since the lamp may be too bright for the room in between. After the call it only matters what the contract says. The first broken one breaks the rule of the room with a step inside of the call, the second one does not do what the contract requires, and the third one takes the lamp to be lit after it.

```stemma
contract fixed.flash(l: Lamp&, to: uint32)
  by lighter
  changes l
  requires uint32(to) >= 1
  leaves uint32(l.level) == 0
contract broken.signals(r: Room&)
  by visitor
  changes r
  unspecified
contract broken.blinks(r: Room&)
  by visitor
  changes r
  unspecified
contract broken.counts(r: Room&)
  by visitor
  changes r
  unspecified
contract fixed.signals(r: Room&)
  by visitor
  changes r
  unspecified
```

A cabinet has a rack with eight places. Which of them is filled is only known when the code runs, so the tool sees no more than that it is one of the rack. It is the rack that says whose they are. The broken one can hit its state, which belongs to the visitor.

```stemma
type Rack
  tasks filler, watcher
  filler owns places
  watcher changes state
type Cabinet
  tasks keeper, visitor
  keeper is filler of rack
  visitor is watcher of rack
  keeper owns label
contract broken.puts(c: Cabinet&, i: uint32)
  by keeper
  changes c
  unspecified
contract fixed.puts(c: Cabinet&, i: uint32)
  by keeper
  changes c
  unspecified
```

## A new object

What the rules of a shelf say about its places has to be true once the shelf is made, not before that. The broken one leaves half of them unwritten.

```stemma
type Shelf
  tasks keeper, visitor
  keeper changes state where uint32(state) >= uint32(old state)
  always readable(places, 8)
contract broken.builds()
  returns some s where uint32(s.state) == 0
contract fixed.builds()
  returns some s where uint32(s.state) == 0
```

## A loop around it

The writer adds several bytes, one at a time, until there is no room. `old r.end` is where the ring ended when the function was called. None of the calls in the loop loses a byte that is at its place, so the loop loses none either.

```stemma
contract broken.fill(r: Ring&, p: const uint8_t*, n: uint32)
  by writer
  changes r
  requires apart(r, p, n) and memory(p, n) == r.data[r.end .. r.end + n]
  returns some k where uint32(k) <= n and r.end == old r.end + uint32(k)
loop 1 of broken.fill(r: Ring&, p: const uint8_t*, n: uint32)
  keeps uint32(i) <= n and r.end == old r.end + uint32(i)
contract fixed.fill(r: Ring&, p: const uint8_t*, n: uint32)
  by writer
  changes r
  requires apart(r, p, n) and memory(p, n) == r.data[r.end .. r.end + n]
  returns some k where uint32(k) <= n and r.end == old r.end + uint32(k)
loop 1 of fixed.fill(r: Ring&, p: const uint8_t*, n: uint32)
  keeps uint32(i) <= n and r.end == old r.end + uint32(i)
```

The keeper goes to sleep while the lamp is out, and wants to be woken when it is lit. If the keeper looks first and then puts up the bell, the visitor may light the lamp in between and find no bell. The visitor must not look for the bell before the lamp is lit either.

```stemma
contract broken.sleeps(r: Room&)
  by keeper
  changes r
  returns some lit where lit or waits(r.bell.up, uint32(r.lamp.level) > 0)
contract fixed.sleeps(r: Room&)
  by keeper
  changes r
  returns some lit where lit or waits(r.bell.up, uint32(r.lamp.level) > 0)
contract broken.rings(r: Room&)
  by visitor
  changes r
  returns some wake where wake or nobody_waits(r.bell.up, uint32(r.lamp.level) > 0)
contract fixed.rings(r: Room&)
  by visitor
  changes r
  returns some wake where wake or nobody_waits(r.bell.up, uint32(r.lamp.level) > 0)
```

The keeper can also put up the bell when a second look finds the lamp out. If the visitor lights it between the two looks, the keeper goes to sleep without a bell. `read` of the TCP receive buffer once had this fault. Without the visitor nothing goes wrong, so there is no example that could be run, and the question stays open. The broken keeper puts up no bell at all after finding the lamp out, which goes wrong without a visitor too. The corrected keeper always puts up the bell after finding the lamp out, and looks again.

```stemma
contract broken.naps(r: Room&)
  by keeper
  changes r
  returns some lit where lit or waits(r.bell.up, uint32(r.lamp.level) > 0)
contract open.naps(r: Room&)
  by keeper
  changes r
  returns some lit where lit or waits(r.bell.up, uint32(r.lamp.level) > 0)
contract fixed.naps(r: Room&)
  by keeper
  changes r
  returns some lit where lit or waits(r.bell.up, uint32(r.lamp.level) > 0)
```
