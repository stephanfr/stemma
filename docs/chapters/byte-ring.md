# The byte ring

Bytes on their way through a TCP connection wait in a ring: a piece of memory that is used from the beginning again once its end is reached. Two tasks use it at the same time and without a lock. The *producer* puts bytes in, the *consumer* takes them out. This chapter says what each of them can rely on, whatever the other one does in the meantime.

## What a ring holds

Think of all bytes that will ever pass through the ring as one endless stream. The ring then holds a part of that stream, from `start` up to but not including `end`. Both only ever move forward. The code cannot store numbers that grow without end. It keeps what is left after dividing them by the *span*, which is twice the size of the ring. That way a full ring looks different from an empty one.

The highest bit of `end_` is no part of the position. It is the *seal*: once it is set, nothing more can be added.

```stemma
type minimaltcpip::byte_ring
  tasks producer, consumer
  stream data
  position start is uint32(start_) every uint32(indices_.span_)
  position read  is uint32(read_) every uint32(indices_.span_)
  position end   is uint32(end_) mod 2^31 every uint32(indices_.span_)
  always uint64(storage_.length_) <= 2^30
  always uint32(indices_.span_) == (if uint64(storage_.length_) == 0 then 2 else 2 * uint64(storage_.length_))
  always start <= end <= start + uint64(storage_.length_)
  ring memory(storage_.data_, storage_.length_) holds data[start .. end]
  consumer changes start_, read_
  producer changes end_ where uint32(old end_) < 2^31 or uint32(end_) == uint32(old end_)
  consumer changes end_ where uint32(end_) mod 2^31 == uint32(old end_) mod 2^31
                          and uint32(end_) >= uint32(old end_)
```

`read` is only used by the receive buffer, which hands out bytes first and gives up their place later. The send buffer leaves it alone, so nothing general can be said about where it is.

The consumer may set the seal, but it may neither take it back nor move the end. The producer moves the end only while there is no seal, and does not take it back either.

## Adding bytes

The producer adds as many bytes as fit, possibly none. What it adds are the next bytes of the stream: that is what the second requirement says about the bytes it is given.

```stemma
contract minimaltcpip::byte_ring::append(this, bytes: byte_view)
  by producer
  changes this
  requires apart(this, bytes.data_, bytes.length_)
  requires memory(bytes.data_, bytes.length_) == this.data[this.end .. this.end + uint64(bytes.length_)]
  returns some n where
    uint64(n) <= uint64(bytes.length_) and this.end == old this.end + uint64(n)
```

The receive buffer adds bytes in two steps, because segments can arrive out of order. It first puts them where they belong, `offset` bytes past the end, and moves the end once the gap before them is filled. In between, `holds` says that they are there. No function of the producer may write over them, which is proved for each one. It leaves out bytes only if there is no room for them, or if the ring is sealed.

```stemma
contract minimaltcpip::byte_ring::put_past_end(this, offset: uint64, bytes: byte_view)
  by producer
  changes this
  requires apart(this, bytes.data_, bytes.length_)
  requires memory(bytes.data_, bytes.length_) == this.data[this.end + offset .. this.end + offset + uint64(bytes.length_)]
  returns some n where
    this.end == old this.end and uint64(n) <= uint64(bytes.length_) and
    (uint64(n) == 0 or offset + uint64(n) <= this.start + uint64(this.storage_.length_) - this.end) and
    (uint64(n) == uint64(bytes.length_) or uint32(this.end_) >= 2^31 or offset + uint64(n) >= old this.start + uint64(this.storage_.length_) - this.end) and
    holds(this.data[this.end + offset .. this.end + offset + uint64(n)])
```

`extend` moves the end. It adds all that it is asked for if there is room and no seal. The receive buffer relies on that, since it never looks at the result.

```stemma
contract minimaltcpip::byte_ring::extend(this, length: uint64)
  by producer
  changes this
  requires holds(this.data[this.end .. this.end + length])
  returns some n where
    uint64(n) <= length and this.end == old this.end + uint64(n) and
    (uint64(n) == length or uint32(this.end_) >= 2^31 or old this.end + length > old this.start + uint64(this.storage_.length_))
loop 1 of minimaltcpip::byte_ring::extend(this, length: uint64)
  keeps uint32(end) < 2^31 or uint32(this.end_) >= 2^31
```

## Sealing

Either task may seal the ring, while the producer may still be adding something. Whoever asks whether the ring is sealed gets an answer that was right at some moment during the call.

```stemma
contract minimaltcpip::byte_ring::seal(this)
  by producer, consumer
  changes this.end_
  leaves uint32(this.end_) >= 2^31 and this.end >= old this.end

contract minimaltcpip::byte_ring::sealed(this)
  by producer, consumer
  returns some r where (not r or uint32(this.end_) >= 2^31) and (r or uint32(old this.end_) < 2^31)
```

## Looking at what is there

The size of a ring never changes. How much it holds can change while somebody counts, since the producer may add more. So `length` promises no less than what is still there at the end of what was there at the beginning, and no more than all that was there at some time during the call.

```stemma
contract minimaltcpip::byte_ring::capacity(this)
  returns uint64(this.storage_.length_)

contract minimaltcpip::byte_ring::length(this)
  by producer, consumer
  returns some n where old this.end - this.start <= uint64(n) <= this.end - old this.start
```

`remaining` is the free space. The producer can count on what it is told, since only the producer itself makes it less.

```stemma
contract minimaltcpip::byte_ring::remaining(this)
  by producer, consumer
  returns some n where
    old this.start + uint64(this.storage_.length_) - this.end <= uint64(n) <= this.start + uint64(this.storage_.length_) - old this.end
```

`pieces` finds bytes without taking them out, starting `offset` bytes after the first one. They can lie at the end and at the beginning of the memory, hence two pieces. The contract also says where they are. Only so can a caller know that they are the ring's own bytes, which stay as they are until they are consumed.

```stemma
define slot(number: int, size: int) = if number < size then number else if number < 2 * size then number - size else number - 2 * size

contract minimaltcpip::byte_ring::pieces(this, offset: uint64, length: uint64)
  by consumer
  returns some p where
    uint64(p.first_.length_) + uint64(p.second_.length_) <= length and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or offset + uint64(p.first_.length_) + uint64(p.second_.length_) <= this.end - this.start) and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or p.first_.data_ == this.storage_.data_ + slot(uint32(this.start_) + offset, uint64(this.storage_.length_))) and
    (uint64(p.second_.length_) == 0 or p.second_.data_ == this.storage_.data_ and slot(uint32(this.start_) + offset, uint64(this.storage_.length_)) + uint64(p.first_.length_) == uint64(this.storage_.length_)) and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or slot(uint32(this.start_) + offset, uint64(this.storage_.length_)) + uint64(p.first_.length_) <= uint64(this.storage_.length_)) and
    (offset + length > old this.end - this.start or uint64(p.first_.length_) + uint64(p.second_.length_) == length) and
    memory(p.first_.data_, p.first_.length_) == this.data[this.start + offset .. this.start + offset + uint64(p.first_.length_)] and
    memory(p.second_.data_, p.second_.length_) ==
      this.data[this.start + offset + uint64(p.first_.length_) .. this.start + offset + uint64(p.first_.length_) + uint64(p.second_.length_)]
```

## Taking bytes out

`consume` gives up the first bytes, and `length` can be more than there are. After that, the producer may write over them.

```stemma
contract minimaltcpip::byte_ring::consume(this, length: uint64)
  by consumer
  changes this
  leaves old this.start <= this.start <= old this.start + length and
    (this.start == old this.start + length or old this.end <= this.start) and
    (uint32(old this.end_) < 2^31 or uint32(this.end_) >= 2^31 and this.end == old this.end)
```

The receive buffer reads with `next` instead. Each call hands out the next bytes in one piece, and gives up those that the call before handed out. So a piece can be used until the next call.

```stemma
contract minimaltcpip::byte_ring::unread(this)
  by consumer
  requires this.start <= this.read <= this.end
  returns some n where old this.end - this.read <= uint64(n) <= this.end - this.read

contract minimaltcpip::byte_ring::next(this, most: uint64)
  by consumer
  requires this.start <= this.read <= this.end
  changes this
  returns some b where
    this.start == old this.read and this.read == old this.read + uint64(b.length_) and this.read <= this.end and
    uint64(b.length_) <= most and
    (uint64(b.length_) > 0 or most == 0 or old this.end == old this.read) and
    (uint64(b.length_) == 0 or b.data_ == this.storage_.data_ + slot(uint32(old this.read_), uint64(this.storage_.length_))) and
    (uint64(b.length_) == 0 or slot(uint32(old this.read_), uint64(this.storage_.length_)) + uint64(b.length_) <= uint64(this.storage_.length_)) and
    memory(b.data_, b.length_) == this.data[old this.read .. old this.read + uint64(b.length_)]
```

## Making a ring

A ring is given its memory, which may hold nothing yet. It uses no more than 2^30 bytes of it, and is empty at first.

```stemma
type minstd::byte_region
  always writable(data_, length_)

contract minimaltcpip::byte_ring::byte_ring(this, storage: byte_region)
  changes this
  leaves uint64(this.storage_.length_) == (if uint64(storage.length_) <= 2^30 then uint64(storage.length_) else 2^30) and
    (uint64(storage.length_) == 0 or this.storage_.data_ == storage.data_) and
    uint32(this.start_) == 0 and uint32(this.read_) == 0 and uint32(this.end_) == 0
```
