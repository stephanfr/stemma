# The receive buffer

What a connection has received waits in a buffer until the application reads it. The stack adds bytes at one end, the application takes them out at the other one, and both can be at work at the same time. Segments can also arrive out of order. Then the stack puts their bytes where they belong, past a gap, and keeps a list of these ranges until the gap is filled.

The buffer is a [byte ring](byte-ring.md) and a [wake flag](wake-flag.md). All that is said there holds here too.

```stemma
type minimaltcpip::tcp_receive_buffer<>
  tasks application, stack
  application is consumer of ring_, waiter of reader_waiting_
  stack is producer of ring_, waker of reader_waiting_
  stack changes finished_ where uint32(finished_) == 1 or uint32(finished_) == uint32(old finished_)
  stack changes window_update_at_
  stack owns ranges_, writes_
  always ring_.start <= ring_.read <= ring_.end
  always readable(ranges_.elements_.elements_, 20) and
    readable(ranges_.elements_.elements_ + 24, 20) and
    readable(ranges_.elements_.elements_ + 48, 20) and
    readable(ranges_.elements_.elements_ + 72, 20) and
    readable(ranges_.elements_.elements_ + 96, 20)
  always uint32(ring_.end_) < 2^31
  always uint64(ranges_.size_) <= 4
  always in_order(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 0) and
    in_order(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 1) and
    in_order(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 2) and
    in_order(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 3)
  always (uint64(ranges_.size_) <= 0 or range_end(memory(ranges_.elements_.elements_, 120), 0) <= ring_.start + uint64(ring_.storage_.length_) - ring_.end) and
    (uint64(ranges_.size_) <= 1 or range_end(memory(ranges_.elements_.elements_, 120), 1) <= ring_.start + uint64(ring_.storage_.length_) - ring_.end) and
    (uint64(ranges_.size_) <= 2 or range_end(memory(ranges_.elements_.elements_, 120), 2) <= ring_.start + uint64(ring_.storage_.length_) - ring_.end) and
    (uint64(ranges_.size_) <= 3 or range_end(memory(ranges_.elements_.elements_, 120), 3) <= ring_.start + uint64(ring_.storage_.length_) - ring_.end)
  always holds(ring_.data[ring_.end + held_from(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 0) .. ring_.end + held_to(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 0)])
  always holds(ring_.data[ring_.end + held_from(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 1) .. ring_.end + held_to(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 1)])
  always holds(ring_.data[ring_.end + held_from(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 2) .. ring_.end + held_to(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 2)])
  always holds(ring_.data[ring_.end + held_from(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 3) .. ring_.end + held_to(memory(ranges_.elements_.elements_, 120), uint64(ranges_.size_), 3)])
```

Only the stack looks at the list of ranges, always under its lock. So that is ordinary memory. In between `start` and `read` are the bytes that the application was given by its last read. It may look at them until the next one. The ring of this buffer is never sealed, so its end stays below 2^31.

The list has room for five ranges, but there are never more than four of them between two calls. For each one, it has 8 bytes for where the range begins, 8 bytes for where it ends, both counted from the end of the ring, and 4 bytes that say when it was last changed. The ranges are in order, none of them is empty, and there is a gap before each one, since they would otherwise be one range. They all fit into the ring. And above all, the ring holds the right bytes of the stream in every one of them. So nothing is lost or mixed up when a gap is filled later and the end moves past them.

```stemma
define number_at(data: sequence of uint8, at: int) =
  data[at] + 2^8 * data[at + 1] + 2^16 * data[at + 2] + 2^24 * data[at + 3] +
  2^32 * data[at + 4] + 2^40 * data[at + 5] + 2^48 * data[at + 6] + 2^56 * data[at + 7]

define range_begin(list: sequence of uint8, i: int) = number_at(list, 24 * i)
define range_end(list: sequence of uint8, i: int) = number_at(list, 24 * i + 8)
define in_order(list: sequence of uint8, count: int, i: int) =
  i >= count or
  (if i == 0 then 0 else range_end(list, i - 1)) < range_begin(list, i) and range_begin(list, i) < range_end(list, i)
define held_from(list: sequence of uint8, count: int, i: int) = if i < count then range_begin(list, i) else 0
define held_to(list: sequence of uint8, count: int, i: int) = if i < count then range_end(list, i) else 0
```

## Making a buffer

A buffer uses the memory that it is given, but no more than 2^30 bytes, and is empty at first. Its flag is set from the beginning, since the application has not found anything yet.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::tcp_receive_buffer(this, storage: byte_region)
  changes this
  leaves uint64(this.ring_.storage_.length_) == (if uint64(storage.length_) <= 2^30 then uint64(storage.length_) else 2^30) and
    (uint64(storage.length_) == 0 or this.ring_.storage_.data_ == storage.data_) and
    uint32(this.ring_.start_) == 0 and uint32(this.ring_.read_) == 0 and uint32(this.ring_.end_) == 0 and
    uint32(this.finished_) == 0 and uint32(this.reader_waiting_.set_) == 1 and uint64(this.ranges_.size_) == 0

contract minimaltcpip::tcp_receive_buffer<>::capacity(this)
  returns uint64(this.ring_.storage_.length_)
```

## How much there is

Both tasks may ask how many bytes can be read, and how many more fit. The other task can be at work meanwhile, so each answer is only right for some moment during the call. For the application, there are at least as many bytes to read as the answer says, and for the stack, there is at least as much room.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::length(this)
  by application, stack
  returns some n where old this.ring_.end - this.ring_.read <= uint64(n) <= this.ring_.end - old this.ring_.read

contract minimaltcpip::tcp_receive_buffer<>::window(this)
  by application, stack
  returns some n where
    old this.ring_.start + uint64(this.ring_.storage_.length_) - this.ring_.end <= uint64(n) <= this.ring_.start + uint64(this.ring_.storage_.length_) - old this.ring_.end

contract minimaltcpip::tcp_receive_buffer<>::ranges_past_a_gap(this)
  by stack
  returns uint64(this.ranges_.size_)
```

The stack notes how much room it takes for a wider window to be worth an extra segment. Nothing is said yet about when the other end hears of it.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::set_window_update_at(this, free: uint64)
  by stack
  changes this.window_update_at_
  unspecified

contract minimaltcpip::tcp_receive_buffer<>::window_update_due(this)
  by application, stack
  unspecified
```

## The end of the stream

After `finish`, the application knows that nothing more will come. This is never taken back.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::finish(this)
  by stack
  changes this.finished_
  leaves uint32(this.finished_) != 0

contract minimaltcpip::tcp_receive_buffer<>::finished(this)
  by application, stack
  returns some r where (not r or uint32(this.finished_) != 0) and (r or uint32(old this.finished_) == 0)
```

## Writing

`write` takes the bytes of one segment. `offset` says how far they are past the end of what has arrived in order, and the caller has to give the right bytes for that place.

Without a gap, it takes all of them, or as many as there is room for. The answer says how far the end has moved. That can be more than the segment has, if it fills the gap before ranges that came earlier. Past a gap, the end stays where it is, and the answer is 0. The contract does not say which of these bytes are kept, because the list can be full: then the furthest range is forgotten, and the other side sends it again. Whatever is in the list is right, as the rules of the buffer say.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::write(this, data: byte_view, offset: uint64)
  by stack
  changes this
  requires apart(this, data.data_, data.length_)
  requires memory(data.data_, data.length_) == this.ring_.data[this.ring_.end + offset .. this.ring_.end + offset + uint64(data.length_)]
  returns some n where
    this.ring_.end == old this.ring_.end + uint64(n) and
    (offset == 0 or uint64(n) == 0) and
    (offset > 0 or uint64(n) >= uint64(data.length_) or uint64(n) >= old this.ring_.start + uint64(this.ring_.storage_.length_) - old this.ring_.end)
```

## Reading

`read` hands out the oldest bytes that have not been read, in one piece and at most 2048 of them, and gives up those that the read before handed out. They are the right bytes of the stream, and they stay where they are until the next read: the contract says that they lie in the ring, and nobody writes over them there before the application gives them up.

A read that finds nothing has set the flag, and looked again **after** that. So the application can go to sleep, and the stack will see the flag once it has added something. This also means that a read never comes back empty if there were bytes when it was called, since only the application takes any out.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::read(this)
  by application
  changes this
  returns some b where
    uint64(b.length_) <= 2048 and
    this.ring_.start == old this.ring_.read and this.ring_.read == old this.ring_.read + uint64(b.length_) and
    (uint64(b.length_) == 0 or b.data_ == this.ring_.storage_.data_ + slot(uint32(old this.ring_.read_), uint64(this.ring_.storage_.length_))) and
    (uint64(b.length_) == 0 or slot(uint32(old this.ring_.read_), uint64(this.ring_.storage_.length_)) + uint64(b.length_) <= uint64(this.ring_.storage_.length_)) and
    memory(b.data_, b.length_) == this.ring_.data[old this.ring_.read .. old this.ring_.read + uint64(b.length_)] and
    (uint64(b.length_) > 0 or waits(this.reader_waiting_.set_, this.ring_.read < this.ring_.end))
```

## Waking the reader

The stack calls `take_reader_waiting` after it has added bytes, and wakes the reader if the answer is yes. If the answer is no, then nobody was waiting at some moment after that, or there was nothing to read.

```stemma
contract minimaltcpip::tcp_receive_buffer<>::take_reader_waiting(this)
  by stack
  changes this.reader_waiting_
  returns some r where r or nobody_waits(this.reader_waiting_.set_, this.ring_.read < this.ring_.end)
```
