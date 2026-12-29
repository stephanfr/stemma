# The receive buffer

What a connection has received waits in a buffer until the application reads it. The stack adds bytes at one end, the application takes them out at the other one, and both can be at work at the same time. Segments can also arrive out of order. Then the stack puts their bytes where they belong, past a gap, and keeps a list of these ranges until the gap is filled.

The buffer is a [byte ring](byte-ring.md) and a [wake flag](wake-flag.md). All that is said there holds here too. This chapter does not cover the function `write` yet.

```stemma
type minimaltcpip::tcp_receive_buffer<>
  tasks application, stack
  application is consumer of ring_, waiter of reader_waiting_
  stack is producer of ring_, waker of reader_waiting_
  stack changes finished_ where uint32(finished_) == 1 or uint32(finished_) == uint32(old finished_)
  stack changes window_update_at_
  stack owns ranges_, writes_
  always ring_.start <= ring_.read <= ring_.end
```

Only the stack looks at the list of ranges, always under its lock. So that is ordinary memory. In between `start` and `read` are the bytes that the application was given by its last read. It may look at them until the next one.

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
