# The send buffer

What an application wants to send waits in a buffer until the other end of the connection has acknowledged it. The application adds bytes at one end. The network stack looks at them, sends them, sends them again if they got lost, and finally takes them out. Both can be at work at the same time, each on its own task.

The buffer is a [byte ring](byte-ring.md) and a [wake flag](wake-flag.md). All that is said there holds here too.

```stemma
type minimaltcpip::tcp_send_buffer
  tasks application, stack
  application is producer of ring_, waiter of wants_room_
  stack is consumer of ring_, waker of wants_room_
```

## Making a buffer

A buffer uses the memory that it is given, but no more than 2^30 bytes, and is empty at first.

```stemma
contract minimaltcpip::tcp_send_buffer::tcp_send_buffer(this, storage: byte_region)
  changes this
  leaves uint64(this.ring_.storage_.length_) == (if uint64(storage.length_) <= 2^30 then uint64(storage.length_) else 2^30) and
    (uint64(storage.length_) == 0 or this.ring_.storage_.data_ == storage.data_) and
    uint32(this.ring_.start_) == 0 and uint32(this.ring_.read_) == 0 and uint32(this.ring_.end_) == 0

contract minimaltcpip::tcp_send_buffer::capacity(this)
  returns uint64(this.ring_.storage_.length_)
```

## Adding bytes

The application adds as many bytes as fit. If some are left over, then the buffer has been closed, or the application has to wait until there is room. In that case, the flag was set before the function found the buffer full for the last time. So the stack will see the flag once it has made room.

```stemma
define more_fits(b: minimaltcpip::tcp_send_buffer) = b.ring_.end < b.ring_.start + uint64(b.ring_.storage_.length_) or uint32(b.ring_.end_) >= 2^31

contract minimaltcpip::tcp_send_buffer::append(this, data: byte_view)
  by application
  changes this
  requires apart(this, data.data_, data.length_)
  requires memory(data.data_, data.length_) == this.ring_.data[this.ring_.end .. this.ring_.end + uint64(data.length_)]
  returns some n where
    uint64(n) <= uint64(data.length_) and this.ring_.end == old this.ring_.end + uint64(n) and
    (uint64(n) == uint64(data.length_) or uint32(this.ring_.end_) >= 2^31 or waits(this.wants_room_.set_, more_fits(this)))
loop 1 of minimaltcpip::tcp_send_buffer::append(this, data: byte_view)
  keeps uint64(taken) <= uint64(data.length_) and this.ring_.end == old this.ring_.end + uint64(taken)
```

The stack calls `take_wants_room` after it has made room or closed the buffer, and wakes the application if the answer is yes. If the answer is no, then nobody was waiting at some moment after that.

```stemma
contract minimaltcpip::tcp_send_buffer::take_wants_room(this)
  by stack
  changes this
  returns some r where r or nobody_waits(this.wants_room_.set_, more_fits(this))
```

## What waits to be acknowledged

`start` is the first byte that the other end has not acknowledged. The application may add more while the stack counts, so `length` can be too low, but never too high.

```stemma
contract minimaltcpip::tcp_send_buffer::length(this)
  by stack
  returns some n where old this.ring_.end - this.ring_.start <= uint64(n) <= this.ring_.end - this.ring_.start
```

A segment carries at most 1460 bytes. `payload` finds those that start `offset` bytes after the first one that is not acknowledged. If that many were there when it was called, it finds as many as the segment may have. They are the right bytes of the stream, and they stay where they are: the contract says that they lie in the ring, and nobody writes over them there before the stack gives them up.

```stemma
contract minimaltcpip::tcp_send_buffer::payload(this, offset: uint64, length: uint64)
  by stack
  returns some p where
    uint64(p.first_.length_) + uint64(p.second_.length_) <= length and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or offset + uint64(p.first_.length_) + uint64(p.second_.length_) <= this.ring_.end - this.ring_.start) and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or p.first_.data_ == this.ring_.storage_.data_ + slot(uint32(this.ring_.start_) + offset, uint64(this.ring_.storage_.length_))) and
    (uint64(p.second_.length_) == 0 or p.second_.data_ == this.ring_.storage_.data_ and slot(uint32(this.ring_.start_) + offset, uint64(this.ring_.storage_.length_)) + uint64(p.first_.length_) == uint64(this.ring_.storage_.length_)) and
    (uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or slot(uint32(this.ring_.start_) + offset, uint64(this.ring_.storage_.length_)) + uint64(p.first_.length_) <= uint64(this.ring_.storage_.length_)) and
    (offset + length > old this.ring_.end - this.ring_.start or uint64(p.first_.length_) + uint64(p.second_.length_) == (if length <= 1460 then length else 1460)) and
    memory(p.first_.data_, p.first_.length_) == this.ring_.data[this.ring_.start + offset .. this.ring_.start + offset + uint64(p.first_.length_)] and
    memory(p.second_.data_, p.second_.length_) ==
      this.ring_.data[this.ring_.start + offset + uint64(p.first_.length_) .. this.ring_.start + offset + uint64(p.first_.length_) + uint64(p.second_.length_)]
```

`acknowledge` gives up bytes from the start. Being told more than there are does no harm.

```stemma
contract minimaltcpip::tcp_send_buffer::acknowledge(this, length: uint64)
  by stack
  changes this.ring_
  leaves old this.ring_.start <= this.ring_.start <= old this.ring_.start + length and
    (this.ring_.start == old this.ring_.start + length or old this.ring_.end <= this.ring_.start) and
    (uint32(old this.ring_.end_) < 2^31 or uint32(this.ring_.end_) >= 2^31 and this.ring_.end == old this.ring_.end)
```

## Closing

After `seal`, the application can add nothing more, not even with a call that was already running. So the end that the stack sees then is the end of the stream, and a FIN can follow it.

```stemma
contract minimaltcpip::tcp_send_buffer::seal(this)
  by stack
  changes this.ring_.end_
  leaves uint32(this.ring_.end_) >= 2^31 and this.ring_.end >= old this.ring_.end

contract minimaltcpip::tcp_send_buffer::sealed(this)
  by application, stack
  returns some r where (not r or uint32(this.ring_.end_) >= 2^31) and (r or uint32(old this.ring_.end_) < 2^31)
```
