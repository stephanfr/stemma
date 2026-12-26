# Comparing TCP sequence numbers

TCP numbers the bytes it sends, so that the receiver can put them in order and say what has arrived. A sequence number has 32 bits. After 4,294,967,295 comes 0 again, and a long connection passes that point many times.

This makes “which came first?” a real question. Byte 1,164 may well come *after* byte 4,294,967,000. Comparing the two as ordinary numbers gives the wrong answer, and a connection that does so stalls or loses data, but only after it has sent up to four gigabytes.

## Distance

We never ask which number is larger. We ask how far one has to count forward from the first to reach the second, going past zero if necessary.

```stemma
define distance(a: uint32, b: uint32) = uint32(b - a)
```

From 1,000 to 2,460 the distance is 1,460, a typical full segment. From 4,294,967,000 to 1,164 it is also 1,460. From 2,460 back to 1,000 it is 4,294,965,836, nearly all the way around.

A short distance means that the second number is ahead. A very long one means that it is really behind. The line between the two lies halfway around, at 2^31.

```stemma
define before(a: uint32, b: uint32) = 0 < distance(a, b) <= 2^31
```

Two numbers that are exactly half the space apart are *opposite*. Counting forward from either one takes equally long, so here each is before the other. Valid traffic never leads to such a comparison: a window is less than 2^30 bytes, and its numbers lie within a window of each other. A forged or badly damaged segment can still carry any number at all.

## Less than

The class `tcp_sequence` holds one number, `value_`. Its `<` means “comes before”.

```stemma
contract minimaltcpip::operator<(first: tcp_sequence, second: tcp_sequence)
  let ahead = distance(first.value_, second.value_)
  when ahead == 0:         returns false
  when 0 < ahead <= 2^31:  returns true
  when ahead > 2^31:       returns false
```

So 4,294,967,000 `<` 1,164 is true: counting forward from the first to the second takes only 1,460 steps.

For opposite numbers the answer is true both ways: `a < b` and `b < a` hold at once. That is odd, but it has to be settled. A connection in recovery compares the same two numbers twice, once to end the recovery and once to forget where it was to end. If the two answers could differ, it would later look for something that it has forgotten.

## The other comparisons

These follow from `<`, and from the words defined above.

```stemma
contract minimaltcpip::operator>(first: tcp_sequence, second: tcp_sequence)
  returns before(second.value_, first.value_)

contract minimaltcpip::operator<=(first: tcp_sequence, second: tcp_sequence)
  returns not before(second.value_, first.value_)

contract minimaltcpip::operator>=(first: tcp_sequence, second: tcp_sequence)
  returns not before(first.value_, second.value_)
```

So of two opposite numbers neither is `<=` the other.

## What this order cannot do

“Before” is not an order in the usual sense, because it runs in a circle. 0 is before 1,500,000,000, which is before 3,000,000,000, which is before 0. Sorting arbitrary sequence numbers therefore makes no sense. Within one window there is no such problem.

## The same rule elsewhere

The receive buffer counts its writes in a number that wraps too, and compares two counts with a function of its own. The same words describe it.

```stemma
contract minimaltcpip::tcp_receive_buffer::before(first: uint32, second: uint32)
  returns before(first, second)
```
