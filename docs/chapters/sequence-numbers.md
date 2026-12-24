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
define before(a: uint32, b: uint32) = 0 < distance(a, b) < 2^31
define opposite(a: uint32, b: uint32) = distance(a, b) == 2^31
```

Two *opposite* numbers are exactly half the space apart. Counting forward from either one takes equally long, so neither is before the other. Valid traffic never leads to such a comparison: a window is less than 2^30 bytes, and its numbers lie within a window of each other. A forged or badly damaged segment can still carry any number at all.

## Less than

The class `tcp_sequence` holds one number, `value_`. Its `<` means “comes before”.

```stemma
contract minimaltcpip::operator<(first: tcp_sequence, second: tcp_sequence)
  let ahead = distance(first.value_, second.value_)
  when ahead == 0:         returns false
  when 0 < ahead < 2^31:   returns true
  when ahead == 2^31:      unspecified
  when ahead > 2^31:       returns false
```

> **In other words** *(written by Stemma from the contract)*
>
> `first < second` is true if `second` is between 1 and 2,147,483,647 after `first`. It is false if they are equal, or if `second` is more than 2,147,483,648 after `first`. If it is exactly 2,147,483,648 after, the contract does not say what the result is.
>
> | `first` | `second` | distance | `first < second` |
> | --- | --- | --- | --- |
> | 1000 | 1000 | 0 | false |
> | 1000 | 2460 | 1460 | true |
> | 4294967000 | 1164 | 1460 | true |
> | 2460 | 1000 | 4294965836 | false |
> | 0 | 2147483648 | 2147483648 | *not specified* |

We leave the case of opposite numbers open on purpose. The code happens to answer true both ways, so `a < b` and `b < a` hold at once. Nobody should rely on that. Code that compares numbers straight from the network must be correct whichever answer it gets, and its own proof will demand that.

## The other comparisons

These follow from `<`, and from the words defined above.

```stemma
contract minimaltcpip::operator>(first: tcp_sequence, second: tcp_sequence)
  when opposite(first.value_, second.value_):  unspecified
  otherwise:  returns before(second.value_, first.value_)

contract minimaltcpip::operator<=(first: tcp_sequence, second: tcp_sequence)
  when opposite(first.value_, second.value_):  unspecified
  otherwise:  returns first == second or before(first.value_, second.value_)

contract minimaltcpip::operator>=(first: tcp_sequence, second: tcp_sequence)
  when opposite(first.value_, second.value_):  unspecified
  otherwise:  returns first == second or before(second.value_, first.value_)
```

## What this order cannot do

“Before” is not an order in the usual sense, because it runs in a circle. 0 is before 1,500,000,000, which is before 3,000,000,000, which is before 0. Sorting arbitrary sequence numbers therefore makes no sense. Within one window there is no such problem.

## The same rule elsewhere

The receive buffer counts its writes in a number that wraps too, and compares two counts with a function of its own. The same words describe it.

```stemma
contract minimaltcpip::tcp_receive_buffer::before(first: uint32, second: uint32)
  when opposite(first, second):  unspecified
  otherwise:  returns before(first, second)
```
