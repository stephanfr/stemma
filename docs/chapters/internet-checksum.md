# The Internet checksum

IPv4, ICMP, UDP and TCP all protect their data with the same 16-bit checksum, which RFC 1071 describes. The sender adds up the data and stores the complement of the sum. The receiver adds everything up again, the stored value included, and gets 0 if nothing was damaged.

## Adding up

The data is read as 16-bit numbers, the high byte first. If the number of bytes is odd, a zero byte is added at the end.

```stemma
define word(data: sequence of uint8, k: int) =
  256 * data[2 * k] + (if 2 * k + 1 < size(data) then data[2 * k + 1] else 0)

define total(data: sequence of uint8, words: int) =
  sum of word(data, k) for 0 <= k < words
```

The bytes `00 01 f2 03 f4 f5 f6 f7`, the example in the RFC, are the words `0001`, `f203`, `f4f5` and `f6f7`. Their total is `2ddf0`, which does not fit into 16 bits.

The checksum uses *one's complement* addition: whatever overflows 16 bits is added back in at the low end. Here the leading 2 is added to `ddf0`, which gives `ddf2`. Each time this happens, 65,536 is replaced by 1, so the number shrinks by 65,535. It ends between 1 and 65,535, unless it was 0 from the start.

```stemma
define carried(n: int) = if n == 0 then 0 else 1 + (n - 1) mod 65535
```

## The checksum

```stemma
contract minimaltcpip::internet_checksum(bytes: byte_view)
  let data = memory(bytes.data_, bytes.length_)
  requires readable(bytes.data_, bytes.length_)
  returns uint16(65535 - carried(total(data, (size(data) + 1) div 2)))
```

For the example this is `220d`. The contract holds for data of any length, odd or even.

What it requires is the promise behind every `byte_view`: there really are `length_` bytes at `data_`, and all of them have been written.

## In two steps

The code first adds up, then carries. That way a checksum can cover data in several pieces. The number between the two steps is not fully carried, and its exact value is nobody's business. What matters is that it carries to the right result, and that it is small enough for the next addition not to overflow.

```stemma
contract minimaltcpip::checksum_add(sum: uint32, bytes: byte_view)
  let data = memory(bytes.data_, bytes.length_)
  requires readable(bytes.data_, bytes.length_)
  requires sum < 2^19
  returns some result where
    (uint32(result) < 2^17 or uint32(result) <= sum) and
    carried(uint32(result)) == carried(sum + total(data, (size(data) + 1) div 2))

contract minimaltcpip::checksum_finish(sum: uint32)
  returns uint16(65535 - carried(sum))
```

## Why the loops are right

A loop is proved by saying what stays true each time around. The first loop has added up the words before position `i`:

```stemma
loop 1 of minimaltcpip::checksum_add(sum: uint32, bytes: byte_view)
  let data = memory(bytes.data_, bytes.length_)
  keeps sum < 2^17 or sum <= old sum
  keeps old sum < 2^19
  keeps carried(sum) == carried(old sum + total(data, uint64(i) div 2))
```

Here `sum` is the variable as it changes, and `old sum` is what the function was given. That `i` is even and never passes the length is simple enough for Stemma to find by itself.

The second loop carries until nothing is left to carry:

```stemma
loop 1 of minimaltcpip::checksum_finish(sum: uint32)
  keeps carried(sum) == carried(old sum)
```
