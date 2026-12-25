# Contracts for checksum.cpp

```stemma
define word(data: sequence of uint8, k: int) = 256 * data[2 * k] + data[2 * k + 1]
define total(data: sequence of uint8, words: int) = sum of word(data, k) for 0 <= k < words
define carried(n: int) = if n == 0 then 0 else 1 + (n - 1) mod 65535
```

A byte outside a sequence counts as 0, which is just what the checksum wants after an odd number of bytes. All of these functions take fewer than 2^31 bytes, so that `i + 2` does not wrap around.

Its loop may go one past an odd length.

```stemma
contract broken::past_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of broken::past_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(i) <= size + 1
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
contract fixed::past_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of fixed::past_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(i) <= size + 1
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
```

```stemma
contract broken::low_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of broken::low_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
contract fixed::low_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of fixed::low_odd(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
```

```stemma
contract broken::no_carry(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of broken::no_carry(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
contract fixed::no_carry(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  requires size < 2^31
  requires readable(data, size)
  returns uint16(65535 - carried(total(bytes, (size + 1) div 2)))
loop 1 of fixed::no_carry(data: const unsigned char*, size: uint32)
  let bytes = memory(data, size)
  keeps uint32(sum) < 2^16
  keeps carried(uint32(sum)) == carried(total(bytes, uint32(i) div 2))
```
