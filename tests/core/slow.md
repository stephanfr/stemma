# A slow proof

The number in the code is prime.

```stemma
contract factors(a: uint34, b: uint34)
  when 1 < a < 2^17 and 1 < b < 2^17:  returns false
  otherwise:  unspecified
```
