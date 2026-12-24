# Contracts for sequence.cpp

```stemma
define distance(a: uint32, b: uint32) = uint32(b - a)
define before(a: uint32, b: uint32) = 0 < distance(a, b) < 2^31
define opposite(a: uint32, b: uint32) = distance(a, b) == 2^31

contract operator<(a: Sequence, b: Sequence)
  when opposite(a.value_, b.value_):  unspecified
  otherwise:                          returns before(a.value_, b.value_)
```

```stemma
contract broken::before(a: Sequence, b: Sequence)
  when opposite(a.value_, b.value_):  unspecified
  otherwise:                          returns before(a.value_, b.value_)
contract fixed::before(a: Sequence, b: Sequence)
  when opposite(a.value_, b.value_):  unspecified
  otherwise:                          returns before(a.value_, b.value_)
```

Neither of two opposite numbers comes first.

```stemma
contract broken::order(a: Sequence, b: Sequence)
  when before(a.value_, b.value_):  returns -1
  when before(b.value_, a.value_):  returns 1
  otherwise:                        returns 0
contract fixed::order(a: Sequence, b: Sequence)
  when before(a.value_, b.value_):  returns -1
  when before(b.value_, a.value_):  returns 1
  otherwise:                        returns 0
```

What a function requires is also what its built-in checks may rely on.

```stemma
contract broken::slot(n: uint32)
  requires n < 8
  when n == 0:  returns 2^24
  otherwise:    unspecified
contract fixed::slot(n: uint32)
  requires n < 8
  when n == 0:  returns 2^20
  otherwise:    unspecified
```
