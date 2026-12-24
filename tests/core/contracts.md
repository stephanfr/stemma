# Contracts for the functions in contracts.core

Each contract stands once for a broken function and once for its corrected twin.

```stemma
define distance(a: uint32, b: uint32) = uint32(b - a)
define largest = 100

contract ring.before(a: uint32, b: uint32)
  when distance(a, b) == 2^31:     unspecified
  otherwise:                       returns 0 < distance(a, b) < 2^31
```

What `ring.before` leaves open can be true both ways.

```stemma
contract broken.both(a: uint32, b: uint32)
  returns false
contract fixed.both(a: uint32, b: uint32)
  returns false
```

A caller has to meet what `doubled` requires.

```stemma
contract doubled(n: uint32)
  requires n <= largest
  returns uint32(2 * n)
contract broken.careful(n: uint32)
  when n <= largest:  returns uint32(2 * n)
  otherwise:          unspecified
contract fixed.careful(n: uint32)
  when n <= largest:  returns uint32(2 * n)
  otherwise:          returns n
```

Unbounded integers, and exceptions that are part of the contract.

```stemma
contract broken.days_left(today: int, due: int)
  when due < today:  raises python.ValueError
  otherwise:         returns due - today
contract fixed.days_left(today: int, due: int)
  when due < today:  raises python.ValueError
  otherwise:         returns due - today
contract broken.quiet(today: int, due: int)
  when due < today:  raises python.ValueError
  otherwise:         returns due - today
contract fixed.quiet(today: int, due: int)
  when due < today:  raises python.ValueError
  otherwise:         returns due - today
```

A function that calls itself.

```stemma
contract broken.count_down(n: uint32)
  returns 0
contract fixed.count_down(n: uint32)
  returns 0
```

Something that is not code at all.

```stemma
contract device()
  unspecified
  assumed because "it reads a register of the hardware, which can hold anything"
```

Objects as a whole.

```stemma
contract broken.same(p: Pair)
  returns p
contract fixed.same(p: Pair)
  returns p
```
