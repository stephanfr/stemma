# Contracts for lists.cpp

Only the ranges that a list counts have a value. What a window has sent is never less than what was confirmed.

```stemma
type shared::List<4>
  always uint64(size_) <= 4
  always readable(items_, 8 * uint64(size_))
type shared::Window
  always 0 <= int32(first) and int32(first) <= int32(next)
```

A contract that names only a part of an object still promises the rules of the whole: `open` subtracts without a check of its own. The broken `restart` moves the first past the next.

```stemma
contract broken::restart(w: Window&)
  changes w.first
  leaves true
contract broken::open(w: Window&)
  changes w.first
  returns some r where int32(r) >= 0
contract fixed::restart(w: Window&)
  changes w.first
  leaves true
contract fixed::open(w: Window&)
  changes w.first
  returns some r where int32(r) >= 0
```

A copy of one of two objects, and a write to one of several places in an array.

```stemma
contract broken::choose(a: const Range&, b: const Range&, first: bool)
  returns some r where if first then r.begin == a.begin and r.end == a.end else r.begin == b.begin and r.end == b.end
contract broken::replace(at: uint64, value: uint32)
  requires at < 4
  returns value
contract fixed::choose(a: const Range&, b: const Range&, first: bool)
  returns some r where if first then r.begin == a.begin and r.end == a.end else r.begin == b.begin and r.end == b.end
contract fixed::replace(at: uint64, value: uint32)
  requires at < 4
  returns value
```

A loop that always takes the same few steps needs no claim: they are followed one by one.

```stemma
contract broken::count()
  returns 8
contract fixed::count()
  returns 8
```

Loops that fill, move and read ranges. That a list never counts more than it holds, that a pointer stays inside, and that whatever is counted has a value is found without a claim. How many they are has to be said.

```stemma
contract broken::without(list: const List<4>&, at: uint64)
  requires at < uint64(list.size_)
  returns uint64(uint64(list.size_) - 1)
loop 1 of broken::without(list: const List<4>&, at: uint64)
  keeps rest.size_ == k and uint64(k) <= uint64(list.size_)
loop 2 of broken::without(list: const List<4>&, at: uint64)
  keeps rest.size_ == list.size_
contract broken::filled(list: const List<4>&)
  unspecified
contract broken::read(data: const u8*, length: uint64)
  requires readable(data, length) and length mod 2 == 0
  returns some r where uint64(r.size_) <= 4
loop 1 of broken::read(data: const u8*, length: uint64)
  keeps uint64(at) mod 2 == 0 and uint64(at) <= length
contract broken::rounds(times: uint32)
  unspecified
contract broken::forget(w: Window&)
  changes w.mode, w.missing
  unspecified
contract fixed::without(list: const List<4>&, at: uint64)
  requires at < uint64(list.size_)
  returns uint64(uint64(list.size_) - 1)
loop 1 of fixed::without(list: const List<4>&, at: uint64)
  keeps rest.size_ == k and uint64(k) <= uint64(list.size_)
loop 2 of fixed::without(list: const List<4>&, at: uint64)
  keeps rest.size_ == list.size_
contract fixed::filled(list: const List<4>&)
  unspecified
contract fixed::read(data: const u8*, length: uint64)
  requires readable(data, length) and length mod 2 == 0
  returns some r where uint64(r.size_) <= 4
loop 1 of fixed::read(data: const u8*, length: uint64)
  keeps uint64(at) mod 2 == 0 and uint64(at) <= length
contract fixed::rounds(times: uint32)
  unspecified
contract fixed::forget(w: Window&)
  changes w.mode, w.missing
  unspecified
```

How often a loop goes around can also depend on what a call before it promised. Only the contract of `most` says that `clear` takes at most four steps, which can then be followed one by one.

```stemma
contract broken::most(wanted: uint64)
  returns some n where uint64(n) <= 4
contract broken::clear(list: List<4>&, wanted: uint64)
  requires uint64(list.size_) == 4
  changes list
  leaves uint64(list.size_) == 4
contract fixed::most(wanted: uint64)
  returns some n where uint64(n) <= 4
contract fixed::clear(list: List<4>&, wanted: uint64)
  requires uint64(list.size_) == 4
  changes list
  leaves uint64(list.size_) == 4
```

A loop that writes to an object of someone else at a place that changes is not followed yet, and so never proved.

```stemma
contract unsupported::remove(list: List<4>&, at: uint64)
  requires at < uint64(list.size_)
  changes list
  leaves uint64(list.size_) == uint64(old list.size_) - 1
loop 1 of unsupported::remove(list: List<4>&, at: uint64)
  keeps list.size_ == old list.size_
```
