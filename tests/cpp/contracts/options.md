# Contracts for options.cpp

Whoever has a view may read all of it. An option takes as many bytes as it says, and there may be any number of them.

```stemma
type shared::View
  always readable(data_, length_)

define length_at(data: sequence of uint8, at: int) =
  if at + 1 < size(data) then data[at + 1] else 0

define right(data: sequence of uint8, at: int) =
  length_at(data, at) >= 2 and at + length_at(data, at) <= size(data) and
  (data[at] != 1 or length_at(data, at) == 3)

define all_right(data: sequence of uint8, at: int) =
  at >= size(data) or (right(data, at) and all_right(data, at + length_at(data, at)))
  decreases size(data) - at
```

Where the last option of a kind starts, or -1.

```stemma
define last(data: sequence of uint8, kind: int, at: int) =
  if at >= size(data) or not right(data, at) then -1
  else if last(data, kind, at + length_at(data, at)) >= 0
    then last(data, kind, at + length_at(data, at))
  else if data[at] == kind then at
  else -1
  decreases size(data) - at

define limit_from(limit: shared::Maybe, data: sequence of uint8, at: int) =
  if at < 0 then not limit.filled_ else limit.filled_ and uint8(limit.value_) == data[at + 2]

define name_from(name: shared::View, start: pointer, data: sequence of uint8, at: int) =
  if at < 0 then uint64(name.length_) == 0
  else right(data, at) and name.data_ == start + at + 2 and uint64(name.length_) == data[at + 1] - 2
```

The broken one mixes up two bytes.

```stemma
contract broken::read(from: const View&)
  let start = from.data_
  let data = memory(from.data_, from.length_)
  requires uint64(from.length_) < 2^32
  when all_right(data, 0):
    returns some r where r.right
      and limit_from(r.options.limit, data, last(data, 1, 0))
      and name_from(r.options.name, start, data, last(data, 2, 0))
  otherwise:
    returns some r where not r.right
loop 1 of broken::read(from: const View&)
  let start = from.data_
  let data = memory(from.data_, from.length_)
  let here = uint64(at)
  keeps here <= size(data)
  keeps all_right(data, here) == all_right(data, 0)
  keeps
    if last(data, 1, here) >= 0 then last(data, 1, here) == last(data, 1, 0)
    else limit_from(found.limit, data, last(data, 1, 0))
  keeps
    if last(data, 2, here) >= 0 then last(data, 2, here) == last(data, 2, 0)
    else name_from(found.name, start, data, last(data, 2, 0))
contract fixed::read(from: const View&)
  let start = from.data_
  let data = memory(from.data_, from.length_)
  requires uint64(from.length_) < 2^32
  when all_right(data, 0):
    returns some r where r.right
      and limit_from(r.options.limit, data, last(data, 1, 0))
      and name_from(r.options.name, start, data, last(data, 2, 0))
  otherwise:
    returns some r where not r.right
loop 1 of fixed::read(from: const View&)
  let start = from.data_
  let data = memory(from.data_, from.length_)
  let here = uint64(at)
  keeps here <= size(data)
  keeps all_right(data, here) == all_right(data, 0)
  keeps
    if last(data, 1, here) >= 0 then last(data, 1, here) == last(data, 1, 0)
    else limit_from(found.limit, data, last(data, 1, 0))
  keeps
    if last(data, 2, here) >= 0 then last(data, 2, here) == last(data, 2, 0)
    else name_from(found.name, start, data, last(data, 2, 0))
```

Nothing says what a source is made of, so what it promises can only be assumed.

```stemma
contract shared::Source::next(this, below: uint8)
  requires below > 0
  returns some r where uint8(r) < below
  assumed because "every source has to keep below the limit"
contract broken::pick(from: Source&, below: uint8)
  requires below > 0
  returns some r where uint8(r) < below
contract fixed::pick(from: Source&, below: uint8)
  requires below > 0
  returns some r where uint8(r) < below
```

What is asked for stands with the contracts that say it. Nothing counts as met
if one of them does not hold.

```stemma
requirement "Rule 1"
  says "The function picks something below the limit"
  met by fixed::pick
requirement "Rule 2"
  says "Every function picks something below the limit"
  met by fixed::pick,
    broken::pick
requirement "Rule 3"
  says "Every source keeps below the limit"
  met by shared::Source::next
requirement "Rule 4"
  says "Sources can be closed"
  met by shared::Source::close
requirement "Rule 5"
  says "The function picks something else each time"
  not met because "a source does not say what it gave before"
```
