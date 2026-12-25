# Contracts for record.cpp

Whoever has a view may read all of it.

```stemma
type shared::View
  always readable(data_, length_)
```

A record is there if its four fixed bytes are, and as many as the last of them says.

```stemma
define complete(data: sequence of uint8) = size(data) >= 4 and data[3] <= size(data) - 4
define shows(record: shared::Record, start: pointer, data: sequence of uint8) =
  uint16(record.number) == 256 * data[0] + data[1] and
  uint8(record.kind) == data[2] and
  record.body.data_ == start + 4 and
  uint64(record.body.length_) == size(data) - 4
```

The broken one reads a byte that may not be there.

```stemma
contract broken::parse(from: const View&)
  let data = memory(from.data_, from.length_)
  when complete(data):
    returns some r where r.there and shows(r.record, from.data_, data)
  otherwise:
    returns some r where not r.there
contract fixed::parse(from: const View&)
  let data = memory(from.data_, from.length_)
  when complete(data):
    returns some r where r.there and shows(r.record, from.data_, data)
  otherwise:
    returns some r where not r.there
```

```stemma
contract broken::count(seen: Seen&, second: bool)
  changes seen
  leaves uint32(seen.first) == uint32(uint32(old seen.first) + (if second then 0 else 1)) and uint32(seen.second) == uint32(uint32(old seen.second) + (if second then 1 else 0))
contract fixed::count(seen: Seen&, second: bool)
  changes seen
  leaves uint32(seen.first) == uint32(uint32(old seen.first) + (if second then 0 else 1)) and uint32(seen.second) == uint32(uint32(old seen.second) + (if second then 1 else 0))
```
