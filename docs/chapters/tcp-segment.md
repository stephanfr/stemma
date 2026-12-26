# Reading a TCP segment

TCP sends its data in segments. Each begins with a header, which RFC 9293 describes in section 3.1. The parser takes the packet that a segment came in, checks it, and gives its parts back.

## The packet

By now the IP header has been read, for either version. What is left of it is the two addresses, the protocol, and views of the whole packet and of what it carries.

An address is of one version or the other. Both share the same bytes, and `family_` says how many of them are in use: 0 stands for IPv4 with 4 bytes, 1 for IPv6 with 16.

```stemma
type minimaltcpip::ip_address
  always uint8(family_) <= 1
  always readable(ipv6_.bytes_.elements_, if uint8(family_) == 1 then 16 else 4)
```

Neither version can carry more than 65,535 bytes.

```stemma
type minimaltcpip::ip_packet
  always uint64(payload_.length_) < 2^16
```

## The checksum

The checksum of a segment also covers a few things from the IP header, so that a segment that arrives at the wrong place is noticed: both addresses, the protocol and the length of the segment. RFC 9293 calls them the pseudo-header. IPv4 and IPv6 write it in different ways, but it adds up to the same.

```stemma
define address_total(a: minimaltcpip::ip_address) =
  if uint8(a.family_) == 1 then total(memory(a.ipv6_.bytes_.elements_, 16), 8)
  else uint32(a.ipv4_.value_) div 65536 + uint32(a.ipv4_.value_) mod 65536

define pseudo_total(ends: minimaltcpip::ip_endpoints, protocol: int, length: int) =
  address_total(ends.source_) + address_total(ends.destination_) + protocol + length
```

The code adds these up in steps. As with the data itself, only what they carry to matters, and that they stay small enough. Two numbers carry to the same if they differ by a multiple of 65,535, and if neither or both are 0.

```stemma
define alike(a: int, b: int) = (a - b) mod 65535 == 0 and (a == 0) == (b == 0)

contract minimaltcpip::(anonymous namespace)::address_sum(address: const ip_address&)
  returns some sum where
    uint32(sum) < 2^17 and alike(uint32(sum), address_total(address))

contract minimaltcpip::ip_pseudo_header_sum(endpoints: const ip_endpoints&, protocol: uint8, length: uint64)
  requires length < 2^16
  returns some sum where
    uint32(sum) < 2^19 and alike(uint32(sum), pseudo_total(endpoints, protocol, length))

contract minimaltcpip::ip_transport_checksum(endpoints: const ip_endpoints&, protocol: uint8, segment: byte_view)
  let data = memory(segment.data_, segment.length_)
  requires uint64(segment.length_) < 2^16
  returns uint16(65535 - carried(
    pseudo_total(endpoints, protocol, size(data)) + total(data, (size(data) + 1) div 2)))
```

## The options

The upper half of byte 12 is the length of the header, counted in units of 4 bytes. Whatever it has beyond the first 20 bytes are options.

```stemma
define tcp_header_length(data: sequence of uint8) = 4 * (data[12] div 16)
```

An option starts with a byte that says of which kind it is. Kind 0 ends the list, and kind 1 only fills up space. Every other option has a second byte with its length, which counts these two bytes as well. That way a receiver can skip what it does not know.

```stemma
define option_end = 0
define option_filler = 1
define option_mss = 2
define option_window_scale = 3
define option_sack_permitted = 4
define option_sack = 5

define option_size(data: sequence of uint8, at: int, stop: int) =
  if data[at] == option_filler then 1
  else if at + 1 < stop then data[at + 1]
  else 0
```

The kinds that the parser knows have to be of the right length. A selective acknowledgment has as many blocks of 8 bytes as fit.

```stemma
define right_size(kind: int, length: int) =
  if kind == option_filler then length == 1
  else if kind == option_mss then length == 4
  else if kind == option_window_scale then length == 3
  else if kind == option_sack_permitted then length == 2
  else if kind == option_sack then length >= 2 and (length - 2) mod 8 == 0
  else length >= 2

define option_fits(data: sequence of uint8, at: int, stop: int) =
  right_size(data[at], option_size(data, at, stop)) and at + option_size(data, at, stop) <= stop
```

The options from some place on are fine if the first one is, and those after it are too.

```stemma
define options_fit(data: sequence of uint8, at: int, stop: int) =
  at >= stop or data[at] == option_end or
  (option_fits(data, at, stop) and options_fit(data, at + option_size(data, at, stop), stop))
  decreases stop - at
```

If a kind comes more than once, the last one counts. This is where it starts, or 0 if there is none:

```stemma
define later(a: int, b: int) = if a != 0 then a else b

define last_option(data: sequence of uint8, kind: int, at: int, stop: int) =
  if at >= stop or data[at] == option_end or not option_fits(data, at, stop) then 0
  else later(
    last_option(data, kind, at + option_size(data, at, stop), stop),
    if data[at] == kind then at else 0)
  decreases stop - at
```

## What is refused

The parser names the first thing that is wrong.

```stemma
define not_tcp = 1
define tcp_too_short = 2
define tcp_bad_header_length = 3
define tcp_bad_checksum = 4
define tcp_bad_option = 5

define tcp_fault(ends: minimaltcpip::ip_endpoints, protocol: int, data: sequence of uint8) =
  if protocol != 6 then not_tcp
  else if size(data) < 20 then tcp_too_short
  else if tcp_header_length(data) < 20 or tcp_header_length(data) > size(data) then tcp_bad_header_length
  else if carried(pseudo_total(ends, 6, size(data)) + total(data, (size(data) + 1) div 2)) != 65535
    then tcp_bad_checksum
  else if not options_fit(data, 20, tcp_header_length(data)) then tcp_bad_option
  else 0
```

## What is accepted

The control bits are the lower six of byte 13.

```stemma
define odd(n: int) = n mod 2 == 1

define controls(c: minimaltcpip::tcp_control, bits: int) =
  (c.fin_ == odd(bits)) and (c.syn_ == odd(bits div 2)) and (c.rst_ == odd(bits div 4)) and
  (c.psh_ == odd(bits div 8)) and (c.ack_ == odd(bits div 16)) and (c.urg_ == odd(bits div 32))
```

Each option shows in one field. Here `at` is where the option starts, or 0.

```stemma
define mss_from(mss: minstd::optional<unsigned short>, data: sequence of uint8, at: int) =
  if at == 0 then not mss.has_value_ else mss.has_value_ and uint16(mss.value_) == be16(data, at + 2)

define shift_from(shift: minstd::optional<unsigned char>, data: sequence of uint8, at: int) =
  if at == 0 then not shift.has_value_ else shift.has_value_ and uint8(shift.value_) == data[at + 2]

define sack_from(sack: minimaltcpip::byte_view, start: pointer, data: sequence of uint8, at: int) =
  if at == 0 then uint64(sack.length_) == 0
  else covers(sack, start + at + 2, data[at + 1] - 2)

define shows_segment(s: minimaltcpip::tcp_segment, start: pointer, data: sequence of uint8) =
  uint16(s.source_port_.value_) == be16(data, 0) and
  uint16(s.destination_port_.value_) == be16(data, 2) and
  uint32(s.sequence_.value_) == be32(data, 4) and
  uint32(s.acknowledgment_.value_) == be32(data, 8) and
  controls(s.control_, data[13]) and
  uint16(s.window_) == be16(data, 14) and
  uint16(s.urgent_pointer_) == be16(data, 18) and
  mss_from(s.mss_, data, last_option(data, option_mss, 20, tcp_header_length(data))) and
  shift_from(s.window_shift_, data, last_option(data, option_window_scale, 20, tcp_header_length(data))) and
  s.sack_permitted_ == (last_option(data, option_sack_permitted, 20, tcp_header_length(data)) != 0) and
  sack_from(s.sack_, start, data, last_option(data, option_sack, 20, tcp_header_length(data))) and
  covers(s.payload_, start + tcp_header_length(data), size(data) - tcp_header_length(data))
```

## The parser

```stemma
contract minimaltcpip::tcp_segment::parse(packet: const ip_packet&)
  let data = memory(packet.payload_.data_, packet.payload_.length_)
  let fault = tcp_fault(packet.endpoints_, uint8(packet.protocol_), data)
  when fault == 0:
    returns some r where r.has_value_ and shows_segment(r.value_, packet.payload_.data_, data)
  otherwise:
    returns some r where not r.has_value_ and uint32(r.error_) == fault
```

## Why the loop is right

The loop goes from option to option. What it has read so far is in `segment`. Whether the options fit does not change on the way, and of each kind the last one is either still to come, or already shown.

```stemma
loop 1 of minimaltcpip::tcp_segment::parse(packet: const ip_packet&)
  let start = packet.payload_.data_
  let bytes = memory(start, packet.payload_.length_)
  let stop = uint64(header_length)
  let here = uint64(at)
  keeps 20 <= here and here <= stop
  keeps options_fit(bytes, here, stop) == options_fit(bytes, 20, stop)
  keeps
    if last_option(bytes, option_mss, here, stop) != 0
    then last_option(bytes, option_mss, here, stop) == last_option(bytes, option_mss, 20, stop)
    else mss_from(segment.mss_, bytes, last_option(bytes, option_mss, 20, stop))
  keeps
    if last_option(bytes, option_window_scale, here, stop) != 0
    then last_option(bytes, option_window_scale, here, stop) == last_option(bytes, option_window_scale, 20, stop)
    else shift_from(segment.window_shift_, bytes, last_option(bytes, option_window_scale, 20, stop))
  keeps
    if last_option(bytes, option_sack_permitted, here, stop) != 0
    then last_option(bytes, option_sack_permitted, here, stop) == last_option(bytes, option_sack_permitted, 20, stop)
    else segment.sack_permitted_ == (last_option(bytes, option_sack_permitted, 20, stop) != 0)
  keeps
    if last_option(bytes, option_sack, here, stop) != 0
    then last_option(bytes, option_sack, here, stop) == last_option(bytes, option_sack, 20, stop)
    else sack_from(segment.sack_, start, bytes, last_option(bytes, option_sack, 20, stop))
```
