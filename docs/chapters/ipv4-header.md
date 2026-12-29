# Reading an IPv4 header

Every IPv4 packet starts with a header, which RFC 791 describes. It says how long the packet is, who sent it and who it is for. A receiver has to read it before it knows anything else about the packet, and whoever sent the packet may have put anything into it. A mistake here is one that a stranger can trigger from far away.

## Where the bytes are

The parser is given a `byte_view`: a pointer and a number of bytes. Behind every view there really are that many bytes, and all of them have been written.

```stemma
type minstd::byte_view
  always readable(data_, length_)
```

This holds for every view that a function is given, and for every view that it returns. Whoever makes a view and passes it on has to make sure.

## Reading numbers

The network sends the high byte of a number first.

```stemma
define be16(data: sequence of uint8, at: int) = 256 * data[at] + data[at + 1]
define be32(data: sequence of uint8, at: int) = 65536 * be16(data, at) + be16(data, at + 2)
```

A view reads numbers like this at any place. Of a number that runs past the end, the bytes that are not there count as zeros.

```stemma
define or_zero(data: sequence of uint8, at: int) = if at < size(data) then data[at] else 0

contract minstd::byte_view::be16(this, offset: uint64)
  let data = memory(this.data_, this.length_)
  when offset + 2 <= size(data):  returns uint16(be16(data, offset))
  otherwise:                      returns uint16(256 * or_zero(data, offset))

contract minstd::byte_view::be32(this, offset: uint64)
  let data = memory(this.data_, this.length_)
  when offset + 4 <= size(data):  returns uint32(be32(data, offset))
  otherwise:
    returns uint32(2^24 * or_zero(data, offset) + 2^16 * or_zero(data, offset + 1) + 2^8 * or_zero(data, offset + 2))
```

The first byte holds two numbers: the version in its upper half, and in its lower half the length of the header, counted in units of 4 bytes. The length of the whole packet follows at byte 2.

```stemma
define version(data: sequence of uint8) = data[0] div 16
define header_length(data: sequence of uint8) = 4 * (data[0] mod 16)
define total_length(data: sequence of uint8) = be16(data, 2)
```

A header without options is 20 bytes long. The longest possible one has 60.

## What is refused

The parser names the first thing that is wrong. These are the numbers it uses:

```stemma
define too_short = 1
define not_ipv4 = 2
define bad_version = 3
define bad_header_length = 4
define bad_total_length = 5
define bad_checksum = 6
```

The two lengths have to fit together: the header lies inside the packet, and the packet inside the data. More data than the packet needs is fine, since Ethernet fills up short frames with zeros. The checksum covers the header only, and is right if everything adds up to 65,535, as in the chapter about the Internet checksum.

```stemma
define fault(data: sequence of uint8) =
  if size(data) < 20 then too_short
  else if version(data) != 4 then bad_version
  else if header_length(data) < 20 or header_length(data) > size(data) then bad_header_length
  else if total_length(data) < header_length(data) or total_length(data) > size(data) then bad_total_length
  else if carried(total(data, header_length(data) div 2)) != 65535 then bad_checksum
  else 0
```

## What is accepted

An accepted header holds the fields as they were sent, and two views: one of the whole packet, and one of what follows the header. Both point into the data that was parsed. Nothing is copied.

```stemma
define shows(header: minimaltcpip::ipv4_header, start: pointer, data: sequence of uint8) =
  uint32(header.header_length_) == header_length(data) and
  uint32(header.total_length_) == total_length(data) and
  uint16(header.identification_) == be16(data, 4) and
  uint16(header.fragment_) == be16(data, 6) and
  uint8(header.ttl_) == data[8] and
  uint8(header.protocol_) == data[9] and
  uint32(header.source_.value_) == be32(data, 12) and
  uint32(header.destination_.value_) == be32(data, 16) and
  covers(header.packet_, start, total_length(data)) and
  covers(header.payload_, start + header_length(data), total_length(data) - header_length(data))
```

A view of no bytes at all points nowhere:

```stemma
define covers(view: minstd::byte_view, start: pointer, length: int) =
  uint64(view.length_) == length and (length == 0 or view.data_ == start)
```

## The parser

The result holds either a header or the reason why there is none.

```stemma
contract minimaltcpip::ipv4_header::parse(packet: byte_view)
  let data = memory(packet.data_, packet.length_)
  when fault(data) == 0:
    returns some r where r.has_value_ and shows(r.value_, packet.data_, data)
  otherwise:
    returns some r where not r.has_value_ and uint32(r.error_) == fault(data)
```

This holds for data of any length and with any content.

## From an Ethernet frame

The second parser takes a frame as it came from the network card. A frame has a buffer of 1,514 bytes, of which the first `length_` are in use.

```stemma
type minstd::byte_buffer<1514>
  always uint64(length_) <= 1514
  always readable(bytes_.elements_, length_)
```

The packet starts after the Ethernet header of 14 bytes. The last two of those say what the frame carries: 2,048 stands for IPv4.

```stemma
contract minimaltcpip::ipv4_header::parse(frame: const ethernet_frame&)
  let bytes = frame.bytes_.bytes_.elements_
  let whole = memory(bytes, frame.bytes_.length_)
  let data = memory(bytes + 14, uint64(frame.bytes_.length_) - 14)
  when size(whole) < 34:
    returns some r where not r.has_value_ and uint32(r.error_) == too_short
  when size(whole) >= 34 and be16(whole, 12) != 2048:
    returns some r where not r.has_value_ and uint32(r.error_) == not_ipv4
  when size(whole) >= 34 and be16(whole, 12) == 2048 and fault(data) == 0:
    returns some r where r.has_value_ and shows(r.value_, bytes + 14, data)
  otherwise:
    returns some r where not r.has_value_ and uint32(r.error_) == fault(data)
```

## What it relies on

The library makes a result in two ways, from a value or from an error, and the parser uses both. Each builds the new object in place, so it changes that object and nothing else.

```stemma
contract minstd::expected<minimaltcpip::ipv4_header, minimaltcpip::ipv4_header::parse_result_code>::expected(this, error: unexpected<minimaltcpip::ipv4_header::parse_result_code>&&)
  changes this
  leaves not this.has_value_ and this.error_ == old error.error_

contract minstd::expected<minimaltcpip::ipv4_header, minimaltcpip::ipv4_header::parse_result_code>::expected(this, value: minimaltcpip::ipv4_header&&)
  changes this
  leaves this.has_value_ and this.value_ == old value
```
