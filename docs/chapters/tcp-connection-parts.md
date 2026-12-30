# The parts of a TCP connection

The chapter on the states of a connection rests on many smaller functions. This one says what the proofs there need of them: mostly which fields they may change. A contract that says `unspecified` still promises something. The function does nothing undefined, changes only what is listed, and leaves the rules of all types true.

That is all that is proved about retransmission, congestion control and selective acknowledgment. Whether a segment is sent again at the right time is not.

## What is taken on trust

Two things are assumed here instead of proved. Every proof that uses the first one names it.

Whoever sends a segment for the connection leaves the connection alone. The function that does it is virtual, so nothing can be said about its code.

```stemma
contract minimaltcpip::control_block_sender::send_tcp(this, addresses: const ip_endpoints&, fields: const tcp_segment_fields&, payload: const byte_pieces&)
  returns some r where r.has_value_ or uint32(r.error_) <= 6
  assumed because "sending a segment changes nothing in the connection"
```

And the lock that the stack holds does its work: while the stack works on a connection, no other task changes the fields that the stack owns.

The data waits in two rings. The application writes to one and reads from the other while the stack works at the opposite ends, without a lock. Nothing is assumed about them. What their functions promise is proved in the chapters on the [send buffer](tcp-send-buffer.md) and the [receive buffer](tcp-receive-buffer.md).

## Values that may be missing

An `optional` that says that it has a value has one.

```stemma
type minstd::optional<unsigned char>
  always not has_value_ or uint8(value_) < 2^8
type minstd::optional<unsigned short>
  always not has_value_ or uint16(value_) < 2^16
type minstd::optional<unsigned long>
  always not has_value_ or uint64(value_) < 2^64
type minstd::optional<minstd::chrono::duration<long, minstd::ratio<1, 1000>>>
  always not has_value_ or int64(value_.rep_) < 2^63
type minstd::optional<minstd::chrono::time_point<minimaltcpip::stack_clock>>
  always not has_value_ or int64(value_.d_.rep_) < 2^63
type minstd::optional<minimaltcpip::completion_event>
  always not has_value_ or uint32(value_) < 2^32
type minstd::optional<minimaltcpip::tcp_sequence>
  always not has_value_ or uint32(value_.value_) < 2^32
type minstd::optional<minimaltcpip::tcp_scoreboard::gap>
  always not has_value_ or uint32(value_.missing_.begin_.value_) < 2^32
  always not has_value_ or uint32(value_.missing_.end_.value_) < 2^32
  always not has_value_ or value_.lost_ or not value_.lost_
type minimaltcpip::step
  always uint32(delivery_) <= 2
```

## Short lists

A list never holds more than fits, and whatever it counts has a value.

```stemma
type minstd::inplace_vector<minimaltcpip::tcp_receive_buffer<>::range, 5>
  always uint64(size_) <= 5
type minstd::inplace_vector<minimaltcpip::tcp_sequence_range, 4>
  always uint64(size_) <= 4
  always readable(elements_.elements_, 8 * uint64(size_))
type minstd::inplace_vector<minimaltcpip::tcp_sequence_range, 17>
  always uint64(size_) <= 17
  always readable(elements_.elements_, 8 * uint64(size_))
type minimaltcpip::enum_set<minimaltcpip::stack_counters, unsigned long, 2>
  always readable(words_.elements_, 16)
```

The scoreboard notes which ranges the peer has said it holds. It adds a range before it joins those that touch, so between two calls there is always room for one more.

```stemma
type minimaltcpip::tcp_scoreboard
  always uint64(ranges_.size_) <= 16

contract minimaltcpip::tcp_scoreboard::pipe(this, sent: const window&, mss: uint32)
  unspecified

contract minimaltcpip::tcp_scoreboard::first_gap(this, snd_una: minimaltcpip::tcp_sequence, from: minimaltcpip::tcp_sequence, mss: uint32)
  unspecified

contract minimaltcpip::tcp_scoreboard::held_before(this, sequence: minimaltcpip::tcp_sequence)
  unspecified

contract minimaltcpip::tcp_scoreboard::held_to(this, sequence: minimaltcpip::tcp_sequence)
  unspecified

contract minimaltcpip::tcp_scoreboard::lost_before(this, index: uint64, mss: uint32)
  unspecified

contract minimaltcpip::tcp_scoreboard::add(this, held: const minimaltcpip::tcp_sequence_range&)
  changes this
  unspecified

contract minimaltcpip::tcp_scoreboard::acknowledge(this, snd_una: minimaltcpip::tcp_sequence)
  changes this
  unspecified
```

## Selective acknowledgment

The parser only lets SACK options through that hold whole blocks of 8 bytes.

```stemma
type minimaltcpip::tcp_segment
  always uint64(sack_.length_) mod 8 == 0

contract minimaltcpip::tcp_segment::sack(this)
  unspecified
loop 1 of minimaltcpip::tcp_segment::sack(this)
  keeps uint64(at) mod 8 == 0 and uint64(at) <= uint64(this.sack_.length_)

contract minimaltcpip::tcp_connection_block::take_sack(this, segment: const tcp_segment&)
  by stack
  requires apart(this, segment) and separate(this, segment)
  changes this.board_
  unspecified

contract minimaltcpip::tcp_connection_block::blocks_to_report(this)
  by stack
  unspecified

loop 2 of minimaltcpip::tcp_receive_buffer<>::latest_ranges(this)
  keeps not found.has_value_ or uint64(found.value_) < uint64(this.ranges_.size_)
```

## What a segment brings

A window is given in units of up to 2^14 bytes, which the SYN sets.

```stemma
contract minimaltcpip::tcp_window_shift_for(window: uint64)
  returns some r where uint8(r) <= 48 and (window >= 2^30 or uint8(r) <= 14)
loop 1 of minimaltcpip::tcp_window_shift_for(window: uint64)
  keeps uint8(shift) <= 48 and (window >= 2^30 or uint8(shift) <= 14)

contract minimaltcpip::tcp_connection_block::learn_options(this, syn: const tcp_segment&)
  by stack
  requires apart(this, syn)
  changes this.send_mss_, this.sack_, this.scaling_, this.send_shift_, this.receive_shift_, this.rcv_wnd_
  unspecified

contract minimaltcpip::tcp_connection_block::take_window(this, segment: const tcp_segment&)
  by stack
  requires apart(this, segment)
  changes this.snd_wnd_, this.max_snd_wnd_, this.snd_wl1_, this.snd_wl2_
  unspecified

contract minimaltcpip::tcp_connection_block::take_text(this, segment: const tcp_segment&)
  by stack
  requires apart(this, segment) and separate(this, segment)
  requires memory(segment.payload_.data_, segment.payload_.length_) ==
    this.receive_buffer_.ring_.data[this.receive_buffer_.ring_.end + text_from(this, segment) .. this.receive_buffer_.ring_.end + text_from(this, segment) + uint64(segment.payload_.length_)]
  requires not this.fin_received_
  changes this.receive_buffer_, this.rcv_nxt_, this.rcv_wnd_, this.unacknowledged_
  returns some r where receives_in_step(this, old this)

contract minimaltcpip::tcp_connection_block::take_urgent(this, segment: const tcp_segment&)
  by stack
  requires apart(this, segment)
  changes this.rcv_up_
  unspecified
```

A FIN is taken once.

```stemma
contract minimaltcpip::tcp_connection_block::take_fin(this, segment: const tcp_segment&)
  by stack
  requires apart(this, segment)
  changes this.receive_buffer_.finished_, this.rcv_nxt_, this.fin_received_, this.fin_at_
  returns some r where receives_in_step(this, old this) and r == (this.fin_received_ and not old this.fin_received_) and (this.fin_received_ or not old this.fin_received_)
```

## Acknowledgments

An acknowledgment that is older than the last one changes nothing about how far the peer has come.

```stemma
contract minimaltcpip::tcp_connection_block::synchronize(this, acknowledged: minimaltcpip::tcp_sequence, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  by stack
  requires is(this, syn_sent) or is(this, syn_received)
  requires acknowledged == this.snd_nxt_
  requires sane(at(now))
  changes this.snd_una_, this.timed_, this.srtt_, this.rttvar_, this.rto_, this.retransmissions_,
    this.waiting_since_, this.retransmit_at_, this.cwnd_
  leaves this.snd_una_ == acknowledged

contract minimaltcpip::tcp_connection_block::progressed(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  by stack
  requires sane(at(now))
  changes this.timed_, this.srtt_, this.rttvar_, this.rto_, this.retransmissions_, this.waiting_since_,
    this.retransmit_at_
  unspecified

contract minimaltcpip::tcp_connection_block::take_acknowledgment(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= established and not before(this.snd_nxt_.value_, segment.acknowledgment_.value_)
  requires sane(at(now)) and apart(this, segment) and separate(this, segment) and apart(this, sender)
  changes this
  returns some r where stays(this, old this) and keeps_rest(this, old this) and receives_nothing(this, old this) and
    (if before(segment.acknowledgment_.value_, old this.snd_una_.value_)
      then this.snd_una_ == old this.snd_una_
      else this.snd_una_ == segment.acknowledgment_)

contract minimaltcpip::tcp_connection_block::fin_acknowledged(this)
  by stack
  returns this.fin_sent_ and this.snd_una_ == this.snd_nxt_
```

When a segment was lost, the peer acknowledges the same number again and again. A recovery ends once everything is acknowledged that was under way when it began.

```stemma
contract minimaltcpip::tcp_connection_block::take_duplicate(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= established
  requires sane(at(now)) and apart(this, sender)
  changes this.duplicate_acks_, this.cwnd_, this.ssthresh_, this.recover_, this.fast_recovery_,
    this.partly_recovered_, this.timed_, this.resend_first_, this.resent_to_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::recover(this, acknowledged: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= established
  requires sane(at(now)) and apart(this, sender)
  changes this.timed_, this.srtt_, this.rttvar_, this.rto_, this.retransmissions_, this.waiting_since_,
    this.retransmit_at_, this.cwnd_, this.acked_bytes_, this.fast_recovery_, this.partly_recovered_,
    this.resend_first_, this.resent_to_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  returns some r where not this.fast_recovery_ or not before(this.recover_.value_.value_, this.snd_una_.value_)
```

## Sending

```stemma
contract minimaltcpip::tcp_connection_block::flight(this)
  by stack
  unspecified

contract minimaltcpip::tcp_connection_block::sendable(this)
  by stack
  returns some n where uint64(n) == 0 or uint32(this.state_) >= established

contract minimaltcpip::tcp_connection_block::usable(this)
  by stack
  returns some n where uint64(n) == 0 or uint32(this.state_) >= established

contract minimaltcpip::tcp_connection_block::segment_room(this)
  by stack
  unspecified

contract minimaltcpip::tcp_connection_block::transmit(this, ack: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this
  returns some r where stays(this, old this) and receives_nothing(this, old this) and
    this.passive_ == old this.passive_ and this.fin_queued_ == old this.fin_queued_ and this.fin_received_ == old this.fin_received_ and
    this.time_wait_end_ == old this.time_wait_end_

```

What is sent has to stay where it is until it is acknowledged. So a payload is a part of the send ring that still waits there, `offset` bytes after the first one that is not acknowledged. The application only writes behind the last one, and cannot get in the way. If the part goes past the end of the memory, it comes in two pieces, and the second one begins where the memory begins.

```stemma
define waits_in_ring(b: minimaltcpip::byte_ring, p: minimaltcpip::byte_pieces, offset: int) =
  uint64(p.first_.length_) + uint64(p.second_.length_) == 0 or
  (offset + uint64(p.first_.length_) + uint64(p.second_.length_) <= b.end - b.start and
    p.first_.data_ == b.storage_.data_ + slot(uint32(b.start_) + offset, uint64(b.storage_.length_)) and
    slot(uint32(b.start_) + offset, uint64(b.storage_.length_)) + uint64(p.first_.length_) <= uint64(b.storage_.length_) and
    (uint64(p.second_.length_) == 0 or p.second_.data_ == b.storage_.data_ and slot(uint32(b.start_) + offset, uint64(b.storage_.length_)) + uint64(p.first_.length_) == uint64(b.storage_.length_)))

contract minimaltcpip::tcp_connection_block::send_segment(this, sequence: minimaltcpip::tcp_sequence, control: minimaltcpip::tcp_control, payload: const byte_pieces&, sender: control_block_sender&)
  by stack
  requires apart(this, sender) and apart(this, payload)
  requires waits_in_ring(this.send_buffer_.ring_, payload, distance(this.snd_una_.value_, sequence.value_))
  requires uint64(payload.first_.length_) + uint64(payload.second_.length_) == 0 or
    uint32(sequence.value_) == uint32(uint32(this.setup_.initial_sequence_.value_) + 1 + this.send_buffer_.ring_.start + distance(this.snd_una_.value_, sequence.value_))
  changes this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
```

New data and the FIN move the number of the next byte to send.

```stemma
contract minimaltcpip::tcp_connection_block::send_data(this, length: uint64, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires length == 0 or uint32(this.state_) >= established
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.timed_, this.retransmit_at_, this.waiting_since_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::send_unsent(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.timed_, this.retransmit_at_, this.waiting_since_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
loop 1 of minimaltcpip::tcp_connection_block::send_unsent(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  keeps uint64(length) < 2^64 and uint8(sent) <= 1 and (uint64(length) == 0 or uint32(this.state_) >= established)

contract minimaltcpip::tcp_connection_block::send_fin(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.fin_sent_, this.timed_, this.retransmit_at_, this.waiting_since_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
```

Whatever is sent again does not.

```stemma
contract minimaltcpip::tcp_connection_block::send_again(this, from: minimaltcpip::tcp_sequence, most: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= established
  requires sane(at(now)) and apart(this, sender)
  changes this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_oldest(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires not is(this, closed)
  requires sane(at(now)) and apart(this, sender)
  changes this.resend_first_, this.resent_to_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_lost(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires not is(this, closed)
  requires sane(at(now)) and apart(this, sender)
  changes this.resend_from_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_missing(this, only_lost: bool, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires not is(this, closed)
  requires sane(at(now)) and apart(this, sender)
  changes this.resent_to_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
loop 1 of minimaltcpip::tcp_connection_block::resend_missing(this, only_lost: bool, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  keeps uint8(sent) <= 1
```

## Saying no

```stemma
contract minimaltcpip::tcp_connection_block::challenge(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this.next_challenge_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  returns some r where nothing_happened(r)

contract minimaltcpip::tcp_connection_block::refuse(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, segment) and apart(this, sender)
  changes this.time_wait_end_, this.next_correction_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  leaves this.time_wait_end_ == old this.time_wait_end_ or is(this, time_wait) and at(this.time_wait_end_) == at(now) + 120000

contract minimaltcpip::tcp_connection_block::take_error(this)
  by stack
  changes this.error_
  unspecified
```
