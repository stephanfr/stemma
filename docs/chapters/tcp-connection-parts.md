# The parts of a TCP connection

The chapter on the states of a connection rests on many smaller functions. This one says what the proofs there need of them: mostly which fields they may change. A contract that says `unspecified` still promises something. The function does nothing undefined, changes only what is listed, and leaves the rules of all types true.

That is all that is proved about retransmission, congestion control and selective acknowledgment. Whether a segment is sent again at the right time is not.

## What is taken on trust

Three things are assumed here instead of proved. Every proof that uses one of them names it.

Whoever sends a segment for the connection leaves the connection alone. The function that does it is virtual, so nothing can be said about its code.

```stemma
contract minimaltcpip::control_block_sender::send_tcp(this, addresses: const ip_endpoints&, fields: const tcp_segment_fields&, payload: const byte_pieces&)
  returns some r where r.has_value_ or uint32(r.error_) <= 6
  assumed because "sending a segment changes nothing in the connection"
```

The data waits in two rings. The application writes to one and reads from the other while the stack works at the opposite ends, without a lock. To prove that this is right takes another tool, which comes with a later milestone. Until then, these functions are assumed to do nothing undefined and to change nothing outside of the ring. The bytes that are stored in a ring are not a part of the connection either.

```stemma
contract minimaltcpip::tcp_send_buffer::length(this)
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_send_buffer::seal(this)
  changes this
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_send_buffer::acknowledge(this, length: uint64)
  changes this
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_send_buffer::payload(this, offset: uint64, length: uint64)
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_receive_buffer<>::length(this)
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_receive_buffer<>::window(this)
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_receive_buffer<>::finish(this)
  changes this.finished_
  unspecified
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"

contract minimaltcpip::tcp_receive_buffer<>::write(this, data: byte_view, offset: uint64)
  changes this
  returns some r where this.ring_.storage_ == old this.ring_.storage_
  assumed because "the application uses the ring at the same time, which is not proved yet; the rest of the connection is changed by one task at a time"
```

And the lock that everything else is under does its work: while the stack works on a connection, no other task changes the other fields.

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
  always readable(elements_.elements_, 24 * uint64(size_))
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
  requires apart(this, segment) and separate(this, segment)
  changes this.board_
  unspecified

contract minimaltcpip::tcp_connection_block::blocks_to_report(this)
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
  requires apart(this, syn)
  changes this.send_mss_, this.sack_, this.scaling_, this.send_shift_, this.receive_shift_, this.rcv_wnd_
  unspecified

contract minimaltcpip::tcp_connection_block::take_window(this, segment: const tcp_segment&)
  requires apart(this, segment)
  changes this.snd_wnd_, this.max_snd_wnd_, this.snd_wl1_, this.snd_wl2_
  unspecified

contract minimaltcpip::tcp_connection_block::take_text(this, segment: const tcp_segment&)
  requires apart(this, segment)
  changes this.receive_buffer_, this.rcv_nxt_, this.rcv_wnd_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::take_urgent(this, segment: const tcp_segment&)
  requires apart(this, segment)
  changes this.rcv_up_
  unspecified
```

A FIN is taken once.

```stemma
contract minimaltcpip::tcp_connection_block::take_fin(this, segment: const tcp_segment&)
  requires apart(this, segment)
  changes this.receive_buffer_.finished_, this.rcv_nxt_, this.fin_received_, this.fin_at_
  returns some r where r == (this.fin_received_ and not old this.fin_received_) and (this.fin_received_ or not old this.fin_received_)
```

## Acknowledgments

An acknowledgment that is older than the last one changes nothing about how far the peer has come.

```stemma
contract minimaltcpip::tcp_connection_block::synchronize(this, acknowledged: minimaltcpip::tcp_sequence, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  requires sane(at(now))
  changes this.snd_una_, this.timed_, this.srtt_, this.rttvar_, this.rto_, this.retransmissions_,
    this.waiting_since_, this.retransmit_at_, this.cwnd_
  leaves this.snd_una_ == acknowledged

contract minimaltcpip::tcp_connection_block::progressed(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  requires sane(at(now))
  changes this.timed_, this.srtt_, this.rttvar_, this.rto_, this.retransmissions_, this.waiting_since_,
    this.retransmit_at_
  unspecified

contract minimaltcpip::tcp_connection_block::take_acknowledgment(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, segment) and separate(this, segment) and apart(this, sender)
  changes this
  returns some r where stays(this, old this) and keeps_rest(this, old this) and
    (if before(segment.acknowledgment_.value_, old this.snd_una_.value_)
      then this.snd_una_ == old this.snd_una_
      else this.snd_una_ == segment.acknowledgment_)

contract minimaltcpip::tcp_connection_block::fin_acknowledged(this)
  returns this.fin_sent_ and this.snd_una_ == this.snd_nxt_
```

When a segment was lost, the peer acknowledges the same number again and again. A recovery ends once everything is acknowledged that was under way when it began.

```stemma
contract minimaltcpip::tcp_connection_block::take_duplicate(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.duplicate_acks_, this.cwnd_, this.ssthresh_, this.recover_, this.fast_recovery_,
    this.partly_recovered_, this.timed_, this.resend_first_, this.resent_to_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::recover(this, acknowledged: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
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
  unspecified

contract minimaltcpip::tcp_connection_block::sendable(this)
  unspecified

contract minimaltcpip::tcp_connection_block::usable(this)
  unspecified

contract minimaltcpip::tcp_connection_block::segment_room(this)
  unspecified

contract minimaltcpip::tcp_connection_block::transmit(this, ack: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this
  returns some r where stays(this, old this) and
    this.passive_ == old this.passive_ and this.fin_queued_ == old this.fin_queued_ and this.fin_received_ == old this.fin_received_ and
    this.time_wait_end_ == old this.time_wait_end_

contract minimaltcpip::tcp_connection_block::send_segment(this, sequence: minimaltcpip::tcp_sequence, control: minimaltcpip::tcp_control, payload: const byte_pieces&, sender: control_block_sender&)
  requires apart(this, sender)
  changes this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
```

New data and the FIN move the number of the next byte to send.

```stemma
contract minimaltcpip::tcp_connection_block::send_data(this, length: uint64, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.timed_, this.retransmit_at_, this.waiting_since_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::send_unsent(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.timed_, this.retransmit_at_, this.waiting_since_, this.last_sent_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
loop 1 of minimaltcpip::tcp_connection_block::send_unsent(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  keeps uint64(length) < 2^64 and uint8(sent) <= 1

contract minimaltcpip::tcp_connection_block::send_fin(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.snd_nxt_, this.fin_sent_, this.timed_, this.retransmit_at_, this.waiting_since_,
    this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
```

Whatever is sent again does not.

```stemma
contract minimaltcpip::tcp_connection_block::send_again(this, from: minimaltcpip::tcp_sequence, most: uint32, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_oldest(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.resend_first_, this.resent_to_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_lost(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.resend_from_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  unspecified

contract minimaltcpip::tcp_connection_block::resend_missing(this, only_lost: bool, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.resent_to_, this.last_sent_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  unspecified
loop 1 of minimaltcpip::tcp_connection_block::resend_missing(this, only_lost: bool, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  keeps uint8(sent) <= 1
```

## Saying no

```stemma
contract minimaltcpip::tcp_connection_block::challenge(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, sender)
  changes this.next_challenge_, this.busy_until_, this.rcv_adv_, this.ack_due_, this.unacknowledged_
  returns some r where nothing_happened(r)

contract minimaltcpip::tcp_connection_block::refuse(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  requires sane(at(now)) and apart(this, segment) and apart(this, sender)
  changes this.time_wait_end_, this.next_correction_, this.busy_until_, this.rcv_adv_, this.ack_due_,
    this.unacknowledged_
  leaves this.time_wait_end_ == old this.time_wait_end_ or is(this, time_wait) and at(this.time_wait_end_) == at(now) + 120000

contract minimaltcpip::tcp_connection_block::take_error(this)
  changes this.error_
  unspecified
```
