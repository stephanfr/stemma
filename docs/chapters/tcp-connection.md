# How a TCP connection changes state

A TCP connection goes through a fixed set of states, from the first segment to the last. RFC 9293 draws them in figure 5 and says in section 3.10 what each event does to them. In minimaltcpip twenty functions of `tcp_connection_block` change the state. This chapter says for each of them which state comes next, how the connection ended if it did, and what the application hears of it.

What happens to the data on the way is only described as far as the states depend on it. That covers retransmission and congestion control too: they are proved to do nothing undefined, but not that they send the right thing at the right time.

## The states

```stemma
define closed = 0
define syn_sent = 1
define syn_received = 2
define established = 3
define fin_wait_1 = 4
define fin_wait_2 = 5
define close_wait = 6
define closing = 7
define last_ack = 8
define time_wait = 9

define is(c: minimaltcpip::tcp_connection_block, state: int) = uint32(c.state_) == state
```

LISTEN is missing, as in the code: a listener is an object of its own there.

Once a connection has ended, `ending_` says how. It is 0 until then.

```stemma
define finished = 1
define refused = 2
define was_reset = 3
define timed_out = 4
define aborted = 5
define address_lost = 6
define unreachable = 7

define ended(c: minimaltcpip::tcp_connection_block, ending: int) =
  is(c, closed) and uint32(c.ending_) == ending
define stays(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) =
  c.state_ == was.state_ and c.ending_ == was.ending_
define goes(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, state: int) =
  is(c, state) and c.ending_ == was.ending_
```

## What the application hears

Most of the functions return a `step`, which reports at most one event.

```stemma
define settled = 0
define received = 1
define error_reported = 2
define connected = 5

define happened(s: minimaltcpip::step, event: int) =
  s.event_.has_value_ and uint32(s.event_.value_) == event
define nothing_happened(s: minimaltcpip::step) = not s.event_.has_value_
```

*Settled* means that the connection is over as far as the application is concerned, whichever way it ended.

## Time

The clock counts milliseconds. The code adds a few minutes to a time here and there, which must not overflow. So every function that is given a time requires it to be within 2^58 milliseconds of zero, which is nine million years.

```stemma
define at(t: minstd::chrono::time_point<minimaltcpip::stack_clock>) = int64(t.d_.rep_)
define sane(t: int) = -2^58 <= t and t <= 2^58
```

## What is always true of a connection

These rules hold between any two steps. Every function may count on them, and has to leave them true.

```stemma
type minimaltcpip::tcp_connection_block
  tasks application, stack
  stack owns setup_, state_, ending_, passive_, fin_queued_, fin_sent_, fin_received_, send_mss_, time_wait_end_, rto_, srtt_, rttvar_, timed_, retransmit_at_, override_at_, persist_at_, persist_interval_, last_heard_, ack_due_, unacknowledged_, peer_segment_, last_text_, waiting_since_, retransmissions_, abandoned_at_, error_, cwnd_, ssthresh_, acked_bytes_, last_sent_, resend_from_, duplicate_acks_, fast_recovery_, resend_first_, partly_recovered_, recover_, board_, resent_to_, now_, busy_until_, scaling_, sack_, send_shift_, receive_shift_, snd_una_, snd_nxt_, snd_wnd_, max_snd_wnd_, snd_wl1_, snd_wl2_, rcv_nxt_, rcv_wnd_, rcv_adv_, rcv_up_, fin_at_, next_challenge_, next_correction_
  always uint8(receive_shift_) <= 14 and uint8(send_shift_) <= 14
  always uint64(receive_buffer_.ring_.storage_.length_) < 2^30
  always apart(send_buffer_.ring_.storage_.data_, send_buffer_.ring_.storage_.length_,
    receive_buffer_.ring_.storage_.data_, receive_buffer_.ring_.storage_.length_)
  always sane(at(now_)) and sane(at(last_heard_)) and sane(at(waiting_since_)) and sane(at(last_sent_))
  always 1000 <= int64(rto_.rep_) and int64(rto_.rep_) <= 60000
  always 0 <= int64(persist_interval_.rep_) and int64(persist_interval_.rep_) <= 60000
  always not timed_.has_value_ or sane(at(timed_.value_.sent_)) and uint32(timed_.value_.end_.value_) < 2^32
  always not srtt_.has_value_ or -2^59 <= int64(srtt_.value_.rep_) and int64(srtt_.value_.rep_) <= 2^59
  always -2^60 <= int64(rttvar_.rep_) and int64(rttvar_.rep_) <= 2^60
  always not abandoned_at_.has_value_ or sane(at(abandoned_at_.value_))
  always not fast_recovery_ or recover_.has_value_
  always not fin_queued_ or uint32(send_buffer_.ring_.end_) >= 2^31
  always not fin_sent_ or fin_queued_
  always (uint32(state_) != syn_sent and uint32(state_) != syn_received) or
    (send_buffer_.ring_.start == 0 and not fin_sent_ and not resend_from_.has_value_ and not resend_first_ and not fast_recovery_ and
      uint32(snd_nxt_.value_) == uint32(uint32(setup_.initial_sequence_.value_) + 1) and
      (snd_una_ == setup_.initial_sequence_ or snd_una_ == snd_nxt_))
  always uint32(state_) <= syn_received or
    uint32(snd_una_.value_) == uint32(uint32(setup_.initial_sequence_.value_) + 1 + send_buffer_.ring_.start + (if fin_sent_ and snd_una_ == snd_nxt_ then 1 else 0))
  always uint32(state_) <= syn_received or fin_sent_ or
    distance(snd_una_.value_, snd_nxt_.value_) <= send_buffer_.ring_.end - send_buffer_.ring_.start
  always uint32(state_) <= syn_received or not fin_sent_ or
    (uint32(send_buffer_.ring_.end_) >= 2^31 and
      send_buffer_.ring_.end - send_buffer_.ring_.start == (if snd_una_ == snd_nxt_ then 0 else distance(snd_una_.value_, snd_nxt_.value_) - 1))
```

The last one is easy to miss. During a fast recovery the code reads `recover_` without asking whether it is there.

## Who works on a connection

While the stack works on a connection, no other task changes its ordinary fields. The code makes sure of that with a lock, which is not proved here. The exceptions are the two buffers that hold the data, which the application uses without the lock. They say themselves who may do what. Their memory is not the same: one rule above says that no byte belongs to both rings, so nothing that is received can change what is still to be sent.

A segment, and whoever sends one, are never a part of the connection. The text of a segment and its SACK blocks lie in a packet, outside of the whole connection, which writes to its own fields while it reads them.

```stemma
define outside(c: minimaltcpip::tcp_connection_block, v: minstd::byte_view) =
  apart(c, v.data_, v.length_)
define separate(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  outside(c, s.payload_) and outside(c, s.sack_)
```

The text of a segment has a place in the stream that the peer sends. It is where the sequence number says, counted from the next byte that is expected, and one further if the segment has a SYN, which comes before the text. A segment that was sent again can begin before that byte, so the distance can be negative. Whoever hands over a segment has to know that its text is the right part of the stream. That is what the buffer promises to keep. Most of the steps receive nothing: the end of what was received stays where it is.

```stemma
define ahead(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  uint32(uint32(s.sequence_.value_) + (if s.control_.syn_ then 1 else 0) - uint32(c.rcv_nxt_.value_) + (if c.fin_received_ then 1 else 0))
define text_from(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  if ahead(c, s) <= 2^31 then ahead(c, s) else ahead(c, s) - 2^32
define receives_nothing(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) =
  c.rcv_nxt_ == was.rcv_nxt_ and c.receive_buffer_.ring_.end == was.receive_buffer_.ring_.end
define receives_from(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, next: int) =
  c.receive_buffer_.ring_.end >= was.receive_buffer_.ring_.end and (c.fin_received_ or not was.fin_received_) and
  uint32(c.rcv_nxt_.value_) == uint32(next + c.receive_buffer_.ring_.end - was.receive_buffer_.ring_.end + (if c.fin_received_ and not was.fin_received_ then 1 else 0))
define receives_in_step(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) = receives_from(c, was, uint32(was.rcv_nxt_.value_))
define text_is_over(c: minimaltcpip::tcp_connection_block) =
  not c.fin_received_ or is(c, closed) or is(c, close_wait) or is(c, closing) or is(c, last_ack) or is(c, time_wait)
```

## The end

Four functions end a connection, or almost.

```stemma
contract minimaltcpip::tcp_connection_block::end(this, ending: uint32)
  by stack
  changes this.state_, this.ending_
  returns some r where happened(r, settled) and ended(this, ending)
```

A reset ends it at once (3.10.7.4, second step). If this side opened the connection and the handshake was not over, it was refused. In TIME-WAIT the application has long been told that all is over, so it hears nothing more.

```stemma
define resets(r: minimaltcpip::step, c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) =
  if is(was, time_wait) then nothing_happened(r) and goes(c, was, closed)
  else happened(r, settled) and
    ended(c, if is(was, syn_received) and not was.passive_ then refused else was_reset)

contract minimaltcpip::tcp_connection_block::reset(this)
  by stack
  changes this.state_, this.ending_
  returns some r where resets(r, this, old this)
```

If the address of this host goes away, so do its connections.

```stemma
contract minimaltcpip::tcp_connection_block::lose_address(this)
  by stack
  changes this.state_, this.ending_
  when is(this, closed) or is(this, time_wait):
    returns some r where nothing_happened(r) and stays(this, old this)
  otherwise:
    returns some r where happened(r, settled) and ended(this, address_lost)
```

After an ordinary end, the side that closed first waits for old segments to die out. The RFC asks for twice the longest life of a segment. The code takes a minute for that, not the two minutes that the RFC suggests.

```stemma
define waits_out(c: minimaltcpip::tcp_connection_block, now: int) =
  is(c, time_wait) and uint32(c.ending_) == finished and at(c.time_wait_end_) == now + 120000

contract minimaltcpip::tcp_connection_block::time_wait(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  by stack
  requires uint32(this.state_) >= established
  requires sane(at(now))
  changes this.state_, this.ending_, this.time_wait_end_
  returns some r where happened(r, settled) and waits_out(this, at(now))
```

Nothing shortens the wait. Only a FIN that is sent again starts it anew, because the peer has not heard our last acknowledgment.

```stemma
define lingers(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, now: int) =
  not is(c, time_wait) or at(c.time_wait_end_) == now + 120000 or
  is(was, time_wait) and c.time_wait_end_ == was.time_wait_end_
```

## Two sides, two FINs

Each side says with a FIN that it has nothing more to send. When the other side has acknowledged ours, and when theirs arrives, the state changes like this:

```stemma
define after_our_fin(state: int) =
  if state == fin_wait_1 then fin_wait_2
  else if state == closing then time_wait
  else if state == last_ack then closed
  else state

define after_peers_fin(state: int) =
  if state == established then close_wait
  else if state == fin_wait_1 then closing
  else if state == fin_wait_2 then time_wait
  else state
```

The connection is settled once both have happened.

```stemma
contract minimaltcpip::tcp_connection_block::close_our_side(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  by stack
  requires sane(at(now))
  changes this.state_, this.ending_, this.time_wait_end_
  when is(this, closing):
    returns some r where happened(r, settled) and waits_out(this, at(now))
  when is(this, last_ack):
    returns some r where happened(r, settled) and ended(this, finished) and this.time_wait_end_ == old this.time_wait_end_
  otherwise:
    returns some r where nothing_happened(r) and goes(this, old this, after_our_fin(uint32(old this.state_)))
      and this.time_wait_end_ == old this.time_wait_end_

contract minimaltcpip::tcp_connection_block::close_peers_side(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>)
  by stack
  requires sane(at(now))
  changes this.state_, this.ending_, this.time_wait_end_
  when is(this, fin_wait_2):
    returns some r where happened(r, settled) and waits_out(this, at(now))
  otherwise:
    returns some r where nothing_happened(r) and goes(this, old this, after_peers_fin(uint32(old this.state_)))
      and this.time_wait_end_ == old this.time_wait_end_
```

## Opening

An active opening sends a SYN and waits for an answer (3.10.1). A passive one answers the SYN that reached a listener (3.10.7.2). Only `passive_` later tells which of the two it was.

```stemma
define plus(a: minimaltcpip::tcp_sequence, n: int) = uint32(uint32(a.value_) + n)

define unused(c: minimaltcpip::tcp_connection_block) =
  is(c, closed) and c.send_buffer_.ring_.start == 0 and c.receive_buffer_.ring_.end == 0 and
  c.snd_una_ == c.setup_.initial_sequence_ and not c.fin_sent_ and not c.fin_queued_ and not c.fin_received_ and
  not c.resend_from_.has_value_ and not c.resend_first_ and not c.fast_recovery_

contract minimaltcpip::tcp_connection_block::connect(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires unused(this)
  requires sane(at(now)) and apart(this, sender)
  changes this
  returns some r where nothing_happened(r) and is(this, syn_sent) and this.passive_ == old this.passive_

contract minimaltcpip::tcp_connection_block::accept(this, syn: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires unused(this)
  requires sane(at(now)) and apart(this, syn) and separate(this, syn) and apart(this, sender)
  changes this
  returns some r where
    nothing_happened(r) and goes(this, old this, syn_received) and this.passive_ and
    uint32(this.rcv_nxt_.value_) == plus(syn.sequence_, 1) and
    uint32(this.snd_nxt_.value_) == plus(this.setup_.initial_sequence_, 1)
```

## A segment arrives before the handshake

In SYN-SENT the segment should be the answer to our SYN. If it acknowledges something, that has to be our SYN, or else it belongs to another connection and changes nothing.

As the chapter on sequence numbers explains, “before” is the only way to compare them.

```stemma
define acknowledges_new(s: minimaltcpip::tcp_segment, from: minimaltcpip::tcp_sequence, to: minimaltcpip::tcp_sequence) =
  before(from.value_, s.acknowledgment_.value_) and not before(to.value_, s.acknowledgment_.value_)
```

The five steps of section 3.10.7.3, without the one about security:

```stemma
define answers_syn(r: minimaltcpip::step, c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  if s.control_.ack_ and not acknowledges_new(s, was.setup_.initial_sequence_, was.snd_nxt_)
    then nothing_happened(r) and stays(c, was)
  else if s.control_.rst_ and s.control_.ack_ then happened(r, settled) and ended(c, refused)
  else if s.control_.rst_ or not s.control_.syn_ then nothing_happened(r) and stays(c, was)
  else if s.control_.ack_ then happened(r, connected) and
    goes(c, was, if c.fin_received_ and not was.fin_received_ then close_wait else established)
  else nothing_happened(r) and goes(c, was, syn_received)
```

A SYN without an acknowledgment means that both sides opened the connection at the same time. If the answer already carries the peer's FIN, the connection goes on to CLOSE-WAIT at once.

```stemma
contract minimaltcpip::tcp_connection_block::on_syn_sent(this, input: const tcp_input&, sender: control_block_sender&)
  by stack
  let s = input.segment_
  requires is(this, syn_sent) and not this.fin_received_
  requires sane(at(input.now_)) and apart(this, input) and separate(this, input.segment_) and apart(this, sender)
  requires memory(input.segment_.payload_.data_, input.segment_.payload_.length_) ==
    this.receive_buffer_.ring_.data[this.receive_buffer_.ring_.end .. this.receive_buffer_.ring_.end + uint64(input.segment_.payload_.length_)]
  changes this
  returns some r where this.passive_ == old this.passive_ and answers_syn(r, this, old this, s) and text_is_over(this) and
    (is(this, syn_sent) or is(this, closed) or receives_from(this, old this, plus(s.sequence_, 1)))
```

## The handshake ends

In SYN-RECEIVED the peer still has to acknowledge our SYN. If the application has asked to close in the meantime, the FIN is on its way as soon as the connection is there.

```stemma
define after_handshake(c: minimaltcpip::tcp_connection_block) =
  if not is(c, syn_received) then uint32(c.state_)
  else if c.fin_queued_ then fin_wait_1
  else established

contract minimaltcpip::tcp_connection_block::finish_handshake(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires is(this, syn_received)
  requires sane(at(now)) and apart(this, segment) and separate(this, segment) and apart(this, sender)
  changes this
  returns some r where keeps_rest(this, old this) and receives_nothing(this, old this) and
    r == acknowledges_new(segment, old this.snd_una_, old this.snd_nxt_) and
    goes(this, old this, if r then after_handshake(old this) else syn_received) and
    (not r or this.snd_una_ == segment.acknowledgment_)
```

Whatever the functions of this chapter call to work on the data leaves these alone:

```stemma
define keeps_rest(c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) =
  c.passive_ == was.passive_ and c.fin_queued_ == was.fin_queued_ and
  c.fin_sent_ == was.fin_sent_ and c.fin_received_ == was.fin_received_ and
  c.snd_nxt_ == was.snd_nxt_ and c.time_wait_end_ == was.time_wait_end_
```

## Text and FIN

The text of a segment and its FIN are taken last. The FIN counts only once all text before it is there. Until then, or if one was received before, the state stays. Here `taken` is what the segment has caused so far.

```stemma
define event_kept(r: minimaltcpip::step, taken: minimaltcpip::step) =
  if taken.event_.has_value_ then happened(r, uint32(taken.event_.value_))
  else nothing_happened(r) or happened(r, received)

contract minimaltcpip::tcp_connection_block::take_data(this, segment: const tcp_segment&, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, taken: minimaltcpip::step)
  by stack
  requires text_is_over(this)
  requires sane(at(now)) and apart(this, segment) and separate(this, segment) and apart(this, taken) and apart(segment, taken)
  requires memory(segment.payload_.data_, segment.payload_.length_) ==
    this.receive_buffer_.ring_.data[this.receive_buffer_.ring_.end + text_from(this, segment) .. this.receive_buffer_.ring_.end + text_from(this, segment) + uint64(segment.payload_.length_)]
  changes this, taken
  when this.fin_received_:
    returns some r where receives_nothing(this, old this) and stays(this, old this) and this.fin_received_ and event_kept(r, old taken) and
      this.time_wait_end_ == old this.time_wait_end_
  when is(this, fin_wait_2) and not this.fin_received_:
    returns some r where receives_in_step(this, old this) and
      (if this.fin_received_ then happened(r, settled) and waits_out(this, at(now))
      else stays(this, old this) and event_kept(r, old taken))
  otherwise:
    returns some r where receives_in_step(this, old this) and event_kept(r, old taken) and this.time_wait_end_ == old this.time_wait_end_ and
      goes(this, old this, if this.fin_received_ then after_peers_fin(uint32(old this.state_)) else uint32(old this.state_))
```

## A segment arrives later

Section 3.10.7.4 takes eight steps in all other states. First of all, a segment has to lie at least partly in the receive window. Table 6 there has four cases:

```stemma
define further(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  uint32(uint32(s.sequence_.value_) - uint32(c.rcv_nxt_.value_))
define occupies(s: minimaltcpip::tcp_segment) =
  uint32(uint64(s.payload_.length_) + (if s.control_.syn_ then 1 else 0) + (if s.control_.fin_ then 1 else 0))

define acceptable(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  if uint32(c.rcv_wnd_) == 0 then further(c, s) == 0
  else further(c, s) < uint32(c.rcv_wnd_)
    or occupies(s) == 0 and not s.control_.rst_ and further(c, s) == uint32(c.rcv_wnd_)
    or occupies(s) > 0 and uint32(further(c, s) + occupies(s) - 1) < uint32(c.rcv_wnd_)
```

The code is more generous than the table in two places. With a window of 0, a segment that starts at the right place is accepted even if it carries something, so that its acknowledgment and its RST still count. And an empty segment right behind the window is accepted, which is what a peer sends that has filled the window.

Next, a reset only counts if it is at exactly the next expected number. Any other SYN or reset in the window gets a “challenge” in reply and changes nothing. That is how RFC 5961 keeps strangers from ending a connection. The exception is a SYN on a connection that a listener made and that is not established yet: the listener starts over.

Then comes the acknowledgment. In SYN-RECEIVED it has to acknowledge our SYN. Later it may not be of something that we never sent, nor older than the largest window that the peer ever offered.

```stemma
define acknowledges_in_range(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  not before(c.snd_nxt_.value_, s.acknowledgment_.value_) and
  (not before(s.acknowledgment_.value_, c.snd_una_.value_)
    or distance(s.acknowledgment_.value_, c.snd_una_.value_) <= uint32(c.max_snd_wnd_))

define acknowledgment_counts(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  if is(c, syn_received) then acknowledges_new(s, c.snd_una_, c.snd_nxt_) else acknowledges_in_range(c, s)
```

Our FIN is the last thing that we send. So it is acknowledged when everything is, by this segment or by an earlier one.

```stemma
define acknowledges_fin(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  c.fin_sent_ and
  (if before(s.acknowledgment_.value_, c.snd_una_.value_) and not is(c, syn_received)
    then c.snd_una_ == c.snd_nxt_
    else s.acknowledgment_ == c.snd_nxt_)

define after_acknowledgment(c: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment) =
  if acknowledges_fin(c, s) then after_our_fin(after_handshake(c)) else after_handshake(c)
```

What is left is the text and the peer's FIN. In the following, `middle` is the state after the acknowledgment.

```stemma
define takes_text(r: minimaltcpip::step, c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, middle: int, now: int) =
  if middle == fin_wait_2 and c.fin_received_ and not was.fin_received_ then happened(r, settled) and waits_out(c, now)
  else
    goes(c, was, if c.fin_received_ and not was.fin_received_ then after_peers_fin(middle) else middle) and
    (if is(was, syn_received) then happened(r, connected) else nothing_happened(r) or happened(r, received))

define answers(r: minimaltcpip::step, c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block, s: minimaltcpip::tcp_segment, now: int) =
  if not acceptable(was, s) then nothing_happened(r) and stays(c, was)
  else if s.control_.rst_ and further(was, s) == 0 then resets(r, c, was)
  else if s.control_.rst_ then nothing_happened(r) and stays(c, was)
  else if s.control_.syn_ and was.passive_ and is(was, syn_received) then happened(r, settled) and ended(c, was_reset)
  else if s.control_.syn_ or not s.control_.ack_ or not acknowledgment_counts(was, s)
    then nothing_happened(r) and stays(c, was)
  else if acknowledges_fin(was, s) and is(was, closing) then happened(r, settled) and waits_out(c, now)
  else if acknowledges_fin(was, s) and is(was, last_ack) then happened(r, settled) and ended(c, finished)
  else takes_text(r, c, was, after_acknowledgment(was, s), now)
```

```stemma
contract minimaltcpip::tcp_connection_block::on_synchronized(this, input: const tcp_input&, sender: control_block_sender&)
  by stack
  let s = input.segment_
  requires uint32(this.state_) >= syn_received and uint32(this.state_) <= time_wait and text_is_over(this)
  requires sane(at(input.now_)) and apart(this, input) and separate(this, input.segment_) and apart(this, sender)
  requires memory(input.segment_.payload_.data_, input.segment_.payload_.length_) ==
    this.receive_buffer_.ring_.data[this.receive_buffer_.ring_.end + text_from(this, input.segment_) .. this.receive_buffer_.ring_.end + text_from(this, input.segment_) + uint64(input.segment_.payload_.length_)]
  changes this
  returns some r where receives_in_step(this, old this) and text_is_over(this) and lingers(this, old this, at(input.now_)) and answers(r, this, old this, s, at(input.now_))
```

This is the function that the stack calls for every segment. A closed connection refuses it, and the stack answers as if there were none.

```stemma
contract minimaltcpip::tcp_connection_block::on_input(this, input: const tcp_input&, sender: control_block_sender&)
  by stack
  let s = input.segment_
  requires uint32(this.state_) <= time_wait and text_is_over(this)
  requires sane(at(input.now_)) and apart(this, input) and separate(this, input.segment_) and apart(this, sender)
  requires memory(input.segment_.payload_.data_, input.segment_.payload_.length_) ==
    this.receive_buffer_.ring_.data[this.receive_buffer_.ring_.end + (if is(this, syn_sent) then 0 else text_from(this, input.segment_)) .. this.receive_buffer_.ring_.end + (if is(this, syn_sent) then 0 else text_from(this, input.segment_)) + uint64(input.segment_.payload_.length_)]
  changes this
  when is(this, closed):
    returns some r where uint32(r.delivery_) == 2 and nothing_happened(r) and stays(this, old this)
  when is(this, syn_sent):
    returns some r where answers_syn(r, this, old this, s) and text_is_over(this) and
      (is(this, syn_sent) or is(this, closed) or receives_from(this, old this, plus(s.sequence_, 1)))
  otherwise:
    returns some r where receives_in_step(this, old this) and text_is_over(this) and lingers(this, old this, at(input.now_)) and answers(r, this, old this, s, at(input.now_))
```

## The application closes

Closing queues a FIN behind all data (3.10.4). In SYN-SENT there is nobody to say goodbye to, so the connection just ends. It is an error to close twice.

```stemma
contract minimaltcpip::tcp_connection_block::shutdown(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this
  when is(this, closed) or this.fin_queued_:
    returns some r where not r.has_value_ and stays(this, old this) and this.time_wait_end_ == old this.time_wait_end_
  when is(this, syn_sent) and not this.fin_queued_:
    returns some r where r.has_value_ and ended(this, finished)
  otherwise:
    returns some r where r.has_value_ and this.fin_queued_ and
      goes(this, old this,
        if is(old this, established) then fin_wait_1
        else if is(old this, close_wait) then last_ack
        else uint32(old this.state_))
```

Aborting ends the connection at once (3.10.5). One that was settled already keeps its ending.

```stemma
contract minimaltcpip::tcp_connection_block::abort(this, sender: control_block_sender&)
  by stack
  requires apart(this, sender)
  changes this
  when is(this, closed):
    leaves stays(this, old this)
  otherwise:
    leaves ended(this, if uint32(old this.ending_) == 0 then aborted else uint32(old this.ending_))
```

## Time passes

A connection whose peer has gone silent ends (3.10.8). Until then, sending something again changes no state, but the application may hear of the trouble.

```stemma
contract minimaltcpip::tcp_connection_block::time_out(this, sender: control_block_sender&)
  by stack
  requires apart(this, sender)
  changes this
  returns some r where happened(r, settled) and ended(this, timed_out)

define tries_again(r: minimaltcpip::step, c: minimaltcpip::tcp_connection_block, was: minimaltcpip::tcp_connection_block) =
  if is(c, closed) then happened(r, settled) and ended(c, timed_out)
  else stays(c, was) and (nothing_happened(r) or happened(r, error_reported))

contract minimaltcpip::tcp_connection_block::retransmit(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= syn_sent and not is(this, time_wait)
  requires sane(at(now)) and apart(this, sender)
  changes this
  returns some r where tries_again(r, this, old this)

contract minimaltcpip::tcp_connection_block::probe(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires uint32(this.state_) >= syn_sent and not is(this, time_wait)
  requires sane(at(now)) and apart(this, sender)
  changes this
  returns some r where tries_again(r, this, old this) and not happened(r, error_reported)
```

The stack calls the next one when a deadline has passed. TIME-WAIT is over once its time is.

```stemma
contract minimaltcpip::tcp_connection_block::on_deadline(this, now: minstd::chrono::time_point<minimaltcpip::stack_clock>, sender: control_block_sender&)
  by stack
  requires sane(at(now)) and apart(this, sender)
  changes this
  when is(this, closed):
    returns some r where nothing_happened(r) and stays(this, old this)
  when is(this, time_wait):
    returns some r where nothing_happened(r) and lingers(this, old this, at(now)) and
      goes(this, old this, if at(now) >= at(old this.time_wait_end_) then closed else time_wait)
  otherwise:
    returns some r where tries_again(r, this, old this)
```

## The network complains

A router or the other host can report with ICMP that a segment did not get through. Such a report is easy to forge, so it never ends an established connection. While the connection is being opened, an unreachable port or protocol means that nobody is there. A packet that was too big is dealt with elsewhere.

```stemma
define port_unreachable = 1
define protocol_unreachable = 2
define packet_too_big = 4

contract minimaltcpip::tcp_connection_block::on_icmp_error(this, report: const icmp_report&)
  by stack
  let kind = uint8(report.kind_)
  requires apart(this, report)
  changes this.state_, this.ending_, this.error_
  when kind == packet_too_big:
    returns some r where nothing_happened(r) and stays(this, old this)
  when (kind == port_unreachable or kind == protocol_unreachable) and (is(this, syn_sent) or is(this, syn_received)):
    returns some r where happened(r, settled) and ended(this, unreachable)
  otherwise:
    returns some r where happened(r, error_reported) and stays(this, old this)
```
