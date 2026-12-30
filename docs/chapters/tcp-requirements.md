# What RFC 9293 asks for

RFC 9293 numbers its rules: MUST-1, SHLD-1 and so on. This chapter lists those that are about reading segments and about the states of a connection, and names the contracts that say what the rule says. Rules without a number of their own go by their section. A rule counts as met only if all its contracts are proved, and the report names what the proofs take on trust.

Rules about the content of what is sent, about timing, and about the parts of the stack around a connection come at the end. No contract covers them yet, and each says why.

## Reading a segment

```stemma
requirement "RFC 9293 MUST-1"
  says "The window size MUST be treated as an unsigned number"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-3"
  says "The TCP checksum is never optional: the receiver MUST check it"
  met by minimaltcpip::tcp_segment::parse, minimaltcpip::ip_transport_checksum

requirement "RFC 9293 MUST-4, receiving"
  says "The options End of Option List, No-Operation and Maximum Segment Size MUST be supported"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-5"
  says "A TCP implementation MUST be able to receive a TCP option in any segment"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-6"
  says "A TCP implementation MUST ignore without error any TCP option it does not implement, assuming that the option has a length field"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-7"
  says "TCP implementations MUST be prepared to handle an illegal option length, such as zero"
  met by minimaltcpip::tcp_segment::parse

requirement "RFC 9293 MUST-64"
  says "Receivers MUST be prepared to process options even if they do not begin on a word boundary"
  met by minimaltcpip::tcp_segment::parse
```

## Opening

```stemma
requirement "RFC 9293 section 3.10.1"
  says "An active OPEN enters SYN-SENT"
  met by minimaltcpip::tcp_connection_block::connect

requirement "RFC 9293 section 3.10.7.2, third step"
  says "A SYN that reaches a listener sets RCV.NXT to SEG.SEQ+1 and SND.NXT to ISS+1, and the state becomes SYN-RECEIVED"
  met by minimaltcpip::tcp_connection_block::accept

requirement "RFC 9293 section 3.10.7.3"
  says "In SYN-SENT an acknowledgment of anything but our SYN is dropped; a reset with a good acknowledgment closes the connection; a SYN with one establishes it; a SYN without one leads to SYN-RECEIVED; everything else is dropped"
  met by minimaltcpip::tcp_connection_block::on_syn_sent, minimaltcpip::tcp_connection_block::on_input

requirement "RFC 9293 MUST-10"
  says "A TCP implementation MUST support simultaneous open attempts"
  met by minimaltcpip::tcp_connection_block::on_syn_sent, minimaltcpip::tcp_connection_block::on_synchronized

requirement "RFC 9293 MUST-11"
  says "A TCP implementation MUST keep track of whether a connection has reached SYN-RECEIVED state as the result of a passive OPEN or an active OPEN"
  met by minimaltcpip::tcp_connection_block::connect, minimaltcpip::tcp_connection_block::accept,
    minimaltcpip::tcp_connection_block::on_syn_sent, minimaltcpip::tcp_connection_block::reset
```

## Segments in the other states

```stemma
requirement "RFC 9293 section 3.10.7.4, first step"
  says "A segment that lies outside of the receive window is dropped"
  met by minimaltcpip::tcp_connection_block::on_synchronized, minimaltcpip::tcp_connection_block::on_input

requirement "RFC 9293 section 3.10.7.4, second step"
  says "A reset at exactly RCV.NXT MUST reset the connection; one elsewhere in the window MUST NOT"
  met by minimaltcpip::tcp_connection_block::on_synchronized, minimaltcpip::tcp_connection_block::reset

requirement "RFC 9293 section 3.10.7.4, fourth step"
  says "A SYN in a synchronized state MUST be dropped; in SYN-RECEIVED after a passive OPEN the listener starts over"
  met by minimaltcpip::tcp_connection_block::on_synchronized

requirement "RFC 9293 section 3.10.7.4, fifth step"
  says "A segment without ACK is dropped. In SYN-RECEIVED an acknowledgment of our SYN establishes the connection. An acknowledgment of our FIN leads from FIN-WAIT-1 to FIN-WAIT-2, from CLOSING to TIME-WAIT and from LAST-ACK to CLOSED"
  met by minimaltcpip::tcp_connection_block::on_synchronized, minimaltcpip::tcp_connection_block::finish_handshake,
    minimaltcpip::tcp_connection_block::close_our_side

requirement "RFC 9293 MAY-12"
  says "An acknowledgment is only acceptable if it lies between SND.UNA - MAX.SND.WND and SND.NXT; other segments MUST be discarded"
  met by minimaltcpip::tcp_connection_block::on_synchronized

requirement "RFC 9293 section 3.10.7.4, eighth step"
  says "The peer's FIN leads from ESTABLISHED to CLOSE-WAIT, from FIN-WAIT-1 to CLOSING or TIME-WAIT and from FIN-WAIT-2 to TIME-WAIT; in the other states the connection remains where it is"
  met by minimaltcpip::tcp_connection_block::on_synchronized, minimaltcpip::tcp_connection_block::take_data,
    minimaltcpip::tcp_connection_block::close_peers_side
```

## Closing

```stemma
requirement "RFC 9293 section 3.10.4"
  says "CLOSE leads from ESTABLISHED to FIN-WAIT-1 and from CLOSE-WAIT to LAST-ACK; in SYN-SENT it deletes the connection; a second CLOSE is an error"
  met by minimaltcpip::tcp_connection_block::shutdown

requirement "RFC 9293 section 3.10.5"
  says "ABORT closes the connection in every state"
  met by minimaltcpip::tcp_connection_block::abort

requirement "RFC 9293 MUST-12"
  says "If the connection is closed by the remote side due to a FIN or RST, the local application MUST be informed whether it closed normally or was aborted"
  met by minimaltcpip::tcp_connection_block::close_our_side, minimaltcpip::tcp_connection_block::close_peers_side,
    minimaltcpip::tcp_connection_block::reset, minimaltcpip::tcp_connection_block::on_synchronized

requirement "RFC 9293 MUST-13"
  says "When a connection is closed actively, it MUST linger in the TIME-WAIT state for a time 2xMSL. The code takes 60 seconds as the MSL"
  met by minimaltcpip::tcp_connection_block::time_wait, minimaltcpip::tcp_connection_block::on_deadline,
    minimaltcpip::tcp_connection_block::on_synchronized

requirement "RFC 9293 section 3.10.8, user timeout"
  says "A connection that times out is closed, and the user is told so"
  met by minimaltcpip::tcp_connection_block::time_out, minimaltcpip::tcp_connection_block::on_deadline

requirement "RFC 9293 section 3.10.8, time-wait timeout"
  says "When the time-wait timeout expires, the state becomes CLOSED"
  met by minimaltcpip::tcp_connection_block::on_deadline
```

## Errors from the network

```stemma
requirement "RFC 9293 MUST-56"
  says "After an ICMP message about a soft error, TCP MUST NOT abort the connection"
  met by minimaltcpip::tcp_connection_block::on_icmp_error

requirement "RFC 9293 SHLD-25"
  says "It SHOULD make the information about a soft error available to the application"
  met by minimaltcpip::tcp_connection_block::on_icmp_error
```

## Not met by any contract yet

Nothing here is known to be wrong. It has not been proved.

```stemma
requirement "RFC 9293, resets and acknowledgments in reply"
  says "Section 3.10.7 says for many segments which reset or acknowledgment is sent in reply (also MUST-58, MUST-59 and MUST-66 for the URG field)"
  not met because "the contracts say how the connection changes, not what is sent"

requirement "RFC 9293, what is sent"
  says "Rules on the segments that are sent: MUST-2, MUST-4 for sending, MUST-14 to MUST-17, MUST-38, MUST-39, MUST-60 to MUST-62, MUST-65, MUST-67 to MUST-69"
  not met because "the contracts say how the connection changes, not what is sent"

requirement "RFC 9293, timing and congestion control"
  says "Rules on when something is sent or sent again, how much of it, and when a connection times out: MUST-18 to MUST-23, MUST-34 to MUST-37, MUST-40"
  not met because "of these parts only safety is proved"

requirement "RFC 9293, order and completeness of the data"
  says "Segment text reaches the user in order, and each byte once (section 3.10.7.4, seventh step)"
  not met because "the buffers are proved, but not yet that the connection stores each segment in the right place"

requirement "RFC 9293, urgent data"
  says "Rules on the urgent mechanism: MUST-30 to MUST-33"
  not met because "the contracts say nothing about urgent data"

requirement "RFC 9293, initial sequence numbers"
  says "Initial sequence numbers follow a clock and cannot be guessed: MUST-8, MUST-9"
  not met because "they are chosen outside of the connection"

requirement "RFC 9293, listeners and addresses"
  says "Rules on listening, addresses, IP options and source validation: MUST-41 to MUST-55, MUST-57, MUST-63"
  not met because "no contract covers the stack around the connections"

requirement "RFC 9293, keep-alives"
  says "Rules on keep-alives, if there are any: MUST-24 to MUST-29"
  not met because "no contract says that none are sent"

requirement "One task at a time"
  says "While the stack works on a connection, no other task changes its ordinary fields"
  not met because "the lock that sees to it is taken on trust until the proofs about tasks"
```
