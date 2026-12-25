// Times the IPv4 parser and the checksum of several builds of minimaltcpip,
// all of them in this program under names of their own. ipv4_demo.py makes it.
//
// Prints nanoseconds per call: the median of many rounds, in which the builds
// take turns. Takes less than a minute. With the arguments BUILD KIND CALLS it
// only makes these calls, for ipv4_demo.py to count the instructions.
//
// The project has a standard library of its own, so only C is used here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "ipv4.h"

using minimaltcpip::byte_view;
using minimaltcpip::ipv4_header;

#define BUILD(name)                                                            \
  namespace name {                                                             \
  ipv4_header::parse_result parse(byte_view) __asm__(                          \
      #name "__ZN12minimaltcpip11ipv4_header5parseENS_9byte_viewE");           \
  uint16_t checksum(byte_view) __asm__(                                        \
      #name "__ZN12minimaltcpip17internet_checksumENS_9byte_viewE");           \
  }
BUILD(plain)
BUILD(facts)
BUILD(gcc)

namespace {

constexpr const char *BUILDS[] = {"Clang", "Clang with facts", "GCC"};
constexpr decltype(&plain::parse) PARSE[] = {plain::parse, facts::parse,
                                             gcc::parse};
constexpr decltype(&plain::checksum) CHECKSUM[] = {
    plain::checksum, facts::checksum, gcc::checksum};
constexpr int ROUNDS = 101;

double now() {
  timespec time;
  clock_gettime(CLOCK_MONOTONIC, &time);
  return static_cast<double>(time.tv_sec) * 1e9 +
         static_cast<double>(time.tv_nsec);
}

unsigned sink;

// Nanoseconds for one call, by build.
template <typename Call>
void measure(const char *what, unsigned calls, Call call) {
  static double times[3][ROUNDS];
  for (int round = -5; round < ROUNDS; ++round)
    for (int turn = 0; turn < 3; ++turn) {
      const int build = (turn + round + 6) % 3;
      const double start = now();
      for (unsigned i = 0; i < calls; ++i)
        sink += call(build, i);
      const double end = now();
      if (round >= 0) // the first ones only warm up
        times[build][round] = (end - start) / calls;
    }
  printf("%-34s", what);
  double median[3];
  for (int build = 0; build < 3; ++build) {
    qsort(times[build], ROUNDS, sizeof(double),
          [](const void *a, const void *b) {
            const double x = *static_cast<const double *>(a),
                         y = *static_cast<const double *>(b);
            return x < y ? -1 : x > y ? 1 : 0;
          });
    median[build] = times[build][ROUNDS / 2];
    printf(" %17.2f", median[build]);
  }
  printf("   %+6.1f %%\n", (median[1] / median[0] - 1) * 100);
}

struct Packet {
  uint8_t bytes[160];
  unsigned length;
  byte_view view() const { return byte_view(bytes, length); }
};

// With a right checksum.
void fill(Packet &packet, unsigned number, unsigned options) {
  const unsigned header = 20 + options;
  packet.length = header + 64;
  uint8_t *bytes = packet.bytes;
  for (unsigned i = 0; i < packet.length; ++i)
    bytes[i] = static_cast<uint8_t>(i * 31 + number * 7);
  bytes[0] = static_cast<uint8_t>(0x40 | header / 4);
  bytes[2] = static_cast<uint8_t>(packet.length >> 8);
  bytes[3] = static_cast<uint8_t>(packet.length);
  bytes[6] = 0x40, bytes[7] = 0, bytes[8] = 64, bytes[9] = 17;
  bytes[10] = bytes[11] = 0;
  const uint16_t sum = plain::checksum(byte_view(bytes, header));
  bytes[10] = static_cast<uint8_t>(sum >> 8),
  bytes[11] = static_cast<uint8_t>(sum);
}

Packet short_ones[64], with_options[64], damaged[64];

} // namespace

int main(int count, char **arguments) {
  for (unsigned i = 0; i < 64; ++i) {
    fill(short_ones[i], i, 0);
    fill(with_options[i], i, 4 + i % 10 * 4);
    fill(damaged[i], i, 0);
    damaged[i].bytes[12] ^= 1;
  }
  if (count == 4) {
    const auto parse = PARSE[atoi(arguments[1])];
    const Packet *all = atoi(arguments[2]) == 1 ? with_options : short_ones;
    const bool cut = atoi(arguments[2]) == 2;
    const int calls = atoi(arguments[3]);
    for (int i = 0; i < calls; ++i)
      sink += parse(cut ? byte_view(all[i % 64].bytes, 10) : all[i % 64].view())
                  .has_value();
    return 0;
  }
  // Every build gives the same answers.
  for (const Packet *all : {short_ones, with_options, damaged})
    for (unsigned i = 0; i < 64; ++i)
      for (unsigned length = 0; length <= all[i].length; ++length) {
        const byte_view view(all[i].bytes, length);
        const auto wanted = plain::parse(view);
        for (int build = 1; build < 3; ++build) {
          const auto got = PARSE[build](view);
          if (got.has_value() != wanted.has_value() ||
              CHECKSUM[build](view) != plain::checksum(view) ||
              (got && (got->source() != wanted->source() ||
                       got->destination() != wanted->destination() ||
                       got->payload().length() != wanted->payload().length() ||
                       got->payload().data() != wanted->payload().data()))) {
            printf("%s gives another answer\n", BUILDS[build]);
            return 1;
          }
        }
      }
  if (!plain::parse(short_ones[0].view()) ||
      !plain::parse(with_options[9].view()) ||
      plain::parse(damaged[0].view())) {
    printf("the packets are not what they should be\n");
    return 1;
  }

  printf("%-34s %17s %17s %17s   facts\n", "nanoseconds per call", BUILDS[0],
         BUILDS[1], BUILDS[2]);
  const auto parse = [](const Packet *all, unsigned cut = 0) {
    return [all, cut](int build, unsigned i) {
      const Packet &packet = all[i % 64];
      const byte_view view(packet.bytes, cut ? cut : packet.length);
      return static_cast<unsigned>(PARSE[build](view).has_value());
    };
  };
  measure("parse: 20-byte header", 20000, parse(short_ones));
  measure("parse: header with options", 20000, parse(with_options));
  measure("parse: wrong checksum", 20000, parse(damaged));
  measure("parse: too short", 100000, parse(short_ones, 10));
  static uint8_t bytes[1500];
  for (unsigned i = 0; i < sizeof bytes; ++i)
    bytes[i] = static_cast<uint8_t>(i * 31);
  for (const unsigned length : {20u, 21u, 1500u}) {
    char name[40];
    snprintf(name, sizeof name, "checksum: %u bytes", length);
    measure(name, length > 100 ? 1000 : 20000, [&](int build, unsigned) {
      return static_cast<unsigned>(CHECKSUM[build](byte_view(bytes, length)));
    });
  }
  return sink == 12345;
}
