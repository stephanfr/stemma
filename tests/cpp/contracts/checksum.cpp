// The Internet checksum in one loop, against the contract in checksum.md. Each
// broken one has a corrected twin.

namespace broken {

// Reads one byte too many when the length is odd.
unsigned short past_odd(const unsigned char *data, unsigned size) {
  unsigned sum = 0;
  for (unsigned i = 0; i < size; i += 2) {
    sum += unsigned{data[i]} << 8 | data[i + 1];
    sum = (sum & 0xffff) + (sum >> 16);
  }
  return static_cast<unsigned short>(~sum);
}

// Puts the odd byte into the low half of its word.
unsigned short low_odd(const unsigned char *data, unsigned size) {
  unsigned sum = 0, i = 0;
  for (; i + 1 < size; i += 2) {
    sum += unsigned{data[i]} << 8 | data[i + 1];
    sum = (sum & 0xffff) + (sum >> 16);
  }
  if (i < size) {
    sum += data[i];
    sum = (sum & 0xffff) + (sum >> 16);
  }
  return static_cast<unsigned short>(~sum);
}

// Drops what overflows instead of adding it back in.
unsigned short no_carry(const unsigned char *data, unsigned size) {
  unsigned sum = 0, i = 0;
  for (; i + 1 < size; i += 2)
    sum = (sum + (unsigned{data[i]} << 8 | data[i + 1])) & 0xffff;
  if (i < size)
    sum = (sum + (unsigned{data[i]} << 8)) & 0xffff;
  return static_cast<unsigned short>(~sum);
}

} // namespace broken

namespace fixed {

unsigned short past_odd(const unsigned char *data, unsigned size) {
  unsigned sum = 0;
  for (unsigned i = 0; i < size; i += 2) {
    sum += unsigned{data[i]} << 8 | (i + 1 < size ? data[i + 1] : 0);
    sum = (sum & 0xffff) + (sum >> 16);
  }
  return static_cast<unsigned short>(~sum);
}

unsigned short low_odd(const unsigned char *data, unsigned size) {
  unsigned sum = 0, i = 0;
  for (; i + 1 < size; i += 2) {
    sum += unsigned{data[i]} << 8 | data[i + 1];
    sum = (sum & 0xffff) + (sum >> 16);
  }
  if (i < size) {
    sum += unsigned{data[i]} << 8;
    sum = (sum & 0xffff) + (sum >> 16);
  }
  return static_cast<unsigned short>(~sum);
}

unsigned short no_carry(const unsigned char *data, unsigned size) {
  unsigned sum = 0, i = 0;
  for (; i + 1 < size; i += 2) {
    sum += unsigned{data[i]} << 8 | data[i + 1];
    sum = (sum & 0xffff) + (sum >> 16);
  }
  if (i < size) {
    sum += unsigned{data[i]} << 8;
    sum = (sum & 0xffff) + (sum >> 16);
  }
  return static_cast<unsigned short>(~sum);
}

} // namespace fixed
