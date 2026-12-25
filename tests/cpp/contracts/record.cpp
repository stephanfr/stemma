// A small parser, as a miniature of the one for IPv4 headers: it reads a record
// from a buffer of any length. The faults in `broken` are deliberate.

using u8 = unsigned char;
using u16 = unsigned short;
using u32 = unsigned int;
using size = unsigned long;

namespace shared {
// Bytes that belong to someone else.
class View {
public:
  View() : data_(nullptr), length_(0) {}
  View(const u8 *data, size length) : data_(data), length_(length) {}
  size length() const { return length_; }
  u8 operator[](size at) const { return data_[at]; }
  View from(size at) const { return {data_ + at, length_ - at}; }

private:
  const u8 *data_;
  size length_;
};

// A number of 16 bits, a kind, how many bytes follow, and those.
struct Record {
  u16 number;
  u8 kind;
  View body;
};

struct Parsed {
  bool there;
  Record record;
};

// How often each of two kinds was seen.
struct Seen {
  u32 first, second;
};
} // namespace shared

using namespace shared;

namespace broken {
// Looks at the fourth byte although there may be only three.
Parsed parse(const View &from) {
  Parsed result{};
  if (from.length() < 3)
    return result;
  const size length = from[3];
  if (length > from.length() - 4)
    return result;
  result.there = true;
  result.record.number = static_cast<u16>(from[0] * 256 + from[1]);
  result.record.kind = from[2];
  result.record.body = from.from(4);
  return result;
}

// Forgets the one that it does not count.
void count(Seen &seen, bool second) {
  if (second)
    seen = {0, seen.second + 1};
  else
    seen = {seen.first + 1, 0};
}
} // namespace broken

namespace fixed {
Parsed parse(const View &from) {
  Parsed result{};
  if (from.length() < 4)
    return result;
  const size length = from[3];
  if (length > from.length() - 4)
    return result;
  result.there = true;
  result.record.number = static_cast<u16>(from[0] * 256 + from[1]);
  result.record.kind = from[2];
  result.record.body = from.from(4);
  return result;
}

void count(Seen &seen, bool second) {
  if (second)
    ++seen.second;
  else
    ++seen.first;
}
} // namespace fixed
