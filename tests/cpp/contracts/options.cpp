// A list of options, as a miniature of those in a TCP header, and a question to
// something that can be of any kind. The faults in `broken` are deliberate.

using u8 = unsigned char;
using size = unsigned long;

namespace shared {
// Bytes that belong to someone else.
class View {
public:
  View() : data_(nullptr), length_(0) {}
  View(const u8 *data, size length) : data_(data), length_(length) {}
  size length() const { return length_; }
  u8 operator[](size at) const { return data_[at]; }
  View part(size at, size length) const { return {data_ + at, length}; }

private:
  const u8 *data_;
  size length_;
};

// Empty at first: then its byte holds something else.
class Maybe {
public:
  Maybe() : filled_(false), nothing_(0) {}
  void operator=(u8 value) {
    value_ = value;
    filled_ = true;
  }

private:
  bool filled_;
  union {
    char nothing_;
    u8 value_;
  };
};

// The last limit and the last name, if there are any.
struct Options {
  Maybe limit;
  View name;
};

struct Read {
  bool right;
  Options options;
};

// Gives out numbers. What it is made of is up to others.
class Source {
public:
  virtual u8 next(u8 below) = 0;
};
} // namespace shared

using namespace shared;

// Each option is a kind, a length that counts both, and its content: 1 has one
// byte, 2 a name.

namespace broken {
// Takes the length for the limit.
Read read(const View &from) {
  Options found;
  for (size at = 0; at < from.length();) {
    const u8 kind = from[at];
    const size length = at + 1 < from.length() ? from[at + 1] : 0;
    if (length < 2 || at + length > from.length() || (kind == 1 && length != 3))
      return {false, {}};
    if (kind == 1)
      found.limit = from[at + 1];
    if (kind == 2)
      found.name = from.part(at + 2, length - 2);
    at += length;
  }
  return {true, found};
}

// The number can be the limit itself.
u8 pick(Source &from, u8 below) { return from.next(below) + 1; }
} // namespace broken

namespace fixed {
Read read(const View &from) {
  Options found;
  for (size at = 0; at < from.length();) {
    const u8 kind = from[at];
    const size length = at + 1 < from.length() ? from[at + 1] : 0;
    if (length < 2 || at + length > from.length() || (kind == 1 && length != 3))
      return {false, {}};
    if (kind == 1)
      found.limit = from[at + 2];
    if (kind == 2)
      found.name = from.part(at + 2, length - 2);
    at += length;
  }
  return {true, found};
}

u8 pick(Source &from, u8 below) { return from.next(below); }
} // namespace fixed
