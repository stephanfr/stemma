// Short lists inside of objects, as a miniature of what a TCP connection keeps
// about the ranges it is missing. The faults in `broken` are deliberate.

using u8 = unsigned char;
using u32 = unsigned int;
using size = unsigned long;

namespace shared {
struct Range {
  u32 begin;
  u32 end;
};

// As many ranges as fit. The others have no value.
template <size Most> class List {
public:
  List() : size_(0) {}
  size length() const { return size_; }
  const Range &operator[](size at) const { return items_[at]; }
  Range &operator[](size at) { return items_[at]; }
  const Range *begin() const { return items_; }
  const Range *end() const { return items_ + size_; }
  void push(const Range &one) { items_[size_++] = one; }
  void pop() { size_--; }

private:
  union {
    Range items_[Most];
  };
  size size_;
};

// What was sent and not confirmed yet. The first is never past the second.
struct Window {
  int first;
  int next;
  u32 mode;
  List<4> missing;
};
} // namespace shared

using namespace shared;

namespace broken {
void restart(Window &w) { w.first = w.next + 1; }

int open(Window &w) {
  restart(w);
  return w.next - w.first;
}

Range choose(const Range &a, const Range &b, bool first) {
  const Range chosen = first ? b : a;
  return chosen;
}

u32 replace(size at, u32 value) {
  u32 values[4] = {1, 2, 3, 4};
  values[at + 1] = value;
  return values[at];
}

u32 count() {
  u32 sum = 0;
  for (u32 i = 0; i <= 4; i++)
    sum += 2;
  return sum;
}

size without(const List<4> &list, size at) {
  List<4> rest;
  for (size k = 0; k < list.length(); k++)
    rest.push(list[k]);
  for (size i = at; i < rest.length(); i++)
    rest[i].end = rest[i + 1].end;
  rest.pop();
  return rest.length();
}

u32 filled(const List<4> &list) {
  List<4> found;
  for (const Range &one : list)
    if (one.begin != one.end)
      found.push(one);
  return found[0].end;
}

List<4> read(const u8 *data, size length) {
  List<4> all;
  for (size at = 0; at < length && all.length() < 4; at += 2)
    all.push({data[at], data[at + 2]});
  return all;
}

u32 rounds(u32 times) {
  List<4> list;
  u32 all = 0;
  for (u32 i = 0; i < times; i++) {
    for (size k = 0; k < list.length(); k++)
      list[k].end++;
    list.pop();
  }
  return all;
}

void forget(Window &w) {
  w.mode = 0;
  while (w.missing.length() >= 0 && w.mode < 5) {
    w.missing.pop();
    w.mode++;
  }
}

size most(size wanted) { return wanted < 4 ? wanted : 4; }

void clear(List<4> &list, size wanted) {
  const size count = most(wanted);
  for (size i = 0; i <= count; i++)
    list[i].begin = 0;
}
} // namespace broken

namespace fixed {
void restart(Window &w) { w.first = w.next; }

int open(Window &w) {
  restart(w);
  return w.next - w.first;
}

Range choose(const Range &a, const Range &b, bool first) {
  const Range chosen = first ? a : b;
  return chosen;
}

u32 replace(size at, u32 value) {
  u32 values[4] = {1, 2, 3, 4};
  values[at] = value;
  return values[at];
}

u32 count() {
  u32 sum = 0;
  for (u32 i = 0; i < 4; i++)
    sum += 2;
  return sum;
}

size without(const List<4> &list, size at) {
  List<4> rest;
  for (size k = 0; k < list.length(); k++)
    rest.push(list[k]);
  for (size i = at; i + 1 < rest.length(); i++)
    rest[i].end = rest[i + 1].end;
  rest.pop();
  return rest.length();
}

u32 filled(const List<4> &list) {
  List<4> found;
  for (const Range &one : list)
    if (one.begin != one.end)
      found.push(one);
  return found.length() > 0 ? found[0].end : 0;
}

List<4> read(const u8 *data, size length) {
  List<4> all;
  for (size at = 0; at < length && all.length() < 4; at += 2)
    all.push({data[at], data[at + 1]});
  return all;
}

u32 rounds(u32 times) {
  List<4> list;
  u32 all = 0;
  for (u32 i = 0; i < times; i++) {
    for (size k = 0; k < list.length(); k++)
      list[k].end++;
    if (list.length() > 0)
      list.pop();
  }
  return all;
}

void forget(Window &w) {
  w.mode = 0;
  while (w.missing.length() > 0 && w.mode < 5) {
    w.missing.pop();
    w.mode++;
  }
}

size most(size wanted) { return wanted < 4 ? wanted : 4; }

void clear(List<4> &list, size wanted) {
  const size count = most(wanted);
  for (size i = 0; i < count; i++)
    list[i].begin = 0;
}
} // namespace fixed

// Where it writes changes, and the list belongs to someone else.
namespace unsupported {
void remove(List<4> &list, size at) {
  for (size i = at; i + 1 < list.length(); i++)
    list[i] = list[i + 1];
  list.pop();
}
} // namespace unsupported
