// Every check of the C++ adapter has a function here that fails it, and a
// corrected twin. The faults in `broken` are deliberate. tests/cpp/corpus/cases
// says which function is which.

using i8 = signed char;
using u8 = unsigned char;
using i16 = short;
using u16 = unsigned short;
using i32 = int;
using u32 = unsigned int;
using i64 = long;
using u64 = unsigned long;

enum Color { red, green, blue };
enum class Level : u8 { low, high };

// Classes made of integers, which travel in one register.
struct Range {
  i32 begin, end;
};
struct Padded {
  i8 kind; // three bytes of padding follow
  i32 value;
};
struct Triple {
  i16 a, b, c;
};
class Serial {
public:
  friend i32 value_of(Serial s) { return s.value; }

private:
  explicit Serial(i32 v) : value(v) {}
  i32 value;
};

// Two registers.
struct Wide {
  i32 a, b, c;
};
// Classes with pointers, as views of memory have them.
struct Window {
  const u8 *data;
  u64 length;
};
struct Handle {
  const i32 *at;
};
// Too large for registers, so it is copied as bytes.
struct Row {
  i32 cells[8];
};
union Shifted {
  struct {
    i32 before;
    Row row;
  } late;
  struct {
    Row row;
    i32 after;
  } early;
};

// A small class with another one in it, a truth value and an enumeration.
struct Choice {
  Range range;
  bool chosen;
  Level level;
};
// Small too, but its bytes are more than its fields: a value may be missing.
class Maybe {
public:
  Maybe() : empty(0), present(false) {}
  Maybe(i32 v) : value(v), present(true) {}
  union {
    char empty;
    i32 value;
  };
  bool present;
};
// The compiler writes its constructor.
struct Settings {
  i32 share = 100;
  i32 parts = 0;
};
// And makes the elements one by one.
struct Step {
  Step() : by(1) {}
  i32 by;
};
struct Steps {
  Step all[3];
};
// What a call of its functions reaches is not known.
class Source {
public:
  virtual i32 next(Maybe last) noexcept = 0;

protected:
  ~Source() = default;
};
constexpr Settings standard{90, 3};
constexpr i32 table[4] = {1, 2, 3, 2147483647};

namespace broken {

i32 average(i32 a, i32 b) { return (a + b) / 2; }

i32 difference(i32 a, i32 b) { return a > b ? a - b : b - a; }

i32 negate(i32 a) { return -a; }

// Both operands are promoted to int, so 65535 * 65535 overflows.
u16 square(u16 a) { return a * a; }

i32 increment(i32 a) { return ++a; }

i32 constant() { return 2147483647 + 1; }

i64 product(i32 a, i32 b) { return a * b; }

__int128 wide(__int128 a) { return a + 1; }

i32 ratio(i32 part, i32 whole) { return part / whole; }

i32 opposite_ratio(i32 a, i32 b) { return b != 0 ? a / b : 0; }

i32 remainder(i32 a, i32 b) { return b == 0 ? 0 : a % b; }

u32 share(u32 total, u32 parts) { return total / parts; }

i32 by_zero(i32 a) { return a / 0; }

u32 bit(u32 n) { return 1u << n; }

i32 scale_down(i32 a, i32 by) { return a >> by; }

i32 too_far() { return 1 << 40; }

i32 sign(i32 a) {
  if (a > 0)
    return 1;
  if (a < 0)
    return -1;
}

i32 weight(Level level) {
  switch (level) {
  case Level::low:
    return 1;
  case Level::high:
    return 10;
  }
  __builtin_unreachable();
}

i32 larger(i32 a, i32 b) {
  i32 result;
  if (a > b)
    result = a;
  else if (b > a)
    result = b;
  return result;
}

bool out_of_scope(bool first) {
  bool found;
  if (first)
    found = true;
  return found;
}

i32 paint(i32 number) {
  Color color = static_cast<Color>(number);
  return color == blue ? 1 : 0;
}

i32 half_of_even(i32 a) {
  [[assume(a % 2 == 0)]];
  return a / 2;
}

i32 clamp(i32 a) {
  __builtin_assume(a < 100);
  return a < 0 ? 0 : a;
}

// The fault is in the callee, and only this caller brings it out.
static i32 twice(i32 a) noexcept { return a * 2; }
i32 doubled_sum(i32 a, i32 b) {
  if (a < 0 || a > 1000 || b < 0)
    return 0;
  return twice(a) + twice(b);
}

template <class T> T middle(T low, T high) { return (low + high) / 2; }
i64 middles(i32 low, i32 high) {
  return middle<i32>(low, high) + middle<i64>(low, high);
}

i32 checked_add(i32 a, i32 b) {
  i32 sum;
  __builtin_add_overflow(a, b, &sum);
  return sum - 1;
}

i32 port(u16 raw) { return 2147418112 + __builtin_bswap16(raw) + 1; }

i32 likely(i32 a) {
  if (a > 3) [[likely]]
    return a + 1;
  return 0;
}

i32 skipped(i32 a) {
  if (a > 0)
    goto end;
  a = a - 1;
end:
  return a;
}

i32 length(Range r) { return r.end - r.begin; }

i32 previous(Serial s) { return value_of(s) - 1; }

Padded doubled(Padded p) {
  p.value = p.value * 2;
  return p;
}
i32 through_calls(Padded p) { return doubled(p).value + p.kind; }

i32 combined(Triple t) { return t.a * 65536 + t.b - t.c; }

i32 half_set(i32 a) {
  Range r;
  r.begin = a;
  return r.end;
}

// Variables in memory, and pointers to them.

i32 end_of(Range r) {
  const Range *p = &r;
  return p->end + p->begin;
}

i32 newer(i32 a) {
  Range r;
  Range *p = &r;
  p->begin = a;
  // The other one was forgotten.
  return p->end;
}

i32 or_nothing(i32 a) {
  const i32 *p = a > 0 ? &a : nullptr;
  return *p;
}

i32 after_scope(i32 a) {
  const i32 *p;
  {
    i32 b = a;
    p = &b;
  }
  return *p;
}

i32 last_of(i32 a, i32 b) {
  const i32 pair[2] = {a, b};
  const i32 *p = pair;
  return p[2];
}

bool past_end(u8 n) {
  const i32 pair[2] = {n, n};
  const i32 *p = pair;
  return p + (n & 3) != nullptr;
}

bool place_in(u8 i) {
  const i32 many[5] = {i, i, i, i, i};
  return &many[i & 7] != nullptr;
}

bool halves(u32 a) {
  const u8 *bytes = reinterpret_cast<const u8 *>(&a);
  const u16 &half = *reinterpret_cast<const u16 *>(bytes + 1);
  return &half != nullptr;
}

void add_one(i32 &a) { a += 1; }
i32 through_reference(i32 a) {
  add_one(a);
  return a;
}

u8 first(Window w) { return w.data[0]; }
u8 through_class(u8 a) {
  const Window w{&a, 1};
  return first({w.data + 1, w.length});
}

Handle handle(const i32 *p) { return {p}; }
i32 through_handle(i32 a) {
  const Handle h = handle(nullptr);
  return *h.at;
}

i32 total_of(Wide w) { return w.a + w.b + w.c; }
Wide make_wide(i32 a) { return {a, a, a}; }
i32 through_wide(i16 a) { return total_of(make_wide(a * 65536)); }

// Objects that belong to someone else.

i32 width_of(const Range &r) { return r.end - r.begin; }

void widen(Range &r, i32 by) { r.end += by; }

struct Counter {
  i32 n;
  i32 next();
};
i32 Counter::next() { return ++n; }

i32 slide(i32 a) {
  Shifted s = {};
  s.early.row.cells[1] = a;
  s.late.row = s.early.row;
  return s.late.row.cells[1];
}

// Loops.

i32 count_to(i32 n) {
  i32 i = 2147483645;
  while (i <= n)
    ++i;
  return i;
}

u8 share_of(u8 n) {
  u8 i = 255;
  do
    ++i;
  while (i < n);
  return 100 / i;
}

i32 nested(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i)
    for (u8 j = 0; j < i; ++j)
      last = 2147483646 + i + j;
  return last;
}

// The variable is a new one each time around.
i32 newest(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i) {
    i32 found;
    if (i == 0)
      found = i;
    last = found;
  }
  return last;
}


i32 length_of(Choice c) {
  if (!c.chosen || c.level != Level::high)
    return 0;
  return c.range.end - c.range.begin;
}

Choice choose(i32 a) {
  return {{a, a + 1}, a > 0, a > 9 ? Level::high : Level::low};
}
i32 through_choice(i32 a) { return choose(a).range.end; }

i32 looked_up(u8 i) {
  const i32 *entry = &table[i & 3];
  return *entry + 1;
}

const Settings &finer(const Settings &a, const Settings &b) {
  return a.parts > b.parts ? a : b;
}
i32 constant_share(i32 parts) {
  return standard.share / (finer({parts, parts}, standard).parts - 3);
}

Maybe positive(i32 a) { return a > 0 ? Maybe(a) : Maybe(); }
i32 value_of(Maybe m) { return m.value; }
i32 through_maybe(i32 a) { return value_of(positive(a)); }

i32 made_by_compiler(i32 a) {
  Settings s;
  s.share = a;
  return s.share / s.parts;
}

i32 cells_of(Row row) { return row.cells[0] + row.cells[7]; }
i32 through_row(i32 a) { return cells_of({{a, 0, 0, 0, 0, 0, 0, 1}}); }

i32 one_by_one(i32 a) {
  Steps steps;
  return a + steps.all[0].by + steps.all[2].by;
}

i32 skipping(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i) {
    const Settings s{i, 1};
    if (finer(s, standard).parts != 3)
      continue;
    last = 2147483647 + s.share;
  }
  return last;
}

// Atomic operations, on memory of its own and on memory that it is given.
i32 tally(i32 a) {
  i32 count = a;
  __atomic_fetch_add(&count, 1, __ATOMIC_SEQ_CST);
  return __atomic_load_n(&count, __ATOMIC_SEQ_CST) + 1;
}

i32 claim(u8 a) {
  i32 owner = a, expected = 7;
  if (__atomic_compare_exchange_n(&owner, &expected, 2147483647, false,
                                  __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
    return owner + expected;
  return expected - owner;
}

i32 flagged(i32 a) {
  i32 flags = a;
  const i32 before = __atomic_fetch_or(&flags, 1, __ATOMIC_SEQ_CST);
  __atomic_store_n(&flags, flags & 1, __ATOMIC_SEQ_CST);
  return (before & 1) + 2147483647 + (flags - 1);
}

i32 handed_over(i32 a) {
  i32 value = a;
  i32 *slot = &value;
  i32 *old = __atomic_exchange_n(&slot, nullptr, __ATOMIC_SEQ_CST);
  return *slot + (old == nullptr);
}

i32 not_set(bool set) {
  i32 value;
  if (set)
    value = 2;
  return __atomic_load_n(&value, __ATOMIC_SEQ_CST);
}

i32 arrivals(i32 &count) {
  const i32 before = __atomic_fetch_add(&count, 1, __ATOMIC_SEQ_CST);
  return before + 1;
}

i32 load(const i32 &value, int order) { return __atomic_load_n(&value, order); }

// Only one of the orders is ever used.
i32 next_of(const i32 &count) {
  const i32 now = load(count, __ATOMIC_SEQ_CST);
  return now + 1;
}

} // namespace broken

namespace fixed {

i32 average(i32 a, i32 b) {
  return static_cast<i32>((static_cast<i64>(a) + b) / 2);
}

u32 difference(i32 a, i32 b) {
  return a > b ? static_cast<u32>(a) - static_cast<u32>(b)
               : static_cast<u32>(b) - static_cast<u32>(a);
}

i32 negate(i32 a) { return a == -2147483647 - 1 ? 2147483647 : -a; }

u16 square(u16 a) { return static_cast<u32>(a) * a; }

i32 increment(i32 a) {
  if (a < 2147483647)
    ++a;
  return a;
}

i32 constant() { return 2147483646 + 1; }

i64 product(i32 a, i32 b) { return static_cast<i64>(a) * b; }

__int128 wide(__int128 a) { return a < 0 ? a + 1 : a; }

i32 ratio(i32 part, i32 whole) {
  if (whole == 0 || (whole == -1 && part == -2147483647 - 1))
    return 0;
  return part / whole;
}

i32 opposite_ratio(i32 a, i32 b) { return b > 0 ? a / b : 0; }

i32 remainder(i32 a, i32 b) { return b == 0 || b == -1 ? 0 : a % b; }

u32 share(u32 total, u32 parts) { return parts ? total / parts : 0; }

i32 by_zero(i32 a) { return a / 1; }

u32 bit(u32 n) { return n < 32 ? 1u << n : 0; }

i32 scale_down(i32 a, i32 by) { return a >> (by & 31); }

i64 too_far() { return i64{1} << 40; }

i32 sign(i32 a) {
  if (a > 0)
    return 1;
  if (a < 0)
    return -1;
  return 0;
}

i32 weight(Level level) {
  switch (level) {
  case Level::low:
    return 1;
  case Level::high:
    return 10;
  }
  return 0;
}

i32 larger(i32 a, i32 b) {
  i32 result;
  if (a > b)
    result = a;
  else
    result = b;
  return result;
}

bool out_of_scope(bool first) {
  bool found;
  if (first)
    found = true;
  else
    found = false;
  return found;
}

i32 paint(i32 number) {
  if (number < 0 || number > 2)
    return 0;
  Color color = static_cast<Color>(number);
  return color == blue ? 1 : 0;
}

i32 half_of_even(i32 a) {
  if (a % 2 != 0)
    return 0;
  [[assume(a % 2 == 0)]];
  return a / 2;
}

i32 clamp(i32 a) {
  if (a >= 100)
    return 99;
  __builtin_assume(a < 100);
  return a < 0 ? 0 : a;
}

static i32 twice(i32 a) noexcept { return a * 2; }
i32 doubled_sum(i32 a, i32 b) {
  if (a < 0 || a > 1000 || b < 0 || b > 1000)
    return 0;
  return twice(a) + twice(b);
}

template <class T> T middle(T low, T high) { return low / 2 + high / 2; }
i64 middles(i32 low, i32 high) {
  return static_cast<i64>(middle<i32>(low, high)) + middle<i64>(low, high);
}

i32 checked_add(i32 a, i32 b) {
  i32 sum;
  if (__builtin_add_overflow(a, b, &sum) || sum < 0)
    return 0;
  return sum - 1;
}

i32 port(u16 raw) { return 2147418111 + __builtin_bswap16(raw) + 1; }

i32 likely(i32 a) {
  if (a > 3 && a < 1000) [[likely]]
    return a + 1;
  return 0;
}

i32 skipped(i32 a) {
  if (a <= 0)
    goto end;
  a = a - 1;
end:
  return a;
}

i32 length(Range r) { return r.begin >= 0 && r.end >= 0 ? r.end - r.begin : 0; }

i32 previous(Serial s) {
  return value_of(s) == -2147483647 - 1 ? 0 : value_of(s) - 1;
}

Padded doubled(Padded p) {
  p.value = static_cast<i32>(static_cast<u32>(p.value) * 2);
  return p;
}
i64 through_calls(Padded p) {
  const Padded twice = doubled(p);
  return static_cast<i64>(twice.value) + p.kind;
}

i64 combined(Triple t) { return static_cast<i64>(t.a) * 65536 + t.b - t.c; }

i32 half_set(i32 a) {
  Range r;
  r.begin = a;
  r.end = a;
  const Range copy = r;
  return copy.end;
}

// Variables in memory, and pointers to them.

i32 end_of(Range r) {
  const Range *p = &r;
  return p->end;
}

i32 newer(i32 a) {
  Range r;
  Range *p = &r;
  p->begin = a;
  p->end = a;
  return p->end;
}

i32 or_nothing(i32 a) {
  const i32 *p = a > 0 ? &a : nullptr;
  return p ? *p : 0;
}

i32 after_scope(i32 a) {
  const i32 *p;
  i32 b = a;
  p = &b;
  return *p;
}

i32 last_of(i32 a, i32 b) {
  const i32 pair[2] = {a, b};
  const i32 *p = pair;
  return p[1];
}

bool past_end(u8 n) {
  const i32 pair[2] = {n, n};
  const i32 *p = pair;
  return p + (n & 1) != nullptr;
}

bool place_in(u8 i) {
  const i32 many[5] = {i, i, i, i, i};
  return &many[i & 3] != nullptr;
}

bool halves(u32 a) {
  const u8 *bytes = reinterpret_cast<const u8 *>(&a);
  const u16 &half = *reinterpret_cast<const u16 *>(bytes + 2);
  return &half != nullptr;
}

void add_one(i32 &a) { a ^= 1; }
i32 through_reference(i32 a) {
  add_one(a);
  return a;
}

u8 first(Window w) { return w.data[0]; }
u8 through_class(u8 a) {
  const Window w{&a, 1};
  return first({w.data + 0, w.length});
}

Handle handle(const i32 *p) { return {p}; }
i32 through_handle(i32 a) {
  const Handle h = handle(&a);
  return *h.at;
}

i32 total_of(Wide w) { return w.a + w.b + w.c; }
Wide make_wide(i32 a) { return {a, a, a}; }
i32 through_wide(i16 a) { return total_of(make_wide(a)); }

// Objects that belong to someone else.

i64 width_of(const Range &r) { return static_cast<i64>(r.end) - r.begin; }

void widen(Range &r, i32 by) {
  if (by > 0 && r.end <= 2147483647 - by)
    r.end += by;
}

struct Counter {
  i32 n;
  i32 next();
};
i32 Counter::next() { return n < 2147483647 ? ++n : n; }

i32 slide(i32 a) {
  Shifted s = {};
  s.early.row.cells[1] = a;
  const Row moved = s.early.row;
  s.late.row = moved;
  return s.late.row.cells[1];
}

// Loops.

i32 count_to(i32 n) {
  i32 i = 2147483645;
  while (i < n)
    ++i;
  return i;
}

u8 share_of(u8 n) {
  u8 i = 0;
  do
    ++i;
  while (i < n);
  return 100 / i;
}

i32 nested(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i)
    for (u8 j = 0; j < i; ++j)
      last = 2147483392 + (j < 128 ? j : 0);
  return last;
}

// The variable is a new one each time around.
i32 newest(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i) {
    i32 found;
    found = i;
    last = found;
  }
  return last;
}


i32 length_of(Choice c) {
  if (!c.chosen || c.level != Level::high || c.range.begin < 0 ||
      c.range.end < 0)
    return 0;
  return c.range.end - c.range.begin;
}

Choice choose(i32 a) {
  return {{a, a < 100 ? a + 1 : a}, a > 0, a > 9 ? Level::high : Level::low};
}
i32 through_choice(i32 a) { return choose(a).range.end; }

i32 looked_up(u8 i) {
  const i32 *entry = &table[i & 3];
  return *entry - 1;
}

const Settings &finer(const Settings &a, const Settings &b) {
  return a.parts > b.parts ? a : b;
}
i32 constant_share(i32 parts) {
  return standard.share / finer({parts, parts}, standard).parts;
}

Maybe positive(i32 a) { return a > 0 ? Maybe(a) : Maybe(); }
i32 value_of(Maybe m) { return m.present ? m.value : 0; }
i32 through_maybe(i32 a) { return value_of(positive(a)); }

i32 made_by_compiler(i32 a) {
  Settings s;
  s.parts = 7;
  return a / s.parts + s.share / 2;
}

i32 cells_of(Row row) { return row.cells[0] / 2 + row.cells[7]; }
i32 through_row(i32 a) { return cells_of({{a, 0, 0, 0, 0, 0, 0, 1}}); }

i32 one_by_one(i32 a) {
  Steps steps;
  return a / 2 + steps.all[0].by + steps.all[2].by;
}

i32 skipping(u8 n) {
  i32 last = 0;
  for (u8 i = 0; i < n; ++i) {
    const Settings s{i, 1};
    if (finer(s, standard).parts != 3)
      continue;
    last = 2147483000 + s.share;
  }
  return last;
}

// Atomic operations, on memory of its own and on memory that it is given.
i32 tally(i32 a) {
  i32 count = a > 1000 ? 1000 : a;
  __atomic_fetch_add(&count, 1, __ATOMIC_SEQ_CST);
  return __atomic_load_n(&count, __ATOMIC_SEQ_CST) + 1;
}

i32 claim(u8 a) {
  i32 owner = a, expected = 7;
  if (__atomic_compare_exchange_n(&owner, &expected, 2147483647, false,
                                  __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
    return owner - expected;
  return expected - owner;
}

i32 flagged(i32 a) {
  i32 flags = a;
  const i32 before = __atomic_fetch_or(&flags, 1, __ATOMIC_SEQ_CST);
  __atomic_store_n(&flags, flags & 1, __ATOMIC_SEQ_CST);
  return (before & 1) + 2147483646 + (flags - 1);
}

i32 handed_over(i32 a) {
  i32 value = a;
  i32 *slot = &value;
  i32 *old = __atomic_exchange_n(&slot, nullptr, __ATOMIC_SEQ_CST);
  return *old;
}

i32 not_set(bool set) {
  i32 value;
  value = 1;
  if (set)
    value = 2;
  return __atomic_load_n(&value, __ATOMIC_SEQ_CST);
}

i32 arrivals(i32 &count) {
  const i32 before = __atomic_fetch_add(&count, 1, __ATOMIC_SEQ_CST);
  return before == 2147483647 ? before : before + 1;
}

i32 load(const i32 &value, int order) { return __atomic_load_n(&value, order); }

// Only one of the orders is ever used.
i32 next_of(const i32 &count) {
  const i32 now = load(count, __ATOMIC_SEQ_CST);
  return now == 2147483647 ? now : now + 1;
}

} // namespace fixed

// Code that is right but uses what the translation does not cover. It must be
// reported as such, and never as proved.
namespace unsupported {

// This is true only because of how small `n` is, and nobody says so.
i32 loop(u8 n) {
  i32 sum = 0;
  while (n > 0)
    sum += n--;
  return sum;
}

// Nobody says what is there.
i32 pointer(const i32 *p) { return p ? *p : 0; }

i32 changing[4] = {1, 2, 3, 4};
i32 array(u8 i) { return changing[i & 3]; }

struct Mixed {
  i32 value;
  Color color;
};
i32 class_value(i32 a) {
  Mixed m;
  if (a > 0)
    m = {a, red};
  Mixed other = m;
  return a > 0 ? other.value : 0;
}

Range partly_set(i32 a) {
  Range r;
  if (a > 0)
    r.begin = a;
  r.end = a;
  return r;
}

i32 floating(i32 a) { return static_cast<i32>(a * 0.5); }

i32 counter;
i32 waiting() { return __atomic_load_n(&counter, __ATOMIC_SEQ_CST); }

i32 atomic(i32 a) { return __atomic_fetch_and(&a, 1, __ATOMIC_SEQ_CST); }

i32 fence(i32 a) {
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  return a;
}

i32 weak(i32 a) {
  i32 expected = a;
  __atomic_compare_exchange_n(&a, &expected, 1, true, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  return a;
}

// Tasks may see these in another order than they happened.
i32 relaxed(i32 a) { return __atomic_load_n(&a, __ATOMIC_RELAXED); }

// This is right only if nobody else changes the count.
i32 twice(i32 &count) {
  const i32 first = __atomic_load_n(&count, __ATOMIC_SEQ_CST);
  return __atomic_load_n(&count, __ATOMIC_SEQ_CST) == first ? 1 : 2147483647 + first / first;
}

i32 throws(i32 a) {
  try {
    if (a < 0)
      throw a;
  } catch (i32) {
    return 0;
  }
  return a;
}

i32 assembly(i32 a) {
  asm volatile("nop");
  return a;
}

using Callback = i32 (*)(i32) noexcept;
Callback callback;
i32 indirect(i32 a) { return callback(a); }

extern "C" i32 not_defined_here(i32 a) noexcept;
i32 undefined(i32 a) { return not_defined_here(a); }

i32 color_number(Color color) { return color; }

i32 other(u32 a) { return a ? __builtin_clz(a) : 32; }

[[clang::no_sanitize("undefined")]] i32 unchecked() { return 2147483647 + 1; }

[[gnu::weak]] i32 replaceable(i32 a) { return a; }

i32 jumps_back(u8 n) {
again:
  if (n > 9) {
    n -= 9;
    goto again;
  }
  return n;
}

// A caller of something unsupported.
i32 through(u8 n) { return jumps_back(n); }

// Nobody says what the function that is reached does.
i32 asks(Source &source) { return source.next(1) == 1 ? 1 : 0; }

i32 recursive(u8 n) { return n == 0 ? 0 : recursive(n - 1); }

template <class T> T never_used(T a) { return a; }

} // namespace unsupported
