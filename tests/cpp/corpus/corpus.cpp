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

i32 length(Range r) {
  return r.begin >= 0 && r.end >= 0 ? r.end - r.begin : 0;
}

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

} // namespace fixed

// Code that is right but uses what the translation does not cover. It must be
// reported as such, and never as proved.
namespace unsupported {

i32 loop(u8 n) {
  i32 sum = 0;
  while (n > 0)
    sum += n--;
  return sum;
}

i32 pointer(const i32 *p) { return p ? *p : 0; }

i32 array(u8 i) {
  const i32 table[4] = {1, 2, 3, 4};
  return table[i & 3];
}

struct Choice {
  i32 value;
  bool chosen;
};
i32 class_value(Choice c) { return c.value; }

Range partly_set(i32 a) {
  Range r;
  if (a > 0)
    r.begin = a;
  r.end = a;
  return r;
}

i32 reached_by_pointer(Range r) {
  const Range *p = &r;
  return p->end;
}

i32 floating(i32 a) { return static_cast<i32>(a * 0.5); }

i32 counter;
i32 atomic() { return __atomic_load_n(&counter, __ATOMIC_ACQUIRE); }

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

// A caller of something unsupported.
i32 through(u8 n) { return loop(n); }

i32 recursive(u8 n) { return n == 0 ? 0 : recursive(n - 1); }

template <class T> T never_used(T a) { return a; }

} // namespace unsupported
