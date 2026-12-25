// Checks that a release build can leave out where a call is proved not to need
// them. adapters/cpp-opt/test/facts_test.py says what has to happen to each.

[[gnu::noinline]] int half(int value, int by) noexcept {
  if (by == 0)
    return -9;
  return static_cast<int>(static_cast<unsigned>(value) / static_cast<unsigned>(by));
}

// The divisor is never 0 here.
int proven(int value, int by) noexcept {
  if (by < 1)
    return -1;
  return half(value, by);
}

// Here it may be.
int unproven(int value, int by) noexcept { return half(value, by); }

// It is not 0 here either, but the sum may overflow. Code with undefined
// behavior may do anything, so nothing that is proved about it counts.
int broken_sum(int value, int by) noexcept {
  if (by < 1)
    return -1;
  return half(value + 1, by);
}

int fixed_sum(int value, int by) noexcept {
  if (by < 1 || value == 2147483647)
    return -1;
  return half(value + 1, by);
}

struct Pair {
  int first, second;
  unsigned used;
};

[[gnu::noinline]] int read(const Pair &pair, unsigned index) noexcept {
  if (index >= 2)
    return -1;
  if (index >= pair.used)
    return -2;
  return index == 0 ? pair.first : pair.second;
}

// The index stays the same. But what `used` is when it is tested says nothing
// about what it is when `read` looks again: another thread or a device may have
// changed it. So only the first test in `read` can go.
int shared(const Pair &pair, unsigned index) noexcept {
  if (index >= 2 || index >= pair.used)
    return -3;
  return read(pair, index);
}

// Here nobody else can.
int own(int value, unsigned index) noexcept {
  const Pair pair{value, 7, 2};
  if (index >= 2)
    return -3;
  return read(pair, index);
}

// Two calls deep, and in a loop.
int rounds(int value, unsigned count) noexcept {
  for (unsigned i = 0; i < count && i < 8; ++i)
    value = proven(value, static_cast<int>(i) + 1);
  return value;
}
