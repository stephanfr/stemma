// Comparisons of numbers that wrap around, like those of TCP, against the
// contracts in sequence.md. Each broken one has a corrected twin.

class Sequence {
public:
  constexpr explicit Sequence(unsigned value) noexcept : value_(value) {}

  // Right only as long as no number has passed 0 again.
  friend constexpr bool naive_before(Sequence a, Sequence b) noexcept {
    return a.value_ < b.value_;
  }
  friend constexpr bool operator<(Sequence a, Sequence b) noexcept {
    return static_cast<int>(a.value_ - b.value_) < 0;
  }

  friend constexpr unsigned value_of(Sequence a) noexcept { return a.value_; }

private:
  unsigned value_;
};

namespace broken {

bool before(Sequence a, Sequence b) { return naive_before(a, b); }

// Wrong only for opposite numbers, for which `a < b` and `b < a` can both hold.
int order(Sequence a, Sequence b) { return a < b ? -1 : b < a ? 1 : 0; }

// The contract of `slot` asks for a number below 8.
int slot(unsigned n) { return 1 << (n + 24); }
int slot_of(Sequence a) { return slot(value_of(a) % 9); }

} // namespace broken

namespace fixed {

bool before(Sequence a, Sequence b) { return a < b; }

int order(Sequence a, Sequence b) {
  if (value_of(a) - value_of(b) == 0x80000000)
    return 0;
  return a < b ? -1 : b < a ? 1 : 0;
}

int slot(unsigned n) { return 1 << (n + 20); }
int slot_of(Sequence a) { return slot(value_of(a) % 8); }

} // namespace fixed
