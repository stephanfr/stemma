// Calls everything in demo.cpp with many inputs and prints the results, which
// have to be the same for every build.
#include <cstdio>

struct Pair {
  int first, second;
  unsigned used;
};

int proven(int, int) noexcept;
int unproven(int, int) noexcept;
int broken_sum(int, int) noexcept;
int fixed_sum(int, int) noexcept;
int shared(const Pair &, unsigned) noexcept;
int own(int, unsigned) noexcept;
int rounds(int, unsigned) noexcept;

int main() {
  const int values[] = {-2147483647 - 1, -7, -1, 0, 1, 2, 9, 1000, 2147483647};
  for (const int a : values)
    for (const int b : values) {
      const unsigned index = static_cast<unsigned>(b);
      // Not where it overflows.
      const int sum = a == 2147483647 ? 0 : broken_sum(a, b);
      std::printf("%d %d: %d %d %d %d %d %d\n", a, b, proven(a, b), unproven(a, b), sum,
                  fixed_sum(a, b), own(a, index), rounds(a, index));
      for (unsigned used = 0; used < 4; ++used)
        std::printf("%d ", shared(Pair{a, 5, used}, index));
    }
}
