// The first version. after.cpp is the same file one commit later.
namespace demo {

struct Pair {
  int first;
  int second = 7;
};

template <typename T> T twice(T value) { return value + value; }

int sum(const int *values, int count) {
  int total = 0;
  for (int i = 0; i < count; ++i)
    total += values[i];
  return total;
}

int count_twice(int n) {
  int result = 0;
  while (n > 0)
    --n, ++result;
  while (result > 100)
    --result;
  return result;
}

int copies(int n) {
  for (int i = 0; i < 3; ++i)
    ++n;
  return n;
}

int untouched(int x) {
  Pair pair{x, 1};
  return twice(pair.first) + pair.second;
}

int renamed_away(int x) { return x - 1; }

} // namespace demo
