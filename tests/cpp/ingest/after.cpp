// The second version. Each function shows one thing that can happen to an
// anchor; ingest_test.py says what is expected.
namespace demo {

struct Pair {
  int first;
  int second = 7;
  int third = 0;
};

template <typename T> T twice(T value) { return value + value; }

int sum(const int *values, int count) {
  if (count < 0) // the body changed, the loop did not
    return 0;
  int total = 0;
  for (int i = 0; i < count; ++i)
    total += values[i];
  return total;
}

int count_twice(int n) {
  int result = 0;
  do // in front of the others
    ++n;
  while (n < 0);
  while (n > 0)
    --n, ++result;
  while (result > 200) // was 100
    --result;
  return result;
}

int copies(int n) {
  for (int i = 0; i < 3; ++i) // a copy of the loop below
    ++n;
  for (int i = 0; i < 3; ++i)
    ++n;
  return n;
}

int untouched(int   x) { // only comments and spaces differ
  Pair pair{x, 1};

  return twice(pair.first) + pair.second;
}

int other_name(int x) { return x - 1; }

} // namespace demo
