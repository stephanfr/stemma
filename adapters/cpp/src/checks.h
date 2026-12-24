#pragma once

#include <optional>
#include <string>
#include <vector>

namespace stemma {

struct CheckInfo {
  const char *id;
  const char *description;
  /// Whether a build with `safety_flags` traps when the check fails.
  bool traps;
};

inline constexpr CheckInfo checks[] = {
    {"cpp.signed-overflow", "A signed calculation fits its type", true},
    {"cpp.division-by-zero", "The divisor is not zero", true},
    {"cpp.shift-range",
     "A shift is by at least 0 and less than the width, and before C++20 "
     "loses no bits of a signed value",
     true},
    {"cpp.missing-return", "A function with a result returns one", true},
    {"cpp.unreachable", "Code marked as unreachable is never reached", true},
    {"cpp.invalid-value", "A bool or enumeration holds one of its values",
     true},
    {"cpp.assumption",
     "A condition the code tells the compiler to assume holds", true},
    {"cpp.uninitialized-read", "A variable has a value when it is read", false},
};

struct GapInfo {
  const char *reason;
  const char *description;
};

inline constexpr GapInfo gap_reasons[] = {
    {"cpp.not-compiled", "No code was made for the function"},
    {"cpp.loop", "Loops"},
    {"cpp.memory", "Pointers, references, arrays and classes in memory"},
    {"cpp.class-value", "Classes passed or returned by value"},
    {"cpp.floating-point", "Floating-point numbers"},
    {"cpp.atomic", "Atomic operations"},
    {"cpp.exception", "Throwing and catching"},
    {"cpp.inline-asm", "Inline assembly"},
    {"cpp.indirect-call", "Calls through pointers, and virtual calls"},
    {"cpp.undefined-callee", "Calls of functions the project does not define"},
    {"cpp.enum-range",
     "Parameters of enumerations without a fixed type, whose values the "
     "caller must keep in range"},
    {"cpp.unsupported", "Other code this version cannot translate"},
};

/// The checks that a trap of Clang's can stand for, by the number in it. Empty
/// if the translation does not know the number.
///
/// Clang's list of numbers is not in its installed headers. These were read off
/// the code it generates, and `tests/cpp/corpus` has a case for each.
inline std::vector<std::string> checks_of_trap(uint64_t number) {
  switch (number) {
  case 0:  // addition
  case 12: // multiplication
  case 13: // negation
  case 21: // subtraction
    return {"cpp.signed-overflow"};
  case 1:
    return {"cpp.unreachable"};
  case 3:
    return {"cpp.division-by-zero", "cpp.signed-overflow"};
  case 8:
    return {"cpp.assumption"};
  case 10:
    return {"cpp.invalid-value"};
  case 11:
    return {"cpp.missing-return"};
  case 20:
    return {"cpp.shift-range"};
  default:
    return {};
  }
}

} // namespace stemma
