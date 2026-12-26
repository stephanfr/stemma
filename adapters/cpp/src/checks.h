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
    {"cpp.null-pointer", "A pointer that is used is not null", true},
    {"cpp.misaligned", "A pointer that is used is aligned for its type", true},
    {"cpp.array-index", "An index into an array is less than its length", true},
    {"cpp.out-of-bounds",
     "What a pointer is used for lies inside of the object", false},
    {"cpp.lifetime", "What a pointer points to still exists when it is used",
     false},
    {"cpp.pointer-range",
     "A pointer that is moved stays inside of the object or at its end", false},
    {"cpp.overlapping-copy",
     "An object is copied to itself or to a place apart from it", false},
};

struct GapInfo {
  const char *reason;
  const char *description;
};

inline constexpr GapInfo gap_reasons[] = {
    {"cpp.not-compiled", "No code was made for the function"},
    {"cpp.loop", "Loops made with `goto`"},
    {"cpp.memory",
     "Global variables that are not plain constants, volatile memory, and "
     "pointers compared or used as numbers"},
    {"cpp.class-value",
     "Classes passed or returned by value, unless they are small and hold only "
     "integers and pointers"},
    {"cpp.floating-point", "Floating-point numbers"},
    {"cpp.atomic", "Fences and unusual atomic operations"},
    {"cpp.exception", "Throwing and catching"},
    {"cpp.inline-asm", "Inline assembly"},
    {"cpp.indirect-call",
     "Calls through pointers, and of virtual functions that have a body"},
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
  case 18:
    return {"cpp.array-index"};
  case 19:
    return {"cpp.pointer-range"};
  case 20:
    return {"cpp.shift-range"};
  case 22:
    return {"cpp.null-pointer", "cpp.misaligned", "cpp.out-of-bounds"};
  default:
    return {};
  }
}

} // namespace stemma
