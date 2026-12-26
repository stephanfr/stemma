#pragma once

#include <cstdint>
#include <optional>
#include <vector>

#include <llvm/ADT/StringRef.h>

namespace stemma {

/// What a pointer that is given to a function points to. In `run` and `replay`
/// it is written as the bytes, `[1,2,?]`, where `?` has no value. `+4` behind
/// that moves the pointer, and `@3` puts the first byte at an address that
/// leaves the remainder 3 when divided by 16. `null` points to nothing.
struct Buffer {
  bool null = false;
  std::vector<std::optional<uint8_t>> bytes;
  uint64_t offset = 0;
  unsigned address = 0;
};

/// Nothing if the text means no buffer, or a pointer far outside of its bytes.
std::optional<Buffer> read_buffer(llvm::StringRef text);

/// The parts of `{1,[2,3],{4,5}}`, or nothing if the braces are wrong. Those of
/// braces inside follow in their place: 1, [2,3], 4 and 5.
std::optional<std::vector<llvm::StringRef>> read_fields(llvm::StringRef text);

} // namespace stemma
