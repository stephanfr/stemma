#include "arguments.h"

#include <llvm/ADT/StringExtras.h>

namespace stemma {

namespace {

constexpr uint64_t largest = 1 << 19;

/// Takes the digits in front.
std::optional<uint64_t> number(llvm::StringRef &text) {
  uint64_t value = 0;
  if (text.empty() || !llvm::isDigit(text.front()) ||
      text.consumeInteger(10, value))
    return std::nullopt;
  return value;
}

} // namespace

std::optional<Buffer> read_buffer(llvm::StringRef text) {
  Buffer buffer;
  if (text == "null") {
    buffer.null = true;
    return buffer;
  }
  if (!text.consume_front("["))
    return std::nullopt;
  while (!text.consume_front("]")) {
    if (!buffer.bytes.empty() && !text.consume_front(","))
      return std::nullopt;
    if (text.consume_front("?")) {
      buffer.bytes.emplace_back();
    } else {
      const auto byte = number(text);
      if (!byte || *byte > 255)
        return std::nullopt;
      buffer.bytes.emplace_back(static_cast<uint8_t>(*byte));
    }
  }
  if (text.consume_front("+")) {
    const auto offset = number(text);
    if (!offset || *offset > largest)
      return std::nullopt;
    buffer.offset = *offset;
  }
  if (text.consume_front("@")) {
    const auto address = number(text);
    if (!address || *address > 15)
      return std::nullopt;
    buffer.address = static_cast<unsigned>(*address);
  }
  if (!text.empty() || buffer.bytes.size() > largest)
    return std::nullopt;
  return buffer;
}

std::optional<std::vector<llvm::StringRef>> read_fields(llvm::StringRef text) {
  if (!text.starts_with("{") || !text.ends_with("}"))
    return std::nullopt;
  std::vector<llvm::StringRef> fields;
  size_t start = 0;
  unsigned open = 0;
  bool inside = false;
  const auto end = [&](size_t at) {
    if (at > start)
      fields.push_back(text.slice(start, at));
    start = at + 1;
  };
  for (size_t i = 0; i < text.size(); ++i) {
    if (text[i] == '[' || text[i] == ']') {
      inside = text[i] == '[';
    } else if (inside) {
      continue;
    } else if (text[i] == '{') {
      // Something stands in front of it, or it is a second one.
      if (start != i || (!open && i))
        return std::nullopt;
      ++open;
      start = i + 1;
    } else if (text[i] == '}') {
      end(i);
      if (!open--)
        return std::nullopt;
    } else if (text[i] == ',') {
      end(i);
    }
  }
  return open ? std::nullopt : std::optional(fields);
}

} // namespace stemma
