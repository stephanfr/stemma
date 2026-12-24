#pragma once

#include <filesystem>
#include <string>

namespace stemma {

/// Runs one compiled function on the arguments that standard input gives, one
/// set per line, as unsigned decimals or `true` and `false`. Prints one JSON
/// object per line:
///
///     {"returned": "42"}
///     {"trapped": ["cpp.signed-overflow"]}       one of these checks failed
///     {"returned": "42", "optimized": "7"}       the optimizer changed it
///
/// The function runs as the target's machine code, under QEMU if need be, once
/// with checks and once optimized without them.
void run_program(const std::filesystem::path &config,
                 const std::string &instance);

} // namespace stemma
