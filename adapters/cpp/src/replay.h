#pragma once

#include <filesystem>

namespace stemma {

/// Turns a counterexample into C++. `counterexample` is
///
///     {"program": ID, "check": ID, "inputs": ["2147483647", "1"]}
///
/// with the inputs in the order of the parameters, written as for `run`. Writes
/// a program to `out` that makes the call, and prints
///
///     {"call": "average(2147483647, 1)", "traps": true}
///
/// where `traps` says whether the program ends with a trap when it is compiled
/// as it says. If no test can be written, prints {"reason": "..."} instead.
void replay(const std::filesystem::path &config,
            const std::filesystem::path &counterexample,
            const std::filesystem::path &out);

} // namespace stemma
