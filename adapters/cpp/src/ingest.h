#pragma once

#include <filesystem>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

#include "compile.h"
#include "source_text.h"

#include <llvm/Support/JSON.h>

namespace stemma {

/// The configuration, or the project itself, cannot be used.
struct BadInput : std::runtime_error {
  using std::runtime_error::runtime_error;
};

inline constexpr const char *adapter_name = "stemma-adapter-cpp";
inline constexpr const char *adapter_version = "0.1.0";

struct Config {
  std::vector<Root> roots;
  std::vector<CompileCommand> commands;
  /// Files to leave out, with a message, if they do not compile.
  std::set<std::string> may_fail;
  /// Leave out the programs, which halves the work.
  bool symbols_only = false;
  /// Add the code that a release build starts from, for `stemma facts`.
  bool release = false;
};

llvm::json::Value read_json(const std::string &path);
Config read_config(const std::string &path);

/// The changes to make to a release build, and where to write them again with
/// what only the compiled code tells.
struct FactsFiles {
  std::filesystem::path in, out;
};

/// Compiles the files a configuration names and writes one package, and a
/// listing if asked. The same input gives the same files, whatever the
/// directory, the time or the number of threads.
void ingest(const std::filesystem::path &config,
            const std::filesystem::path &package,
            const std::optional<std::filesystem::path> &listing,
            const std::optional<FactsFiles> &facts = std::nullopt);

} // namespace stemma
