#pragma once

#include <filesystem>
#include <optional>

namespace stemma {

/// The configuration, or the project itself, cannot be used.
struct BadInput : std::runtime_error {
  using std::runtime_error::runtime_error;
};

inline constexpr const char *adapter_name = "stemma-adapter-cpp";
inline constexpr const char *adapter_version = "0.1.0";

/// Compiles the files a configuration names and writes one package, and a
/// listing if asked. The same input gives the same files, whatever the
/// directory, the time or the number of threads.
void ingest(const std::filesystem::path &config,
            const std::filesystem::path &package,
            const std::optional<std::filesystem::path> &listing);

} // namespace stemma
