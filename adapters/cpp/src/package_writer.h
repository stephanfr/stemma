#pragma once

#include <filesystem>

#include "core.pb.h"

namespace stemma {

/// Writes a Core package so that equal packages give equal files. The file
/// appears under its name only when it is complete: a crash leaves no partial
/// package behind. Throws std::runtime_error if it cannot be written.
void write_package(const core::v0::Package &package,
                   const std::filesystem::path &path);

} // namespace stemma
