#pragma once

#include <filesystem>

#include <google/protobuf/message_lite.h>

namespace stemma {

/// Writes a package or listing so that equal contents give equal files. The
/// file appears under its name only when it is complete: a crash leaves no
/// partial package behind. Throws std::runtime_error if it cannot be written.
void write_package(const google::protobuf::MessageLite &package,
                   const std::filesystem::path &path);

} // namespace stemma
