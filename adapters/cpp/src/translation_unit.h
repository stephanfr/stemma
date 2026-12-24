#pragma once

#include <string>
#include <vector>

#include "core.pb.h"
#include "listing.pb.h"
#include "source_text.h"

namespace stemma {

struct CompileCommand {
  std::string directory;
  std::string file;
  std::vector<std::string> arguments;
};

/// What one translation unit adds to a package.
struct TranslationUnit {
  std::vector<core::v0::Symbol> symbols;
  std::vector<core::v0::TypeDef> types;
  std::vector<core::v0::Gap> gaps;
  /// Lines name their file by index into `files`, from 1.
  std::vector<listing::v0::Function> functions;
  std::vector<std::string> files;

  std::string target;
  bool little_endian = true;
  unsigned pointer_width = 0;

  /// Compiler errors. If there are any, nothing else is filled in.
  std::string errors;
};

/// Compiles one file to IR, without any LLVM pass, and reads the result.
/// Several threads may do this at once.
TranslationUnit read_translation_unit(const CompileCommand &command,
                                      const std::vector<Root> &roots);

} // namespace stemma
