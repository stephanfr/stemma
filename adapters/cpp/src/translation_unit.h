#pragma once

#include <string>
#include <vector>

#include "compile.h"
#include "core.pb.h"
#include "listing.pb.h"
#include "source_text.h"
#include "translate.h"

namespace stemma {

/// What one translation unit adds to a package.
struct TranslationUnit {
  std::vector<core::v0::Symbol> symbols;
  std::vector<core::v0::TypeDef> types;
  /// Statements and gaps give their place by index into `source_map`, from 1.
  std::vector<TranslatedFunction> translated;
  std::vector<core::v0::SourceEntry> source_map;
  /// Lines name their file by index into `files`, from 1.
  std::vector<listing::v0::Function> functions;
  std::vector<std::string> files;

  std::string target;
  bool little_endian = true;
  unsigned pointer_width = 0;

  /// Compiler errors. If there are any, nothing else is filled in.
  std::string errors;
};

/// The ID of a compiled function. Two files can each have an internal function
/// of one name, so those are told apart by the file.
std::string instance_id(const llvm::Function &function,
                        const std::string &main_file);

/// Compiles one file and reads the result. The functions are translated to Core
/// if asked, which takes a second compilation, with checks inserted.
TranslationUnit read_translation_unit(const CompileCommand &command,
                                      const std::vector<Root> &roots,
                                      bool translated);

} // namespace stemma
