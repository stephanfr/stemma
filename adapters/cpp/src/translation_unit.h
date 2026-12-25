#pragma once

#include <string>
#include <vector>

#include "compile.h"
#include "core.pb.h"
#include "facts.pb.h"
#include "listing.pb.h"
#include "source_text.h"
#include "translate.h"

namespace stemma {

/// What one translation unit adds to a package.
struct TranslationUnit {
  std::vector<core::v1::Symbol> symbols;
  std::vector<core::v1::TypeDef> types;
  /// Statements and gaps give their place by index into `source_map`, from 1.
  std::vector<TranslatedFunction> translated;
  std::vector<core::v1::SourceEntry> source_map;
  /// Lines name their file by index into `files`, from 1.
  std::vector<listing::v0::Function> functions;
  std::vector<std::string> files;

  /// The facts that were asked for, with what this file fills in.
  facts::v1::Facts facts;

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
/// if asked, which takes a second compilation, with checks inserted. `release`
/// adds programs for the code without them, each with a hash of that code. The
/// changes that `facts` asks for are made there, and what comes out is
/// translated as well: copies under their own name, and changed callers under
/// the name of the function with `.stemma` after it.
TranslationUnit read_translation_unit(const CompileCommand &command,
                                      const std::vector<Root> &roots,
                                      bool translated, bool release,
                                      const facts::v1::Facts &facts);

} // namespace stemma
