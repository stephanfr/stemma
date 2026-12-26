#pragma once

#include <map>
#include <string>
#include <vector>

#include <clang/Basic/SourceManager.h>
#include <llvm/IR/Function.h>

#include "classes.h"
#include "core.pb.h"
#include "source_text.h"
#include "virtual_calls.h"

namespace stemma {

/// What the syntax tree says about a compiled function, by its mangled name.
struct FunctionInfo {
  std::string instance;
  /// Empty if the function is not in the project.
  std::string symbol;
  /// As a person would write it, such as `mx<long>`.
  std::string name;
  /// A parameter of an enumeration without a fixed underlying type.
  bool has_open_enum = false;
  /// The source turns off some of Clang's checks for it.
  bool unchecked = false;
  /// The result is a class. Clang marks results of functions with C linkage in
  /// no way, so the code alone cannot tell.
  bool returns_class = true;
  /// One for each parameter of the compiled function, or none if they do not
  /// match those in the source.
  struct Parameter {
    std::string name;
    std::optional<SmallClass> small;
    bool in_memory = false;
    /// What a pointer that is not one in the source refers to.
    std::optional<core::v1::Refers> refers = std::nullopt;
    /// Set for a class in registers that is not a small one.
    std::optional<ClassSize> carried = std::nullopt;
  };
  std::vector<Parameter> parameters;
  std::optional<SmallClass> small_result;
  /// A class in registers that is not a small one.
  struct Carried {
    core::v1::Refers refers;
    ClassSize size;
  };
  std::optional<Carried> carried_result;
  /// The loops written in the function, with their symbols.
  struct Loop {
    std::string id;
    core::v1::Location location;
  };
  std::vector<Loop> loops;
  /// Where it is written, for code without debug information.
  core::v1::Location location;
};
struct FunctionInfos : std::map<std::string, FunctionInfo> {
  /// Whether the file is compiled with exceptions. Without them, nothing that
  /// it calls can throw.
  bool exceptions = true;
  VirtualCalls virtual_calls;
};

/// The locations that statements refer to, numbered from 1.
class SourceMap {
public:
  SourceMap(const clang::SourceManager &sources,
            const clang::LangOptions &language, FileNames &files,
            std::vector<core::v1::SourceEntry> &entries)
      : sources(sources), language(language), files(files), entries(entries) {}

  /// The token at a place that debug information names.
  uint32_t add(const llvm::DIFile *file, unsigned line, unsigned column,
               bool synthesized);
  /// The name that a file has in the package.
  std::string name(const llvm::DIFile *file) const;
  /// The nearest place for something the compiler made up.
  uint32_t add(const core::v1::Location &location);

private:
  uint32_t add(core::v1::Location location, bool synthesized);

  const clang::SourceManager &sources;
  const clang::LangOptions &language;
  FileNames &files;
  std::vector<core::v1::SourceEntry> &entries;
  std::map<std::string, uint32_t> known;
};

/// A function's Core, or the reasons there is none.
struct TranslatedFunction {
  FunctionInfo info;
  /// Without blocks if there are gaps.
  core::v1::Program program;
  /// One for each reason. Their locations are indexes into the source map.
  struct Missing {
    std::string reason;
    std::string explanation;
    uint32_t source;
  };
  std::vector<Missing> gaps;
  /// The signatures the function's calls rely on, by instance.
  std::map<std::string, core::v1::Declaration> callees;
  /// The constants whose address it uses, by name.
  std::map<std::string, core::v1::Global> globals;
  /// Made by applying facts, so that it only exists in a release build.
  bool changed = false;
  /// Where things are in the IR, for `stemma facts`. Blocks by name, and calls
  /// by block and statement. All numbers count from 0.
  std::map<std::string, uint32_t> block_numbers;
  std::map<std::pair<std::string, uint32_t>, std::pair<uint32_t, uint32_t>>
      call_numbers;
};

/// Translates one function from IR made with `safety_flags`. C++ leaves cases
/// undefined that Core defines, so every such case becomes an assertion at the
/// operation itself. No value is therefore ever poison, and what has to be
/// tracked is only whether a variable was given a value yet.
///
/// The contract view is translated from IR made without those flags, which is
/// what a release build starts from. It has the same assertions, as far as the
/// IR still shows what can go wrong.
TranslatedFunction translate(const llvm::Function &function,
                             const FunctionInfos &infos, SourceMap &sources,
                             core::v1::View view = core::v1::VIEW_SAFETY);

} // namespace stemma
