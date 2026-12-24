#pragma once

#include <functional>
#include <string>
#include <vector>

#include <clang/AST/ASTContext.h>
#include <clang/CodeGen/ModuleBuilder.h>
#include <llvm/IR/Module.h>

namespace stemma {

struct CompileCommand {
  std::string directory;
  std::string file;
  std::vector<std::string> arguments;
};

/// Adds the checks that Clang can insert for undefined behavior. Each ends in
/// a trap of its own, so that it keeps its source location.
///
/// `function` and `vptr` are left out: they concern calls through pointers,
/// which are not translated, and need a run-time library.
inline const std::vector<std::string> safety_flags = {
    "-fsanitize=undefined", "-fno-sanitize=function,vptr",
    "-fsanitize-trap=undefined", "-fno-sanitize-merge"};

using Reading = std::function<void(clang::ASTContext &, clang::CodeGenerator &,
                                   llvm::Module &)>;

/// Compiles one file to IR without any LLVM pass, and hands over the syntax
/// tree and the IR. Returns the compiler's errors, or an empty string.
/// Several threads may do this at once.
std::string compile(const CompileCommand &command,
                    const std::vector<std::string> &more_flags,
                    const Reading &read);

} // namespace stemma
