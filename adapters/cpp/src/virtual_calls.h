#pragma once

#include <map>
#include <string>
#include <vector>

#include <clang/AST/DeclCXX.h>
#include <llvm/IR/InstrTypes.h>
#include <llvm/IR/Module.h>

namespace stemma {

/// A virtual function without a body of its own, as calls name it.
struct VirtualFunction {
  std::string mangled;
  /// Its place in the table of virtual functions.
  uint64_t slot;
};

/// The calls in a file that go through a table of virtual functions, by the
/// place in the source that debug information gives them.
using VirtualCalls = std::map<std::string, VirtualFunction>;

/// Finds those that name one function without a body, together with its
/// declaration. A place where two different functions are called, as in a
/// template, is left out.
VirtualCalls
find_virtual_calls(clang::ASTContext &context,
                   std::map<std::string, const clang::CXXMethodDecl *> &named);

/// The calls in compiled code that the syntax tree says are of such a function,
/// with its mangled name. The code has to agree about the place in the table.
std::vector<std::pair<llvm::CallBase *, std::string>>
match_virtual_calls(llvm::Module &module, const VirtualCalls &calls);

/// A function as such a call sees it, with nothing in it.
llvm::Function *declared_by(const llvm::CallBase &call, const std::string &name,
                            llvm::Module *module);

/// Turns the calls into calls of functions that are only declared, and returns
/// those.
std::vector<llvm::Function *> name_virtual_calls(llvm::Module &module,
                                                 const VirtualCalls &calls);

} // namespace stemma
