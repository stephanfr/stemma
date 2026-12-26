#include "virtual_calls.h"

#include <optional>
#include <set>

#include <clang/AST/ASTContext.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/Mangle.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/AST/VTableBuilder.h>
#include <clang/Basic/SourceManager.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Instructions.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/Path.h>
#include <llvm/Transforms/Utils/Local.h>

namespace stemma {

namespace {

std::string place(llvm::StringRef directory, llvm::StringRef file,
                  unsigned line, unsigned column) {
  llvm::SmallString<256> path(file);
  if (!llvm::sys::path::is_absolute(path)) {
    path = directory;
    llvm::sys::path::append(path, file);
  }
  llvm::sys::path::remove_dots(path, true);
  return (path + ":" + llvm::Twine(line) + ":" + llvm::Twine(column)).str();
}

class Finder : public clang::RecursiveASTVisitor<Finder> {
public:
  explicit Finder(clang::ASTContext &context) : context(context) {}

  // The same code can call another function in each instantiation.
  bool shouldVisitTemplateInstantiations() const { return true; }
  bool shouldVisitImplicitCode() const { return true; }

  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *call) {
    const clang::CXXMethodDecl *method = call->getMethodDecl();
    if (!method || !method->isVirtual())
      return true;
    const clang::SourceManager &sources = context.getSourceManager();
    const clang::PresumedLoc at = sources.getPresumedLoc(call->getExprLoc());
    if (at.isInvalid())
      return true;
    llvm::SmallString<256> directory;
    if (!llvm::sys::path::is_absolute(at.getFilename()))
      if (const auto found = sources.getFileManager()
                                 .getVirtualFileSystem()
                                 .getCurrentWorkingDirectory())
        directory = *found;
    all[place(directory, at.getFilename(), at.getLine(), at.getColumn())]
        .insert(method->getCanonicalDecl());
    return true;
  }

  std::map<std::string, std::set<const clang::CXXMethodDecl *>> all;

private:
  clang::ASTContext &context;
};

/// The place in a table of virtual functions that a pointer was read from. All
/// that was read for it is there for the call only.
std::optional<uint64_t> slot_of(const llvm::Value &callee,
                                const llvm::DataLayout &layout) {
  const auto *function = llvm::dyn_cast<llvm::LoadInst>(&callee);
  if (!function || !function->isSimple() || !function->hasOneUse())
    return std::nullopt;
  llvm::APInt offset(64, 0);
  const auto *table = llvm::dyn_cast<llvm::LoadInst>(
      function->getPointerOperand()->stripAndAccumulateInBoundsConstantOffsets(
          layout, offset));
  if (!table || !table->isSimple() || !table->hasOneUse() ||
      offset.isNegative() || offset.urem(8))
    return std::nullopt;
  return offset.udiv(8).getZExtValue();
}

} // namespace

VirtualCalls
find_virtual_calls(clang::ASTContext &context,
                   std::map<std::string, const clang::CXXMethodDecl *> &named) {
  VirtualCalls calls;
  auto *tables =
      llvm::dyn_cast<clang::ItaniumVTableContext>(context.getVTableContext());
  if (!tables)
    return calls;
  Finder finder(context);
  finder.TraverseDecl(context.getTranslationUnitDecl());
  const std::unique_ptr<clang::MangleContext> mangler(
      context.createMangleContext());
  for (const auto &[at, methods] : finder.all) {
    const clang::CXXMethodDecl *method = *methods.begin();
    if (methods.size() != 1 || !method->isPureVirtual() || method->hasBody() ||
        llvm::isa<clang::CXXDestructorDecl>(method) ||
        method->getParent()->isDependentType())
      continue;
    std::string mangled;
    llvm::raw_string_ostream stream(mangled);
    mangler->mangleName(clang::GlobalDecl(method), stream);
    calls[at] = {mangled, tables->getMethodVTableIndex(method)};
    named[mangled] = method;
  }
  return calls;
}

std::vector<std::pair<llvm::CallBase *, std::string>>
match_virtual_calls(llvm::Module &module, const VirtualCalls &calls) {
  std::vector<std::pair<llvm::CallBase *, std::string>> found;
  if (calls.empty())
    return found;
  for (llvm::Function &f : module)
    for (llvm::BasicBlock &block : f)
      for (llvm::Instruction &i : block) {
        auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
        const llvm::DILocation *at =
            call && call->isIndirectCall() ? i.getDebugLoc().get() : nullptr;
        if (!at)
          continue;
        const auto known =
            calls.find(place(at->getDirectory(), at->getFilename(),
                             at->getLine(), at->getColumn()));
        if (known != calls.end() &&
            slot_of(*call->getCalledOperand(), module.getDataLayout()) ==
                known->second.slot)
          found.emplace_back(call, known->second.mangled);
      }
  return found;
}

llvm::Function *declared_by(const llvm::CallBase &call, const std::string &name,
                            llvm::Module *module) {
  llvm::Function *made = llvm::Function::Create(
      call.getFunctionType(), llvm::GlobalValue::ExternalLinkage, name, module);
  made->setAttributes(call.getAttributes());
  return made;
}

std::vector<llvm::Function *> name_virtual_calls(llvm::Module &module,
                                                 const VirtualCalls &calls) {
  std::vector<llvm::Function *> made;
  for (const auto &[call, name] : match_virtual_calls(module, calls)) {
    llvm::Function *callee = module.getFunction(name);
    if (!callee) {
      callee = declared_by(*call, name, &module);
      made.push_back(callee);
    }
    if (callee->getFunctionType() != call->getFunctionType())
      continue;
    llvm::Value *read = call->getCalledOperand();
    call->setCalledFunction(callee);
    llvm::RecursivelyDeleteTriviallyDeadInstructions(read);
  }
  return made;
}

} // namespace stemma
