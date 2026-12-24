#include "compile.h"

#include <clang/AST/ASTConsumer.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendActions.h>
#include <clang/Frontend/MultiplexConsumer.h>
#include <clang/Frontend/TextDiagnosticPrinter.h>
#include <clang/Tooling/Tooling.h>
#include <llvm/IR/LLVMContext.h>

namespace stemma {

namespace {

/// Runs after the code generator, on the same syntax tree.
class ReadConsumer : public clang::ASTConsumer {
public:
  ReadConsumer(clang::CodeGenerator &generator, const Reading &read)
      : generator(generator), read(read) {}

  void HandleTranslationUnit(clang::ASTContext &context) override {
    if (context.getDiagnostics().hasErrorOccurred())
      return;
    if (llvm::Module *module = generator.GetModule())
      read(context, generator, *module);
  }

private:
  clang::CodeGenerator &generator;
  const Reading &read;
};

class ReadAction : public clang::ASTFrontendAction {
public:
  ReadAction(llvm::LLVMContext &llvm, const Reading &read)
      : llvm(llvm), read(read) {}

  std::unique_ptr<clang::ASTConsumer>
  CreateASTConsumer(clang::CompilerInstance &compiler,
                    llvm::StringRef file) override {
    std::unique_ptr<clang::CodeGenerator> generator =
        clang::CreateLLVMCodeGen(compiler, file, llvm);
    auto reader = std::make_unique<ReadConsumer>(*generator, read);
    std::vector<std::unique_ptr<clang::ASTConsumer>> both;
    both.push_back(std::move(generator));
    both.push_back(std::move(reader));
    return std::make_unique<clang::MultiplexConsumer>(std::move(both));
  }

private:
  llvm::LLVMContext &llvm;
  const Reading &read;
};

} // namespace

std::string compile(const CompileCommand &command,
                    const std::vector<std::string> &more_flags,
                    const Reading &read) {
  std::vector<std::string> arguments = command.arguments;
  // Values keep their source names, which changes nothing else.
  arguments.insert(arguments.end(), {"-g", "-fno-discard-value-names", "-w",
                                     "-Xclang", "-disable-llvm-passes"});
  arguments.insert(arguments.end(), more_flags.begin(), more_flags.end());

  llvm::LLVMContext llvm;
  clang::FileSystemOptions directory;
  directory.WorkingDir = command.directory;
  llvm::IntrusiveRefCntPtr<clang::FileManager> files(
      new clang::FileManager(directory));
  clang::tooling::ToolInvocation invocation(
      arguments, std::make_unique<ReadAction>(llvm, read), files.get());

  std::string errors;
  llvm::raw_string_ostream stream(errors);
  clang::DiagnosticOptions options;
  clang::TextDiagnosticPrinter printer(stream, options);
  invocation.setDiagnosticConsumer(&printer);
  if (invocation.run())
    return "";
  return errors.empty() ? "the compiler failed" : errors;
}

} // namespace stemma
