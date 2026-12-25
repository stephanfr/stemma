// The Clang plugin that applies a facts file, before any optimization:
//
//   clang++ -O2 -fplugin=stemma-facts.so -fpass-plugin=stemma-facts.so
//           -mllvm -stemma-facts=FILE [-mllvm -stemma-report=DIR]
//           [-mllvm -stemma-audit]
//
// Loaded twice, since Clang reads options before it loads pass plugins.

#include <fstream>

#include <llvm/ADT/StringExtras.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>
#include <llvm/Support/CommandLine.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/Path.h>
#include <llvm/Support/SHA256.h>
#include <llvm/Support/raw_ostream.h>

#include "apply.h"

namespace {

llvm::cl::opt<std::string> facts_file("stemma-facts",
                                      llvm::cl::desc("A facts file to apply"));
llvm::cl::opt<std::string>
    report_directory("stemma-report",
                     llvm::cl::desc("Where to say what was applied"));
llvm::cl::opt<bool>
    audit("stemma-audit",
          llvm::cl::desc("Keep each check that would go, and trap"));

[[noreturn]] void fail(const llvm::Twine &message) {
  llvm::report_fatal_error("stemma: " + message, /*gen_crash_diag=*/false);
}

/// What was done to one file, for `stemma facts report`.
void report(const llvm::Module &module, const stemma::facts::v1::Facts &facts,
            llvm::StringRef hash, const stemma::Applied &applied) {
  llvm::json::Array callers, copies, skipped;
  for (const int n : applied.callers)
    callers.push_back(std::to_string(n));
  for (const int n : applied.copies)
    copies.push_back(std::to_string(n));
  for (const auto &skip : applied.skipped)
    skipped.push_back(llvm::json::Object{
        {"function", facts.code(facts.callers(skip.caller).code() - 1).name()},
        {"reason", skip.reason}});
  const llvm::json::Value all = llvm::json::Object{
      {"file", module.getSourceFileName()}, {"facts", hash},
      {"audit", audit.getValue()},          {"callers", std::move(callers)},
      {"copies", std::move(copies)},        {"skipped", std::move(skipped)}};
  if (const auto error = llvm::sys::fs::create_directories(report_directory))
    fail(report_directory + ": " + error.message());
  const auto name = llvm::SHA256::hash(
      llvm::arrayRefFromStringRef(module.getSourceFileName()));
  llvm::SmallString<256> path(report_directory);
  llvm::sys::path::append(
      path, llvm::toHex(llvm::ArrayRef(name).take_front(8), true) + ".json");
  std::error_code error;
  llvm::raw_fd_ostream out(path, error);
  out << llvm::formatv("{0:2}", all) << "\n";
  out.close();
  if (error || out.has_error())
    fail(path + ": cannot be written");
}

struct ApplyFacts : llvm::PassInfoMixin<ApplyFacts> {
  llvm::PreservedAnalyses run(llvm::Module &module,
                              llvm::ModuleAnalysisManager &) {
    std::ifstream file(facts_file, std::ios::binary);
    const std::string content((std::istreambuf_iterator<char>(file)), {});
    stemma::facts::v1::Facts facts;
    // A build that asks for facts and gets none should not go unnoticed.
    if (!file || !facts.ParseFromString(content) || facts.format_version() != 1)
      fail(facts_file + ": not a facts file of version 1");
    const auto applied = stemma::apply(
        module, facts, audit ? stemma::Mode::Audit : stemma::Mode::Build);
    if (!report_directory.empty())
      report(
          module, facts,
          llvm::toHex(llvm::SHA256::hash(llvm::arrayRefFromStringRef(content)),
                      true),
          applied);
    return applied.callers.empty() ? llvm::PreservedAnalyses::all()
                                   : llvm::PreservedAnalyses::none();
  }
  static bool isRequired() { return true; }
};

} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK
    LLVM_ATTRIBUTE_VISIBILITY_DEFAULT llvm::PassPluginLibraryInfo
    llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "stemma-facts", "0.1.0",
          [](llvm::PassBuilder &builder) {
            builder.registerPipelineStartEPCallback(
                [](llvm::ModulePassManager &passes, llvm::OptimizationLevel) {
                  if (!facts_file.empty())
                    passes.addPass(ApplyFacts());
                });
          }};
}
