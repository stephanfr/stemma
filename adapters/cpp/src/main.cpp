#include <cstdio>
#include <exception>
#include <map>
#include <set>
#include <string>

#include <llvm/Support/JSON.h>
#include <llvm/Support/raw_ostream.h>

#include "checks.h"
#include "ingest.h"
#include "replay.h"
#include "run.h"

namespace {

constexpr const char *usage =
    "usage: stemma-adapter-cpp describe\n"
    "       stemma-adapter-cpp ingest --config FILE --out FILE "
    "[--listing FILE] [--facts FILE --facts-out FILE]\n"
    "       stemma-adapter-cpp run --config FILE --program ID < ARGUMENTS\n"
    "       stemma-adapter-cpp replay --config FILE --counterexample FILE "
    "--out FILE\n";

void describe() {
  llvm::json::Array checks, gaps;
  for (const stemma::CheckInfo &check : stemma::checks)
    checks.push_back(llvm::json::Object{{"id", check.id},
                                        {"description", check.description},
                                        {"traps", check.traps}});
  for (const stemma::GapInfo &gap : stemma::gap_reasons)
    gaps.push_back(llvm::json::Object{{"reason", gap.reason},
                                      {"description", gap.description}});
  const llvm::json::Value description = llvm::json::Object{
      {"adapter", stemma::adapter_name},
      {"version", stemma::adapter_version},
      {"language", "c++"},
      {"compiler", "clang " STEMMA_CLANG_VERSION},
      {"core_format", 0},
      {"commands", llvm::json::Array{"describe", "ingest", "run", "replay"}},
      {"checks", std::move(checks)},
      {"gaps", std::move(gaps)},
      {"test_extension", "cpp"},
      {"features",
       llvm::json::Array{"symbols", "types", "listing", "programs"}},
  };
  llvm::outs() << llvm::formatv("{0:2}", description) << "\n";
}

int run(int count, char **arguments) {
  const std::string command = count > 1 ? arguments[1] : "";
  if (command == "describe" && count == 2) {
    describe();
    return 0;
  }
  std::map<std::string, std::string> options;
  bool understood = count % 2 == 0;
  for (int i = 2; understood && i < count; i += 2)
    understood = options.emplace(arguments[i], arguments[i + 1]).second;
  const auto given = [&](const std::set<std::string> &needed,
                         const std::set<std::string> &optional = {}) {
    std::set<std::string> found;
    for (const auto &[option, value] : options)
      if (!optional.contains(option))
        found.insert(option);
    return understood && found == needed;
  };

  if (command == "ingest" &&
      given({"--config", "--out"}, {"--listing", "--facts", "--facts-out"}) &&
      options.contains("--facts") == options.contains("--facts-out")) {
    std::optional<std::filesystem::path> listing;
    if (const auto found = options.find("--listing"); found != options.end())
      listing = found->second;
    std::optional<stemma::FactsFiles> facts;
    if (options.contains("--facts"))
      facts = {options["--facts"], options["--facts-out"]};
    stemma::ingest(options["--config"], options["--out"], listing, facts);
  } else if (command == "run" && given({"--config", "--program"})) {
    stemma::run_program(options["--config"], options["--program"]);
  } else if (command == "replay" &&
             given({"--config", "--counterexample", "--out"})) {
    stemma::replay(options["--config"], options["--counterexample"],
                   options["--out"]);
  } else {
    std::fputs(usage, stderr);
    return 1;
  }
  return 0;
}

} // namespace

int main(int count, char **arguments) {
  try {
    return run(count, arguments);
  } catch (const stemma::BadInput &error) {
    std::fprintf(stderr, "stemma-adapter-cpp: %s\n", error.what());
    return 1;
  } catch (const std::exception &error) {
    std::fprintf(stderr, "stemma-adapter-cpp: %s\n", error.what());
    return 2;
  }
}
