#include <cstdio>
#include <cstring>
#include <exception>
#include <string>

#include <llvm/Support/JSON.h>
#include <llvm/Support/raw_ostream.h>

#include "ingest.h"

namespace {

constexpr const char *usage =
    "usage: stemma-adapter-cpp describe\n"
    "       stemma-adapter-cpp ingest --config FILE --out FILE "
    "[--listing FILE]\n";

void describe() {
  const llvm::json::Object description{
      {"adapter", stemma::adapter_name},
      {"version", stemma::adapter_version},
      {"language", "c++"},
      {"compiler", "clang " STEMMA_CLANG_VERSION},
      {"core_format", 0},
      {"commands", llvm::json::Array{"describe", "ingest"}},
      // Filled in when functions are translated to Core.
      {"checks", llvm::json::Array{}},
      {"features", llvm::json::Array{"symbols", "types", "listing"}},
  };
  llvm::outs() << llvm::formatv("{0:2}", llvm::json::Value(
                                             llvm::json::Object(description)))
               << "\n";
}

int run(int count, char **arguments) {
  const std::string command = count > 1 ? arguments[1] : "";
  if (command == "describe" && count == 2) {
    describe();
    return 0;
  }
  std::optional<std::filesystem::path> config, out, listing;
  bool understood = command == "ingest" && count % 2 == 0;
  for (int i = 2; understood && i < count; i += 2) {
    const std::string option = arguments[i];
    auto *target = option == "--config"    ? &config
                   : option == "--out"     ? &out
                   : option == "--listing" ? &listing
                                           : nullptr;
    understood = target && !*target;
    if (understood)
      *target = arguments[i + 1];
  }
  if (!understood || !config || !out) {
    std::fputs(usage, stderr);
    return 1;
  }
  stemma::ingest(*config, *out, listing);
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
