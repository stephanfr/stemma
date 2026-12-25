#include "core.pb.h"
#include "package_writer.h"

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <stdexcept>
#include <string>

namespace fs = std::filesystem;

static void check(bool condition, const char *what) {
  if (!condition) {
    std::fprintf(stderr, "failed: %s\n", what);
    std::exit(1);
  }
}

static std::string contents(const fs::path &path) {
  std::ifstream file(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(file), {}};
}

static long entries(const fs::path &directory) {
  return std::distance(fs::directory_iterator(directory), {});
}

int main() {
  std::string name = (fs::temp_directory_path() / "stemma-XXXXXX").string();
  check(mkdtemp(name.data()) != nullptr, "create a directory");
  const fs::path directory = name;

  stemma::core::v1::Package package;
  package.mutable_header()->set_language("c++");
  stemma::write_package(package, directory / "a.corepkg");
  stemma::write_package(package, directory / "b.corepkg");
  check(contents(directory / "a.corepkg") == contents(directory / "b.corepkg"),
        "equal packages give equal files");
  check(contents(directory / "a.corepkg") == package.SerializeAsString(),
        "the file holds the package");
  check(entries(directory) == 2, "no temporary file is left");

  // The target is a directory with something in it, so the rename fails.
  fs::create_directories(directory / "taken" / "inside");
  bool thrown = false;
  try {
    stemma::write_package(package, directory / "taken");
  } catch (const std::runtime_error &) {
    thrown = true;
  }
  check(thrown, "a failure is reported");
  check(entries(directory) == 3, "a failure leaves no temporary file");
  fs::remove_all(directory);
}
