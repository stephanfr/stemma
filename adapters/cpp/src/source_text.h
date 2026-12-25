#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

#include "core.pb.h"

#include <clang/Basic/LangOptions.h>
#include <clang/Basic/SourceManager.h>
#include <llvm/Support/SHA256.h>

namespace stemma {

/// A directory whose files belong to the project or to one it includes.
struct Root {
  std::string name;
  std::string path;
  std::string revision;
};

/// Names files the way packages do: relative to the repository, or
/// `@name/...` for files of another one. The first root is the project.
class FileNames {
public:
  FileNames(const clang::SourceManager &sources, const std::vector<Root> &roots)
      : sources(sources), roots(roots) {}

  const std::string &name(clang::FileID file);
  std::string name(llvm::StringRef path) const;
  /// Whether the file is in one of the roots.
  bool known(clang::FileID file);

private:
  const clang::SourceManager &sources;
  const std::vector<Root> &roots;
  std::map<clang::FileID, std::string> names;
};

/// Where a declaration or statement is written, macros resolved to the place
/// they are used. Invalid if it is not in one file.
clang::CharSourceRange written_range(clang::SourceRange range,
                                     const clang::SourceManager &sources,
                                     const clang::LangOptions &language);

core::v1::Location location(clang::CharSourceRange range,
                            const clang::SourceManager &sources,
                            FileNames &files);

/// Hashes source text by its tokens. Comments and white space do not count,
/// except for the line ends that finish a preprocessor directive.
class TokenHash {
public:
  TokenHash(const clang::SourceManager &sources,
            const clang::LangOptions &language)
      : sources(sources), language(language) {}

  void add(clang::CharSourceRange range);
  void add(llvm::StringRef text);
  std::string finish();

private:
  const clang::SourceManager &sources;
  const clang::LangOptions &language;
  llvm::SHA256 hash;
};

} // namespace stemma
