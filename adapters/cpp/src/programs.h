#pragma once

#include <map>
#include <string>
#include <vector>

#include "core.pb.h"
#include "translate.h"

namespace stemma {

/// The programs of all files of a project. A function that a header defines is
/// compiled in several of them.
class Programs {
public:
  /// `source_map` is that of the file.
  void add(TranslatedFunction function,
           const std::vector<core::v0::SourceEntry> &source_map);

  /// Adds the programs to a package that already has all symbols, with
  /// what they refer to. Every function symbol without a program gets a gap.
  void finish(core::v0::Package &package);

private:
  struct Missing {
    std::string reason, explanation;
    uint32_t source;
  };
  struct Entry {
    TranslatedFunction function;
    /// To compare it with the one from another file.
    std::string contents;
  };
  void drop(Entry &entry, const std::string &reason,
            const std::string &explanation, uint32_t source);

  /// In the order they were added.
  std::vector<Entry> entries;
  std::map<std::string, size_t> by_instance;
  std::vector<core::v0::SourceEntry> sources;
  std::map<std::string, uint32_t> source_indexes;
};

} // namespace stemma
