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
           const std::vector<core::v1::SourceEntry> &source_map);

  /// Adds the programs to a package that already has all symbols, with
  /// what they refer to. Every function symbol without a program gets a gap.
  void finish(core::v1::Package &package);
  size_t left_out() const { return release_left_out; }

private:
  struct Missing {
    std::string reason, explanation;
    uint32_t source;
  };
  struct Entry {
    TranslatedFunction function;
    /// Two files disagree about it.
    bool disputed = false;
    /// To compare it with the one from another file.
    std::string contents;
  };
  void drop(Entry &entry, const std::string &reason,
            const std::string &explanation, uint32_t source);

  /// In the order they were added.
  std::vector<Entry> entries;
  std::map<std::pair<std::string, core::v1::View>, size_t> by_instance;
  size_t release_left_out = 0;
  std::vector<core::v1::SourceEntry> sources;
  std::map<std::string, uint32_t> source_indexes;
};

} // namespace stemma
