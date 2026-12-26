#include "programs.h"

#include <set>

#include <llvm/ADT/STLExtras.h>

#include "checks.h"

namespace stemma {

namespace ir = core::v1;

namespace {

template <typename Change>
void change_sources(TranslatedFunction &function, const Change &change) {
  for (auto &gap : function.gaps)
    change(gap.source);
  for (ir::Block &block : *function.program.mutable_blocks()) {
    for (ir::Statement &s : *block.mutable_statements()) {
      uint32_t source = s.source();
      change(source);
      s.set_source(source);
    }
    uint32_t source = block.ending().source();
    change(source);
    block.mutable_ending()->set_source(source);
  }
}

/// Everything that two files must agree on.
std::string contents(const TranslatedFunction &f) {
  std::string all = f.program.SerializeAsString();
  for (const auto &[name, global] : f.globals)
    all += global.SerializeAsString();
  for (const auto &gap : f.gaps)
    all += "\n" + gap.reason + "\n" + gap.explanation + "\n" +
           std::to_string(gap.source);
  return all;
}

} // namespace

void Programs::add(TranslatedFunction function,
                   const std::vector<ir::SourceEntry> &source_map) {
  change_sources(function, [&](uint32_t &source) {
    const ir::SourceEntry &entry = source_map.at(source - 1);
    const auto [known, added] = source_indexes.try_emplace(
        entry.SerializeAsString(), static_cast<uint32_t>(sources.size() + 1));
    if (added)
      sources.push_back(entry);
    source = known->second;
  });
  std::string all = contents(function);
  const auto [known, added] = by_instance.try_emplace(
      {function.info.instance, function.program.view()}, entries.size());
  if (added) {
    entries.push_back({std::move(function), false, std::move(all)});
    return;
  }
  // The linker keeps one of them, and cannot tell which was meant.
  Entry &first = entries[known->second];
  if (first.contents == all)
    return;
  first.disputed = true;
  if (!first.function.program.blocks().empty())
    drop(first, "cpp.unsupported",
         "two files compile it differently, although it is one function",
         first.function.program.blocks(0).ending().source());
}

void Programs::drop(Entry &entry, const std::string &reason,
                    const std::string &explanation, uint32_t source) {
  entry.function.gaps.push_back({reason, explanation, source});
  entry.function.program.clear_blocks();
}

void Programs::finish(ir::Package &package) {
  for (const CheckInfo &check : checks) {
    ir::Check &added = *package.add_checks();
    added.set_id(check.id);
    added.set_description(check.description);
  }

  std::map<std::string, const ir::Symbol *> symbols;
  for (const ir::Symbol &symbol : package.symbols())
    if (symbol.kind() == ir::SYMBOL_KIND_FUNCTION)
      symbols.emplace(symbol.id(), &symbol);

  // Constants are named across files too.
  std::map<std::string, ir::Global> globals;
  for (Entry &entry : entries)
    for (const auto &[name, global] : entry.function.globals) {
      const auto [known, added] = globals.try_emplace(name, global);
      if (!added && !entry.function.program.blocks().empty() &&
          known->second.SerializeAsString() != global.SerializeAsString())
        drop(entry, "cpp.unsupported",
             "it uses the constant `" + name +
                 "`, which another file defines differently",
             entry.function.program.blocks(0).ending().source());
    }

  // Calls across files. Every callee needs a program, or a symbol that says
  // why it has none, and caller and callee must agree about its type.
  for (Entry &entry : entries) {
    for (const auto &[instance, wanted] : entry.function.callees) {
      if (entry.function.program.blocks().empty())
        break;
      uint32_t source = 0;
      for (const ir::Block &block : entry.function.program.blocks())
        for (const ir::Statement &s : block.statements())
          if (s.has_call() && s.call().direct() == instance && !source)
            source = s.source();
      const auto found =
          by_instance.find({instance, entry.function.program.view()});
      if (found == by_instance.end()) {
        if (!symbols.contains(wanted.symbol()))
          drop(entry, "cpp.undefined-callee",
               "it calls `" + instance + "`, which the project does not define",
               source);
        continue;
      }
      const TranslatedFunction &callee = entries[found->second].function;
      if (callee.program.params_size() == 0 && !callee.program.has_returns())
        continue; // not even its type could be translated
      ir::Declaration actual;
      for (const ir::Variable &param : callee.program.params())
        *actual.add_params() = param.type();
      *actual.mutable_returns() = callee.program.returns();
      ir::Declaration expected = wanted;
      expected.clear_instance();
      expected.clear_symbol();
      expected.clear_raises();
      const bool may_raise = !callee.program.raises().empty() &&
                             entry.function.program.raises().empty();
      if (expected.SerializeAsString() != actual.SerializeAsString() ||
          callee.info.symbol != wanted.symbol() || may_raise)
        drop(entry, "cpp.unsupported",
             "it calls `" + instance +
                 "`, which another file defines with another type",
             source);
    }
  }

  // A gap is about a function, whatever the view. The program with checks says
  // more about it, so one without never stands alone.
  std::set<std::string> with_checks, released;
  for (const Entry &entry : entries)
    if (!entry.function.program.blocks().empty())
      (entry.function.program.view() == ir::VIEW_SAFETY ? with_checks
                                                        : released)
          .insert(entry.function.info.instance);
  const bool any_release = llvm::any_of(entries, [](const Entry &entry) {
    return entry.function.program.view() == ir::VIEW_CONTRACT;
  });
  if (any_release)
    release_left_out = llvm::count_if(with_checks, [&](const auto &instance) {
      return !released.contains(instance);
    });
  std::erase_if(entries, [&](const Entry &entry) {
    const TranslatedFunction &f = entry.function;
    return !f.changed && f.program.view() == ir::VIEW_CONTRACT &&
           (f.program.blocks().empty() ||
            !with_checks.contains(f.info.instance));
  });

  // A function that could not be translated still has a type, and what it is
  // given is known. A contract can say the rest.
  const auto typed = [](const Entry &entry) {
    const TranslatedFunction &f = entry.function;
    return f.program.blocks().empty() && !entry.disputed && !f.gaps.empty() &&
           f.program.view() == ir::VIEW_SAFETY && f.program.has_returns();
  };
  std::map<std::string, ir::Global> used;
  std::set<std::string> covered, declared;
  for (Entry &entry : entries)
    if (!entry.function.program.blocks().empty() ||
        (typed(entry) && symbols.contains(entry.function.info.symbol))) {
      declared.insert(entry.function.info.instance);
      covered.insert(entry.function.info.symbol);
    }
  for (Entry &entry : entries) {
    TranslatedFunction &f = entry.function;
    if (!f.program.blocks().empty()) {
      for (auto &[instance, declaration] : f.callees)
        if (declared.insert(instance).second)
          *package.add_declarations() = declaration;
      used.merge(f.globals);
      *package.add_programs() = std::move(f.program);
      continue;
    }
    if (!symbols.contains(f.info.symbol))
      continue; // its definition is outside the project
    covered.insert(f.info.symbol);
    const bool has_type = typed(entry);
    ir::Block body;
    body.set_name("entry");
    for (const auto &missing : f.gaps) {
      ir::Gap &gap = *package.add_gaps();
      gap.set_reason(missing.reason);
      gap.set_explanation(f.info.name + ": " + missing.explanation);
      *gap.mutable_location() = sources.at(missing.source - 1).location();
      gap.set_symbol(f.info.symbol);
      if (!has_type)
        continue;
      gap.set_instance(f.info.instance);
      ir::Statement &s = *body.add_statements();
      s.set_gap(static_cast<uint32_t>(package.gaps_size()));
      s.set_source(missing.source);
    }
    if (has_type) {
      body.mutable_ending()->set_source(f.gaps.front().source);
      body.mutable_ending()->set_unreachable("cpp.unreachable");
      f.program.clear_locals();
      *f.program.add_blocks() = std::move(body);
      *package.add_programs() = std::move(f.program);
    }
  }
  for (auto &[name, global] : used)
    *package.add_globals() = std::move(global);
  for (const auto &symbol : package.symbols())
    if (symbols.contains(symbol.id()) && !covered.contains(symbol.id())) {
      ir::Gap &gap = *package.add_gaps();
      gap.set_reason("cpp.not-compiled");
      gap.set_explanation("No file of the project needs code for it");
      *gap.mutable_location() = symbol.location();
      gap.set_symbol(symbol.id());
    }
  for (ir::SourceEntry &entry : sources)
    *package.add_source_map() = std::move(entry);
}

} // namespace stemma
