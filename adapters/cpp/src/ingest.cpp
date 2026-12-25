#include "ingest.h"

#include <algorithm>
#include <atomic>
#include <map>
#include <set>
#include <thread>

#include <llvm/Support/JSON.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SHA256.h>
#include <llvm/Support/raw_ostream.h>

#include "checks.h"
#include "package_writer.h"
#include "programs.h"
#include "translation_unit.h"

namespace stemma {

namespace {

std::string read_file(const std::string &path) {
  auto buffer = llvm::MemoryBuffer::getFile(path);
  if (!buffer)
    throw BadInput(path + ": " + buffer.getError().message());
  return (*buffer)->getBuffer().str();
}

} // namespace

llvm::json::Value read_json(const std::string &path) {
  llvm::Expected<llvm::json::Value> value = llvm::json::parse(read_file(path));
  if (!value)
    throw BadInput(path + ": " + llvm::toString(value.takeError()));
  return std::move(*value);
}

Config read_config(const std::string &path) {
  const llvm::json::Value value = read_json(path);
  const llvm::json::Object *object = value.getAsObject();
  const llvm::json::Array *roots = object ? object->getArray("roots") : nullptr;
  const auto commands =
      object ? object->getString("compile_commands") : std::nullopt;
  if (!roots || roots->empty() || !commands)
    throw BadInput(path + ": needs `roots` and `compile_commands`");

  Config config;
  for (const llvm::json::Value &entry : *roots) {
    const llvm::json::Object *root = entry.getAsObject();
    const auto name = root ? root->getString("name") : std::nullopt;
    const auto directory = root ? root->getString("path") : std::nullopt;
    const auto revision = root ? root->getString("revision") : std::nullopt;
    if (!name || !directory || !revision)
      throw BadInput(path + ": a root needs `name`, `path` and `revision`");
    std::error_code error;
    const std::filesystem::path real =
        std::filesystem::canonical(directory->str(), error);
    if (error)
      throw BadInput(directory->str() + ": " + error.message());
    config.roots.push_back({name->str(), real.string(), revision->str()});
  }

  if (const llvm::json::Array *files = object->getArray("may_fail"))
    for (const llvm::json::Value &file : *files)
      config.may_fail.insert(file.getAsString().value_or("").str());

  config.symbols_only = object->getBoolean("symbols_only").value_or(false);
  config.release = object->getBoolean("release").value_or(false);
  if (config.symbols_only && config.release)
    throw BadInput(path + ": `symbols_only` and `release` exclude each other");

  const llvm::json::Value database = read_json(commands->str());
  const llvm::json::Array *entries = database.getAsArray();
  if (!entries || entries->empty())
    throw BadInput(commands->str() + ": has no commands");
  for (const llvm::json::Value &entry : *entries) {
    const llvm::json::Object *item = entry.getAsObject();
    const auto directory = item ? item->getString("directory") : std::nullopt;
    const auto file = item ? item->getString("file") : std::nullopt;
    const llvm::json::Array *arguments =
        item ? item->getArray("arguments") : nullptr;
    if (!directory || !file || !arguments)
      throw BadInput(commands->str() +
                     ": an entry needs `directory`, `file` and `arguments`");
    CompileCommand command{directory->str(), file->str(), {}};
    for (const llvm::json::Value &argument : *arguments)
      command.arguments.push_back(argument.getAsString().value_or("").str());
    config.commands.push_back(std::move(command));
  }
  return config;
}

namespace {

/// The arguments that decide what is compiled and how, without the directory
/// the project happens to be in.
std::string shown_flags(const CompileCommand &command,
                        const std::vector<Root> &roots) {
  std::string flags;
  for (size_t i = 1; i < command.arguments.size(); ++i) {
    std::string argument = command.arguments[i];
    if (argument == "-o") {
      ++i;
      continue;
    }
    if (argument == "-c" || argument == command.file)
      continue;
    for (const Root &root : roots)
      if (const size_t at = argument.find(root.path); at != std::string::npos)
        argument.replace(at, root.path.size(), "@" + root.name);
    flags += (flags.empty() ? "" : " ") + argument;
  }
  return flags;
}

std::vector<TranslationUnit> read_all(const Config &config,
                                      const facts::v1::Facts &facts) {
  std::vector<TranslationUnit> units(config.commands.size());
  std::atomic<size_t> next = 0;
  const auto work = [&] {
    for (size_t i; (i = next++) < units.size();)
      units[i] =
          read_translation_unit(config.commands[i], config.roots,
                                !config.symbols_only, config.release, facts);
  };
  std::vector<std::jthread> threads;
  const size_t count = std::min<size_t>(
      std::max(1u, std::thread::hardware_concurrency()), units.size());
  for (size_t i = 0; i < count; ++i)
    threads.emplace_back(work);
  threads.clear(); // joins them
  return units;
}

/// Takes each part from the first file that has it. A file only fills in what
/// the code decides, which is the same in all of them.
void fill_in(facts::v1::Facts &facts,
             const std::vector<TranslationUnit> &units) {
  for (const TranslationUnit &unit : units) {
    for (int n = 0; n < facts.code_size(); ++n)
      if (facts.code(n).name().empty())
        *facts.mutable_code(n) = unit.facts.code(n);
    for (int n = 0; n < facts.copies_size(); ++n)
      if (facts.copies(n).build_hash().empty())
        *facts.mutable_copies(n) = unit.facts.copies(n);
    for (int n = 0; n < facts.callers_size(); ++n)
      if (facts.callers(n).changed_hash().empty())
        *facts.mutable_callers(n) = unit.facts.callers(n);
  }
  for (const facts::v1::Caller &caller : facts.callers())
    if (caller.changed_hash().empty())
      throw BadInput(
          "a change to " +
          facts.code(static_cast<int>(caller.code()) - 1).instance() +
          " could not be made");
}

/// Merges the units in the order of the configuration.
class Merger {
public:
  void add(TranslationUnit &unit) {
    for (core::v1::Symbol &symbol : unit.symbols)
      if (const auto [known, added] =
              symbols.try_emplace(symbol.id(), package.symbols_size());
          added)
        *package.add_symbols() = std::move(symbol);
      else if (package.symbols(known->second).source_hash() !=
               symbol.source_hash())
        conflicts.push_back("symbol " + symbol.id());
    for (core::v1::TypeDef &type : unit.types)
      if (const auto [known, added] =
              types.try_emplace(type.name(), type.SerializeAsString());
          added)
        *package.add_types() = std::move(type);
      else if (known->second != type.SerializeAsString())
        conflicts.push_back("type " + type.source_name());

    std::vector<uint32_t> files_here = {0};
    for (const std::string &file : unit.files) {
      const auto [entry, added] = files.try_emplace(
          file, static_cast<uint32_t>(listing.files_size() + 1));
      if (added)
        listing.add_files(file);
      files_here.push_back(entry->second);
    }
    for (listing::v0::Function &function : unit.functions) {
      if (!functions.insert(function.instance()).second)
        continue;
      for (listing::v0::Line &line : *function.mutable_lines())
        line.set_file(files_here.at(line.file()));
      *listing.add_functions() = std::move(function);
    }
    for (TranslatedFunction &function : unit.translated)
      programs.add(std::move(function), unit.source_map);
  }

  /// After the last unit.
  void finish(bool symbols_only) {
    if (symbols_only) {
      for (const core::v1::Symbol &symbol : package.symbols())
        if (symbol.kind() == core::v1::SYMBOL_KIND_FUNCTION) {
          core::v1::Gap &gap = *package.add_gaps();
          gap.set_reason("cpp.not-translated");
          gap.set_explanation("The configuration asks for symbols only");
          *gap.mutable_location() = symbol.location();
          gap.set_symbol(symbol.id());
        }
    } else {
      programs.finish(package);
    }
  }

  /// Functions without a release program, although they have one with checks.
  size_t left_out() const { return programs.left_out(); }

  core::v1::Package package;
  listing::v0::Listing listing;
  /// Two units that disagree about one name. Nothing about it can be trusted.
  std::vector<std::string> conflicts;

private:
  std::map<std::string, int> symbols;
  std::map<std::string, std::string> types;
  std::map<std::string, uint32_t> files;
  std::set<std::string> functions;
  Programs programs;
};

} // namespace

void ingest(const std::filesystem::path &config_file,
            const std::filesystem::path &package_file,
            const std::optional<std::filesystem::path> &listing_file,
            const std::optional<FactsFiles> &facts_files) {
  const Config config = read_config(config_file.string());
  facts::v1::Facts facts;
  if (facts_files) {
    if (!config.release)
      throw BadInput(config_file.string() + ": facts need `release`");
    if (!facts.ParseFromString(read_file(facts_files->in.string())))
      throw BadInput(facts_files->in.string() + ": not a facts file");
  }
  std::vector<TranslationUnit> units = read_all(config, facts);

  std::string errors;
  std::vector<std::string> left_out;
  for (size_t i = units.size(); i-- > 0;) {
    if (units[i].errors.empty())
      continue;
    const std::string &file = config.commands[i].file;
    if (config.may_fail.contains(file)) {
      left_out.push_back(file);
      units.erase(units.begin() + static_cast<std::ptrdiff_t>(i));
    } else {
      errors += units[i].errors;
    }
  }
  for (const std::string &file : left_out)
    llvm::errs() << "left out, since it does not compile: " << file << "\n";
  if (!errors.empty())
    throw BadInput("the project does not compile:\n" + errors);

  if (units.empty())
    throw BadInput("no file compiles");

  Merger merger;
  core::v1::Header &header = *merger.package.mutable_header();
  header.set_format_version(1);
  header.set_adapter_name(adapter_name);
  header.set_adapter_version(adapter_version);
  header.set_language("c++");
  header.set_target(units.front().target);
  header.set_byte_order(units.front().little_endian
                            ? core::v1::BYTE_ORDER_LITTLE
                            : core::v1::BYTE_ORDER_BIG);
  header.set_pointer_width(units.front().pointer_width);
  header.set_revision(config.roots.front().revision);

  std::map<std::string, std::string> settings;
  settings["compiler"] = "clang " STEMMA_CLANG_VERSION;
  for (size_t i = 1; i < config.roots.size(); ++i)
    settings["revision of " + config.roots[i].name] = config.roots[i].revision;
  std::map<std::string, int> flags;
  for (const CompileCommand &command : config.commands)
    if (const auto [entry, added] = flags.try_emplace(
            shown_flags(command, config.roots), flags.size() + 1);
        added)
      settings["flags " + std::to_string(entry->second)] = entry->first;
  llvm::SHA256 hash;
  for (const auto &[key, value] : settings) {
    core::v1::Setting &setting = *header.add_build_config();
    setting.set_key(key);
    setting.set_value(value);
    for (const std::string &part : {key, value})
      hash.update(std::to_string(part.size()) + ":" + part);
  }
  const auto digest = hash.final();
  header.set_build_config_hash(std::string(digest.begin(), digest.end()));

  if (facts_files) {
    fill_in(facts, units);
    write_package(facts, facts_files->out);
  }
  for (TranslationUnit &unit : units) {
    if (unit.target != header.target())
      throw BadInput("the files are compiled for different targets");
    merger.add(unit);
  }
  if (!merger.conflicts.empty()) {
    std::string message = "files disagree about what a name means:";
    for (const std::string &conflict : merger.conflicts)
      message += "\n  " + conflict;
    throw BadInput(message);
  }

  merger.finish(config.symbols_only);
  if (const size_t n = merger.left_out())
    llvm::errs() << n
                 << " functions are translated with checks, but not as in a "
                    "release build\n";
  write_package(merger.package, package_file);
  if (listing_file) {
    const std::string written = read_file(package_file.string());
    const auto written_hash = llvm::SHA256::hash(llvm::ArrayRef(
        reinterpret_cast<const uint8_t *>(written.data()), written.size()));
    merger.listing.set_format_version(0);
    merger.listing.set_code("LLVM IR");
    merger.listing.set_package_hash(
        std::string(written_hash.begin(), written_hash.end()));
    write_package(merger.listing, *listing_file);
  }
  llvm::errs() << units.size() << " files, " << merger.package.programs_size()
               << " programs, " << merger.package.symbols_size() << " symbols, "
               << merger.package.types_size() << " types, "
               << merger.listing.functions_size() << " compiled functions\n";
}

} // namespace stemma
