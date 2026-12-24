#include "run.h"

#include <fstream>
#include <iostream>

#include <llvm/ADT/StringExtras.h>
#include <llvm/Analysis/CGSCCPassManager.h>
#include <llvm/Analysis/LoopAnalysisManager.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/Transforms/IPO/GlobalDCE.h>
#include <llvm/Transforms/IPO/Internalize.h>

#include "checks.h"
#include "classes.h"
#include "ingest.h"
#include "translation_unit.h"

namespace stemma {

namespace {

/// The bytes that each argument and result takes in the harness's files.
constexpr unsigned slot = 16;

/// How a parameter or result travels.
struct Passed {
  /// In bits. A result of width 0 is `void`.
  unsigned width = 0;
  /// Set if the integer carries a class.
  std::optional<SmallClass> small;
};

struct Signature {
  std::vector<Passed> params;
  Passed result;
};

/// A directory that is removed again.
class Scratch {
public:
  Scratch() {
    if (const std::error_code error =
            llvm::sys::fs::createUniqueDirectory("stemma-run", path))
      throw std::runtime_error("no temporary directory: " + error.message());
  }
  ~Scratch() { llvm::sys::fs::remove_directories(path); }
  Scratch(const Scratch &) = delete;
  Scratch &operator=(const Scratch &) = delete;

  std::string file(const char *name) const { return (path + "/" + name).str(); }

private:
  llvm::SmallString<128> path;
};

std::string harness_type(unsigned width) {
  if (width == 1)
    return "_Bool";
  if (width == 128)
    return "unsigned __int128";
  if (width == 8 || width == 16 || width == 32 || width == 64)
    return "uint" + std::to_string(width) + "_t";
  throw BadInput("cannot be run: it has an integer of " +
                 std::to_string(width) + " bits");
}

Signature signature_of(const clang::FunctionDecl *declared,
                       const llvm::Function &function) {
  Signature result;
  const Passing passed = declared ? passing(*declared, function) : Passing();
  const auto width = [](const llvm::Type &type) {
    if (!type.isIntegerTy())
      throw BadInput("cannot be run: a parameter or its result is not an "
                     "integer");
    return type.getIntegerBitWidth();
  };
  // A class fills the low bits of a register, whatever width Clang gives it.
  const auto one = [&](const llvm::Type &type,
                       const std::optional<clang::QualType> &small) -> Passed {
    if (small)
      return {64, small_class(*small, declared->getASTContext())};
    return {width(type), std::nullopt};
  };
  for (const llvm::Argument &a : function.args())
    result.params.push_back(
        one(*a.getType(), a.getArgNo() < passed.parameters.size()
                              ? passed.parameters[a.getArgNo()].small
                              : std::nullopt));
  if (!function.getReturnType()->isVoidTy())
    result.result = one(*function.getReturnType(), passed.result);
  return result;
}

/// Writes an object file that holds one function under a new name, and what it
/// calls.
void write_object(llvm::Module &module, llvm::Function &function,
                  const std::string &name, bool optimized,
                  const std::string &path) {
  if (function.isInterposable())
    throw BadInput("cannot be run: it can be replaced when linking");
  function.setLinkage(llvm::GlobalValue::ExternalLinkage);
  function.setVisibility(llvm::GlobalValue::DefaultVisibility);
  function.setComdat(nullptr);
  function.setName(name);
  for (const char *list : {"llvm.global_ctors", "llvm.global_dtors",
                           "llvm.used", "llvm.compiler.used"})
    if (llvm::GlobalVariable *found = module.getNamedGlobal(list))
      found->eraseFromParent();

  std::string error;
  const llvm::Target *target =
      llvm::TargetRegistry::lookupTarget(module.getTargetTriple(), error);
  if (!target)
    throw BadInput("cannot be run: " + error);
  const auto attribute = [&](const char *key) {
    return function.getFnAttribute(key).getValueAsString();
  };
  const std::unique_ptr<llvm::TargetMachine> machine(
      target->createTargetMachine(
          module.getTargetTriple(), attribute("target-cpu"),
          attribute("target-features"), llvm::TargetOptions(),
          llvm::Reloc::Static, std::nullopt,
          optimized ? llvm::CodeGenOptLevel::Default
                    : llvm::CodeGenOptLevel::None));

  llvm::LoopAnalysisManager loops;
  llvm::FunctionAnalysisManager functions;
  llvm::CGSCCAnalysisManager groups;
  llvm::ModuleAnalysisManager modules;
  llvm::PassBuilder builder(machine.get());
  builder.registerModuleAnalyses(modules);
  builder.registerCGSCCAnalyses(groups);
  builder.registerFunctionAnalyses(functions);
  builder.registerLoopAnalyses(loops);
  builder.crossRegisterProxies(loops, functions, groups, modules);
  llvm::ModulePassManager passes;
  passes.addPass(llvm::InternalizePass(
      [&](const llvm::GlobalValue &value) { return value.getName() == name; }));
  passes.addPass(llvm::GlobalDCEPass());
  if (optimized)
    passes.addPass(
        builder.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O2));
  passes.run(module, modules);

  std::error_code failed;
  llvm::raw_fd_ostream out(path, failed);
  llvm::legacy::PassManager code;
  if (failed || machine->addPassesToEmitFile(code, out, nullptr,
                                             llvm::CodeGenFileType::ObjectFile))
    throw std::runtime_error("cannot write an object file");
  code.run(module);
}

/// Reads records of arguments and writes records of results: a status, a value,
/// whether the optimized code ended normally, and its value.
constexpr const char *harness_text = R"(#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <ucontext.h>
#include <unistd.h>

typedef unsigned __int128 slot;
enum { params = @COUNT@ };
@RESULT@ stemma_checked(@PARAMS@);
@RESULT@ stemma_optimized(@PARAMS@);

static sigjmp_buf again;
static volatile int checking;
static volatile unsigned trap;

static void trapped(int signal, siginfo_t *info, void *context) {
  if (checking) {
    /* Clang's traps are `brk #0x5500 + n`. */
    uint32_t code = 0;
    if (signal == SIGTRAP)
      code = *(uint32_t *)((ucontext_t *)context)->uc_mcontext.pc;
    if ((code & 0xffe0001f) != 0xd4200000 || (code >> 13 & 0xff) != 0x55)
      _exit(3);
    trap = code >> 5 & 0xff;
  }
  siglongjmp(again, 1);
}

int main(int count, char **files) {
  FILE *from = fopen(files[1], "rb"), *to = fopen(files[2], "wb");
  if (!from || !to)
    return 2;
  struct sigaction action;
  memset(&action, 0, sizeof action);
  action.sa_sigaction = trapped;
  action.sa_flags = SA_SIGINFO | SA_NODEFER;
  int signals[] = {SIGTRAP, SIGILL, SIGSEGV, SIGBUS, SIGFPE};
  for (int i = 0; i < 5; ++i)
    sigaction(signals[i], &action, 0);

  /* The last one is unused, so that a record is never empty. */
  static slot in[params + 1];
  static volatile slot out[4];
  while (fread(in, sizeof in, 1, from) == 1) {
    out[0] = out[1] = out[2] = out[3] = 0;
    checking = 1;
    if (sigsetjmp(again, 0)) {
      out[0] = 1;
      out[1] = trap;
    } else {
      @CHECKED@;
      checking = 0;
      if (sigsetjmp(again, 0)) {
        out[2] = 1;
      } else {
        @OPTIMIZED@;
      }
    }
    if (fwrite((const void *)out, sizeof out, 1, to) != 1)
      return 2;
  }
  return fclose(to) ? 2 : 0;
}
)";

std::string harness(const Signature &signature) {
  std::string params, args;
  for (size_t i = 0; i < signature.params.size(); ++i) {
    const std::string type = harness_type(signature.params[i].width);
    const std::string comma = i ? ", " : "";
    params += comma + type;
    args += comma + "(" + type + ")in[" + std::to_string(i) + "]";
  }
  const auto call = [&](const char *target, const char *name) {
    return (signature.result.width ? std::string(target) + " = " : "") + name +
           "(" + args + ")";
  };
  std::string text = harness_text;
  for (const auto &[from, to] : std::map<std::string, std::string>{
           {"@COUNT@", std::to_string(signature.params.size())},
           {"@RESULT@", signature.result.width
                            ? harness_type(signature.result.width)
                            : "void"},
           {"@PARAMS@", params.empty() ? "void" : params},
           {"@CHECKED@", call("out[1]", "stemma_checked")},
           {"@OPTIMIZED@", call("out[3]", "stemma_optimized")}})
    for (size_t at; (at = text.find(from)) != std::string::npos;)
      text.replace(at, from.size(), to);
  return text;
}

int execute(const std::string &program, std::vector<std::string> arguments,
            const std::string &errors) {
  const llvm::ErrorOr<std::string> path = llvm::sys::findProgramByName(program);
  if (!path)
    throw std::runtime_error(program + " is not installed");
  arguments.insert(arguments.begin(), program);
  const std::vector<llvm::StringRef> all(arguments.begin(), arguments.end());
  return llvm::sys::ExecuteAndWait(*path, all, std::nullopt,
                                   {std::nullopt, std::nullopt, errors});
}

std::string slot_bytes(const llvm::APInt &value) {
  const llvm::APInt wide = value.zextOrTrunc(slot * 8);
  std::string bytes;
  for (unsigned i = 0; i < slot; ++i)
    bytes += static_cast<char>(wide.extractBitsAsZExtValue(8, i * 8));
  return bytes;
}

llvm::APInt slot_value(const char *bytes) {
  llvm::APInt value(slot * 8, 0);
  for (unsigned i = 0; i < slot; ++i)
    value.insertBits(static_cast<uint8_t>(bytes[i]), i * 8, 8);
  return value;
}

std::string shown(const llvm::APInt &value, const Passed &passed) {
  if (passed.small) {
    std::vector<std::string> fields;
    for (const SmallClass::Field &field : passed.small->fields)
      fields.push_back(llvm::toString(
          value.extractBits(field.width, field.offset), 10, false));
    return "{" + llvm::join(fields, ",") + "}";
  }
  const unsigned width = passed.width;
  if (width == 0)
    return "{}";
  // The calling convention leaves the bits above the width open, but the
  // harness has converted the value to a type of the right width.
  if (width == 1)
    return value.isZero() ? "false" : "true";
  return llvm::toString(value, 10, false);
}

std::string read_arguments(const Signature &signature) {
  std::string records;
  std::string line;
  for (size_t number = 1; std::getline(std::cin, line); ++number) {
    llvm::SmallVector<llvm::StringRef, 8> words;
    llvm::SplitString(line, words);
    const auto wrong = [&](const std::string &what) {
      return BadInput("line " + std::to_string(number) + ": " + what);
    };
    if (words.size() != signature.params.size())
      throw wrong("needs " + std::to_string(signature.params.size()) +
                  " arguments");
    for (size_t i = 0; i < words.size(); ++i) {
      const Passed &param = signature.params[i];
      const unsigned width = param.width;
      const auto number = [&](llvm::StringRef text, unsigned bits,
                              llvm::APInt &to) {
        return !text.empty() && llvm::all_of(text, llvm::isDigit) &&
               !text.getAsInteger(10, to) && to.getActiveBits() <= bits;
      };
      llvm::APInt value(slot * 8, 0);
      if (param.small) {
        // Bits outside the fields mean nothing. Ones show if they are used.
        value.setLowBits(width);
        llvm::StringRef text = words[i];
        llvm::SmallVector<llvm::StringRef, 8> fields;
        const bool braces = text.consume_front("{") && text.consume_back("}");
        text.split(fields, ',');
        if (!braces || fields.size() != param.small->fields.size())
          throw wrong("`" + words[i].str() + "` does not fit the class");
        for (size_t n = 0; n < fields.size(); ++n) {
          const SmallClass::Field &field = param.small->fields[n];
          llvm::APInt part(slot * 8, 0);
          if (!number(fields[n], field.width, part))
            throw wrong("`" + words[i].str() + "` does not fit the class");
          value.insertBits(part.zextOrTrunc(field.width), field.offset);
        }
      } else if (width == 1 && (words[i] == "true" || words[i] == "false"))
        value = words[i] == "true";
      else if (width == 1 || !number(words[i], width, value))
        throw wrong("`" + words[i].str() + "` is not a value of " +
                    std::to_string(width) + " bits");
      records += slot_bytes(value);
    }
    records += std::string(slot, 0);
  }
  return records;
}

} // namespace

void run_program(const std::filesystem::path &config_file,
                 const std::string &instance) {
  llvm::InitializeAllTargetInfos();
  llvm::InitializeAllTargets();
  llvm::InitializeAllTargetMCs();
  llvm::InitializeAllAsmPrinters();
  const Config config = read_config(config_file.string());
  const Scratch scratch;
  const std::string checked = scratch.file("checked.o"),
                    optimized = scratch.file("optimized.o");
  std::optional<Signature> signature;
  llvm::Triple target;
  // The first file that has the function is also the one its program is from.
  const auto build = [&](const CompileCommand &command, bool with_checks) {
    bool found = false;
    const std::string errors = compile(
        command, with_checks ? safety_flags : std::vector<std::string>{},
        [&](clang::ASTContext &context, clang::CodeGenerator &generator,
            llvm::Module &module) {
          FileNames files(context.getSourceManager(), config.roots);
          const std::string main_file =
              files.name(context.getSourceManager().getMainFileID());
          for (llvm::Function &f : module)
            if (!f.isDeclaration() && instance_id(f, main_file) == instance) {
              found = true;
              target = module.getTargetTriple();
              signature = signature_of(
                  llvm::dyn_cast_or_null<clang::FunctionDecl>(
                      generator.GetDeclForMangledName(f.getName())),
                  f);
              write_object(module, f,
                           with_checks ? "stemma_checked" : "stemma_optimized",
                           !with_checks, with_checks ? checked : optimized);
              return;
            }
        });
    if (!errors.empty() && !config.may_fail.contains(command.file))
      throw BadInput(errors);
    return found;
  };
  const auto from =
      llvm::find_if(config.commands, [&](const CompileCommand &command) {
        return build(command, true);
      });
  if (from == config.commands.end())
    throw BadInput("no file has code for " + instance);
  build(*from, false);
  if (!target.isAArch64() || !target.isLittleEndian())
    throw BadInput("cannot be run: only AArch64 code can be");

  const std::string source = scratch.file("harness.c"),
                    program = scratch.file("harness"),
                    messages = scratch.file("messages"),
                    in = scratch.file("in"), out = scratch.file("out");
  std::ofstream(source) << harness(*signature);
#ifdef __aarch64__
  const std::string linker = "g++";
#else
  const std::string linker = "aarch64-linux-gnu-g++";
#endif
  const auto file_text = [](const std::string &path) {
    std::ifstream file(path, std::ios::binary);
    return std::string(std::istreambuf_iterator<char>(file), {});
  };
  if (execute(linker,
              {"-static", "-O1", "-o", program, "-x", "c", source, "-x", "none",
               checked, optimized},
              messages) != 0)
    throw BadInput("cannot be run on its own:\n" + file_text(messages));

  std::ofstream(in, std::ios::binary) << read_arguments(*signature);
#ifdef __aarch64__
  const int status = execute(program, {in, out}, messages);
#else
  const int status = execute("qemu-aarch64", {program, in, out}, messages);
#endif
  if (status != 0)
    throw std::runtime_error("the function ended the program, status " +
                             std::to_string(status) + "\n" +
                             file_text(messages));

  const std::string results = file_text(out);
  for (size_t at = 0; at + 4 * slot <= results.size(); at += 4 * slot) {
    const auto field = [&](size_t n) {
      return slot_value(results.data() + at + n * slot);
    };
    llvm::json::Object line;
    if (!field(0).isZero()) {
      const uint64_t trap = field(1).getZExtValue();
      llvm::json::Array possible;
      for (const std::string &check : checks_of_trap(trap))
        possible.push_back(check);
      if (possible.empty())
        possible.push_back("trap " + std::to_string(trap));
      line["trapped"] = std::move(possible);
    } else {
      const std::string returned = shown(field(1), signature->result);
      line["returned"] = returned;
      if (!field(2).isZero())
        line["optimized"] = "crashed";
      else if (const std::string other = shown(field(3), signature->result);
               other != returned)
        line["optimized"] = other;
    }
    llvm::outs() << llvm::json::Value(std::move(line)) << "\n";
  }
}

} // namespace stemma
