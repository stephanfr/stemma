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

#include "arguments.h"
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
  /// Set if one or two registers carry a class.
  std::optional<SmallClass> small = std::nullopt;
  bool pointer = false;
  /// What C++ checks where a reference is made: whether it can be null, how it
  /// is aligned, and how many bytes it needs. A bad one never gets passed.
  bool never_null = false;
  uint64_t align = 1, bytes = 0;
  /// What is passed is not the pointer but what is there, in registers.
  bool by_value = false;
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

/// Where the memory is that pointers point to. Each has a part of its own.
constexpr uint64_t memory = uint64_t{1} << 37, part = uint64_t{1} << 20;
/// Bytes with a known value on both sides of a buffer.
constexpr uint64_t around = 256;
constexpr unsigned most_pointers = 32;

/// The harness's name for the signal of a wild pointer.
constexpr uint64_t crash = 1000;

std::string harness_type(const Passed &passed) {
  if (passed.small)
    return passed.small->size > 64 ? "pair" : "uint64_t";
  if (passed.by_value)
    return passed.width > 64 ? "pair" : "uint64_t";
  const unsigned width = passed.width;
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
  if (passed.carried_result)
    throw BadInput("cannot be run: it returns a class that is more than its "
                   "fields");
  // A class fills the low bits of a register, whatever width Clang gives it.
  const auto one = [&](const llvm::Type &type,
                       const std::optional<clang::QualType> &small) -> Passed {
    if (small) {
      const auto fields = small_class(*small, declared->getASTContext());
      return {fields->size > 64 ? 128u : 64u, fields};
    }
    if (type.isPointerTy())
      return {64, std::nullopt, true};
    if (!type.isIntegerTy())
      throw BadInput("cannot be run: a parameter or its result is neither an "
                     "integer nor a pointer");
    return {type.getIntegerBitWidth()};
  };
  if (function.arg_size() != passed.parameters.size())
    throw BadInput("cannot be run: its parameters are not those of the source");
  for (const llvm::Argument &a : function.args()) {
    if (a.hasStructRetAttr())
      throw BadInput("cannot be run: it returns a class in memory");
    const Passing::Parameter &about = passed.parameters[a.getArgNo()];
    if (about.carried || about.in_memory) {
      // Core has a pointer to it in both cases. From registers, only the bytes
      // that hold data are copied.
      const clang::ASTContext &context = declared->getASTContext();
      const ClassSize size = size_of(*about.object, context);
      result.params.push_back(
          about.carried ? Passed{size.size > 8 ? 128u : 64u, std::nullopt, true,
                                 true, 1, size.data, true}
                        : Passed{64, std::nullopt, true, true, size.align,
                                 size.size, false});
      continue;
    }
    Passed param = one(*a.getType(), about.small);
    if (param.pointer) {
      param.never_null = a.hasNonNullAttr();
      param.align = a.getParamAlign().valueOrOne().value();
      param.bytes = a.getDereferenceableBytes();
    }
    result.params.push_back(std::move(param));
  }
  if (!function.getReturnType()->isVoidTy())
    result.result = one(*function.getReturnType(), passed.result);
  const auto points = [](const SmallClass::Field &f) { return f.pointer; };
  if (result.result.pointer ||
      (result.result.small &&
       llvm::any_of(result.result.small->fields, points)))
    throw BadInput("cannot be run: it returns a pointer");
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
/// whether the optimized code ended normally, and its value. In front of the
/// arguments stand the buffers that they point to: how many, and for each its
/// address, its size and its bytes. Behind the results stands what is in them
/// after the first run, and after the optimized one. Both start with the same.
constexpr const char *harness_text = R"(#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

typedef unsigned __int128 slot;
typedef struct { uint64_t words[2]; } pair;
enum { params = @COUNT@, around = @AROUND@ };
@RESULT@ stemma_checked(@PARAMS@);
@RESULT@ stemma_optimized(@PARAMS@);

static pair apart(slot s) { return (pair){{(uint64_t)s, (uint64_t)(s >> 64)}}; }
static slot joined(pair p) { return p.words[0] | (slot)p.words[1] << 64; }

static sigjmp_buf again;
static volatile int checking;
static volatile unsigned trap;

static void trapped(int signal, siginfo_t *info, void *context) {
  if (checking) {
    /* Clang's traps are `brk #0x5500 + n`. */
    uint32_t code = 0;
    if (signal == SIGTRAP)
      code = *(uint32_t *)((ucontext_t *)context)->uc_mcontext.pc;
    if (signal == SIGSEGV || signal == SIGBUS)
      trap = @CRASH@;
    else if ((code & 0xffe0001f) == 0xd4200000 && (code >> 13 & 0xff) == 0x55)
      trap = code >> 5 & 0xff;
    else
      _exit(3);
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
  if (@POINTERS@ &&
      mmap((void *)@MEMORY@, 3 * @POINTERS@ * @PART@, PROT_READ | PROT_WRITE,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) !=
          (void *)@MEMORY@)
    return 4;
  /* No function here has a reason to run for long. */
  alarm(300);

  static struct { char *at; uint64_t size; } given[@POINTERS@ + 1];
  /* As they were, and after the first run. */
  char *before = (char *)@MEMORY@ + @POINTERS@ * @PART@;
  char *after = before + @POINTERS@ * @PART@;
  /* The last one is unused, so that a record is never empty. */
  static slot in[params + 1];
  static volatile slot out[4];
  uint64_t buffers;
  while (fread(&buffers, sizeof buffers, 1, from) == 1) {
    for (uint64_t i = 0; i < buffers; ++i) {
      uint64_t about[2];
      if (fread(about, sizeof about, 1, from) != 1)
        return 2;
      char *to = (char *)about[0];
      memset(to - around, 0xaa, about[1] + 2 * around);
      if (fread(to, 1, about[1], from) != about[1])
        return 2;
      given[i].at = to - around;
      given[i].size = about[1] + 2 * around;
      memcpy(before + i * @PART@, given[i].at, given[i].size);
    }
    if (fread(in, sizeof in, 1, from) != 1)
      return 2;
    out[0] = out[1] = out[2] = out[3] = 0;
    checking = 1;
    if (sigsetjmp(again, 0)) {
      out[0] = 1;
      out[1] = trap;
    } else {
      @CHECKED@;
      checking = 0;
      for (uint64_t i = 0; i < buffers; ++i) {
        memcpy(after + i * @PART@, given[i].at, given[i].size);
        memcpy(given[i].at, before + i * @PART@, given[i].size);
      }
      if (sigsetjmp(again, 0)) {
        out[2] = 1;
      } else {
        @OPTIMIZED@;
      }
    }
    if (fwrite((const void *)out, sizeof out, 1, to) != 1)
      return 2;
    for (uint64_t i = 0; i < buffers; ++i) {
      const uint64_t size = given[i].size - 2 * around;
      if (fwrite(after + i * @PART@ + around, 1, size, to) != size ||
          fwrite(given[i].at + around, 1, size, to) != size)
        return 2;
    }
  }
  return fclose(to) ? 2 : 0;
}
)";

unsigned pointers(const Signature &signature) {
  unsigned count = 0;
  for (const Passed &param : signature.params) {
    count += param.pointer;
    if (param.small)
      count += static_cast<unsigned>(llvm::count_if(
          param.small->fields,
          [](const SmallClass::Field &field) { return field.pointer; }));
  }
  if (count > most_pointers)
    throw BadInput("cannot be run: it has too many pointers");
  return count;
}

std::string harness(const Signature &signature) {
  std::string params, args;
  for (size_t i = 0; i < signature.params.size(); ++i) {
    const std::string type = harness_type(signature.params[i]);
    const std::string comma = i ? ", " : "";
    params += comma + type;
    args += comma + (type == "pair" ? "apart(" : "(" + type + ")(") + "in[" +
            std::to_string(i) + "])";
  }
  const std::string result =
      signature.result.width ? harness_type(signature.result) : "void";
  const auto call = [&](const char *target, const char *name) {
    const std::string made = std::string(name) + "(" + args + ")";
    return result == "void"   ? made
           : result == "pair" ? std::string(target) + " = joined(" + made + ")"
                              : std::string(target) + " = " + made;
  };
  std::string text = harness_text;
  for (const auto &[from, to] : std::map<std::string, std::string>{
           {"@COUNT@", std::to_string(signature.params.size())},
           {"@RESULT@", result},
           {"@AROUND@", std::to_string(around)},
           {"@CRASH@", std::to_string(crash)},
           {"@MEMORY@", std::to_string(memory) + "u"},
           {"@PART@", std::to_string(part) + "u"},
           {"@POINTERS@", std::to_string(pointers(signature))},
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

std::string eight(uint64_t value) {
  std::string bytes;
  for (unsigned i = 0; i < 8; ++i)
    bytes += static_cast<char>(value >> (8 * i));
  return bytes;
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
    // With the braces of the classes inside.
    std::string all = "{";
    std::vector<SmallClass::Within> open;
    for (const SmallClass::Field &field : passed.small->fields) {
      size_t same = 0;
      while (same < open.size() && same < field.within.size() &&
             open[same].name == field.within[same].name)
        ++same;
      all.append(open.size() - same, '}');
      if (all.back() != '{')
        all += ",";
      all.append(field.within.size() - same, '{');
      open = field.within;
      const llvm::APInt held = value.extractBits(field.width, field.offset);
      // A compiled function can return a `bool` that is none.
      all += field.truth && held.ule(1) ? (held.isZero() ? "false" : "true")
                                        : llvm::toString(held, 10, false);
    }
    return all + std::string(open.size() + 1, '}');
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

bool is_reference(const Buffer &buffer, const Passed &param) {
  if (buffer.null)
    return !param.never_null && !param.bytes;
  return (buffer.address + buffer.offset) % param.align == 0 &&
         (!param.bytes || buffer.offset + param.bytes <= buffer.bytes.size());
}

/// For each line, how large the buffers are, or nothing if the call cannot be
/// made at all.
using Calls = std::vector<std::optional<std::vector<uint64_t>>>;

std::string read_arguments(const Signature &signature, Calls &calls) {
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
    std::string buffers, slots;
    bool callable = true;
    std::vector<uint64_t> sizes;
    // The buffer goes in front of the arguments, and its address into one.
    const auto pointer = [&](llvm::StringRef text) -> std::optional<uint64_t> {
      const auto buffer = read_buffer(text);
      if (!buffer || buffer->null)
        return buffer ? std::optional<uint64_t>(0) : std::nullopt;
      const uint64_t address =
          memory + sizes.size() * part + 2 * around + buffer->address;
      sizes.push_back(buffer->bytes.size());
      buffers += eight(address) + eight(buffer->bytes.size());
      for (const std::optional<uint8_t> &byte : buffer->bytes)
        buffers += static_cast<char>(byte.value_or(0xaa));
      return address + buffer->offset;
    };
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
        const auto fields = read_fields(words[i]);
        if (!fields || fields->size() != param.small->fields.size())
          throw wrong("`" + words[i].str() + "` does not fit the class");
        for (size_t n = 0; n < fields->size(); ++n) {
          const SmallClass::Field &field = param.small->fields[n];
          llvm::APInt held(slot * 8, 0);
          if (field.pointer) {
            const auto address = pointer((*fields)[n]);
            if (!address)
              throw wrong("`" + (*fields)[n].str() + "` is not a pointer");
            held = *address;
          } else if (field.truth &&
                     ((*fields)[n] == "true" || (*fields)[n] == "false")) {
            held = (*fields)[n] == "true";
          } else if (field.truth || !number((*fields)[n], field.width, held)) {
            throw wrong("`" + words[i].str() + "` does not fit the class");
          }
          value.insertBits(held.zextOrTrunc(field.width), field.offset);
        }
      } else if (param.pointer) {
        const auto address = pointer(words[i]);
        if (!address)
          throw wrong("`" + words[i].str() + "` is not a pointer");
        value = *address;
        const Buffer buffer = *read_buffer(words[i]);
        callable &= is_reference(buffer, param);
        if (param.by_value && callable) {
          value = 0;
          for (unsigned n = 0; n < param.bytes; ++n)
            value.insertBits(buffer.bytes[buffer.offset + n].value_or(0xaa),
                             8 * n, 8);
        }
      } else if (width == 1 && (words[i] == "true" || words[i] == "false"))
        value = words[i] == "true";
      else if (width == 1 || !number(words[i], width, value))
        throw wrong("`" + words[i].str() + "` is not a value of " +
                    std::to_string(width) + " bits");
      slots += slot_bytes(value);
    }
    calls.push_back(callable ? std::optional(sizes) : std::nullopt);
    if (!callable)
      continue;
    records += eight(sizes.size()) + buffers + slots + std::string(slot, 0);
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

  Calls calls;
  std::ofstream(in, std::ios::binary) << read_arguments(*signature, calls);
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
  size_t at = 0;
  for (const auto &sizes : calls) {
    if (!sizes) {
      // As in any C++ code that made the call.
      llvm::outs() << llvm::json::Value(llvm::json::Object{
                          {"trapped", llvm::json::Array(checks_of_trap(22))}})
                   << "\n";
      continue;
    }
    if (at + 4 * slot > results.size())
      break;
    const auto field = [&](size_t n) {
      return slot_value(results.data() + at + n * slot);
    };
    llvm::json::Object line;
    if (!field(0).isZero()) {
      const uint64_t trap = field(1).getZExtValue();
      llvm::json::Array possible;
      for (const std::string &check : checks_of_trap(trap))
        possible.push_back(check);
      if (trap == crash)
        possible.push_back("a crash");
      else if (possible.empty())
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
    at += 4 * slot;
    llvm::json::Array memory, other;
    for (const uint64_t size : *sizes) {
      const auto bytes = [&](size_t from) {
        std::vector<std::string> all;
        for (const char byte : llvm::StringRef(results).substr(at + from, size))
          all.push_back(std::to_string(static_cast<uint8_t>(byte)));
        return "[" + llvm::join(all, ",") + "]";
      };
      memory.push_back(bytes(0));
      other.push_back(bytes(size));
      at += 2 * size;
    }
    if (line.get("returned") && !sizes->empty()) {
      line["memory"] = std::move(memory);
      line["optimized_memory"] = std::move(other);
    }
    llvm::outs() << llvm::json::Value(std::move(line)) << "\n";
  }
}

} // namespace stemma
