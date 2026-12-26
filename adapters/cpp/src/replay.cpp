#include "replay.h"

#include <fstream>
#include <map>

#include <clang/AST/ASTContext.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/DeclTemplate.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/Support/JSON.h>

#include "arguments.h"
#include "checks.h"
#include "classes.h"
#include "ingest.h"
#include "translation_unit.h"

namespace stemma {

namespace {

/// Why a test in another file cannot call the function, or an empty string.
std::string cannot_call(const clang::FunctionDecl &function) {
  if (const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(&function)) {
    if (method->getParent()->isLambda())
      return "it is a lambda";
    if (llvm::isa<clang::CXXConstructorDecl, clang::CXXDestructorDecl>(method))
      return "it makes or destroys an object";
  }
  for (const clang::DeclContext *outer = function.getDeclContext(); outer;
       outer = outer->getParent())
    if (outer->isFunctionOrMethod())
      return "it is inside another function";
  return "";
}

/// A constant of any type that is an integer to the compiler.
std::string literal(const llvm::APInt &value, clang::QualType type,
                    const clang::ASTContext &context) {
  if (type->isBooleanType())
    return value.isZero() ? "false" : "true";
  const bool is_signed = type->isSignedIntegerOrEnumerationType();
  const std::string name =
      type.getCanonicalType().getUnqualifiedType().getAsString(
          context.getPrintingPolicy());
  if (value.getBitWidth() > 64) {
    const std::string high =
        llvm::toString(value.lshr(64).trunc(64), 10, false);
    const std::string low = llvm::toString(value.trunc(64), 10, false);
    return "static_cast<" + name + ">((static_cast<unsigned __int128>(" + high +
           "u) << 64) | " + low + "u)";
  }
  // `-2147483648` is not one literal but the negation of one that is too big.
  std::string digits = is_signed && value.isMinSignedValue()
                           ? "(" + llvm::toString(value + 1, 10, true) + " - 1)"
                           : llvm::toString(value, 10, is_signed);
  if (value.getBitWidth() == 64 && !is_signed)
    digits += "u";
  if (context.hasSameType(type.getUnqualifiedType(), context.IntTy))
    return digits;
  return "static_cast<" + name + ">(" + digits + ")";
}

/// What a pointer or reference is given. Its bytes become an array in `memory`.
std::string pointer_literal(llvm::StringRef text, clang::QualType type,
                            const clang::ASTContext &context,
                            std::vector<std::string> &memory) {
  const auto buffer = read_buffer(text);
  if (!buffer)
    throw BadInput("an input is not a pointer");
  const std::string name = context.getPointerType(type->getPointeeType())
                               .getCanonicalType()
                               .getAsString(context.getPrintingPolicy());
  std::string made = "static_cast<" + name + ">(nullptr)";
  if (!buffer->null) {
    const std::string array = "memory_" + std::to_string(memory.size() + 1);
    // The bytes in front give it the address that it needs.
    std::vector<std::string> bytes(buffer->address, "0");
    for (const std::optional<uint8_t> &byte : buffer->bytes)
      bytes.push_back(std::to_string(byte.value_or(0xaa)));
    memory.push_back("alignas(16) static unsigned char " + array + "[" +
                     std::to_string(std::max<size_t>(bytes.size(), 1)) +
                     "] = {" + llvm::join(bytes, ", ") + "};");
    const uint64_t offset = buffer->address + buffer->offset;
    made = "reinterpret_cast<" + name + ">(" + array +
           (offset ? " + " + std::to_string(offset) : "") + ")";
  }
  if (type->isRValueReferenceType())
    return "static_cast<" +
           type.getCanonicalType().getAsString(context.getPrintingPolicy()) +
           ">(*" + made + ")";
  return type->isReferenceType() ? "*" + made : made;
}

/// A constant of a small class, or an empty string if a test cannot make one.
/// The text is as in `run`: `{1,2}`.
std::string class_literal(llvm::StringRef text, clang::QualType type,
                          const SmallClass &small,
                          const clang::ASTContext &context,
                          std::vector<std::string> &memory) {
  const auto fields = read_fields(text);
  if (!fields)
    throw BadInput("an input is not a class");
  const std::vector<llvm::StringRef> &values = *fields;
  if (values.size() != small.fields.size())
    throw BadInput("an input has the wrong number of fields");
  const auto *record = type->getAsCXXRecordDecl()->getDefinition();
  const std::string name =
      type.getCanonicalType().getUnqualifiedType().getAsString(
          context.getPrintingPolicy());
  llvm::APInt bytes(128, 0);
  std::vector<std::string> literals;
  // By the word they are in.
  std::map<unsigned, std::string> pointers;
  // Its own braces, or none, only name the fields of classes inside of it if
  // those can be left out there too.
  bool aggregate = record->isAggregate();
  for (size_t i = 0; i < values.size(); ++i) {
    const clang::QualType held = small.fields[i].type;
    for (const SmallClass::Within &within : small.fields[i].within)
      aggregate &=
          llvm::cast<clang::CXXRecordDecl>(within.declared)->isAggregate();
    if (small.fields[i].pointer) {
      literals.push_back(pointer_literal(values[i], held, context, memory));
      pointers[small.fields[i].offset / 64] =
          "reinterpret_cast<unsigned long>(" + literals.back() + ")";
      if (held->isReferenceType() && !aggregate)
        return "";
      continue;
    }
    const unsigned width = small.fields[i].width;
    llvm::APInt number(width, 0);
    if (small.fields[i].truth && (values[i] == "true" || values[i] == "false"))
      number = values[i] == "true";
    else if (values[i].getAsInteger(10, number) ||
             number.getActiveBits() > width)
      throw BadInput("an input is not a number");
    number = number.zextOrTrunc(width);
    literals.push_back(literal(number, held, context));
    bytes.insertBits(number, small.fields[i].offset);
  }
  if (aggregate)
    return name + "{" + llvm::join(literals, ", ") + "}";
  // Its constructors may not allow every value that its fields can have.
  for (const clang::QualType whole :
       {context.UnsignedCharTy, context.UnsignedShortTy, context.UnsignedIntTy,
        context.UnsignedLongTy})
    if (pointers.empty() && context.getTypeSize(whole) == small.size)
      return "__builtin_bit_cast(" + name + ", " +
             literal(bytes.trunc(small.size), whole, context) + ")";
  const unsigned word = small.size % 64 ? 32 : 64;
  if (small.size % word)
    return "";
  std::vector<std::string> words;
  for (unsigned n = 0; n < small.size / word; ++n)
    words.push_back(
        pointers.contains(n)
            ? pointers[n]
            : llvm::toString(bytes.extractBits(word, n * word), 10, false) +
                  "u");
  const std::string holder = "words_" + std::to_string(memory.size() + 1);
  memory.push_back("const struct { unsigned " +
                   std::string(word == 32 ? "int" : "long") + " all[" +
                   std::to_string(words.size()) + "]; } " + holder + " = {{" +
                   llvm::join(words, ", ") + "}};");
  return "__builtin_bit_cast(" + name + ", " + holder + ")";
}

std::string joined(const std::vector<std::string> &words) {
  return llvm::join(words, " ");
}

} // namespace

void replay(const std::filesystem::path &config_file,
            const std::filesystem::path &counterexample,
            const std::filesystem::path &out) {
  const Config config = read_config(config_file.string());
  const auto bad = [&](const std::string &what) {
    return BadInput(counterexample.string() + ": " + what);
  };
  const llvm::json::Value value = read_json(counterexample.string());
  const llvm::json::Object *object = value.getAsObject();
  const auto program = object ? object->getString("program") : std::nullopt;
  const auto check = object ? object->getString("check") : std::nullopt;
  const llvm::json::Array *inputs =
      object ? object->getArray("inputs") : nullptr;
  if (!program || !check || !inputs)
    throw bad("needs `program`, `check` and `inputs`");
  const auto *known = llvm::find_if(
      checks, [&](const CheckInfo &info) { return *check == info.id; });
  if (known == std::end(checks))
    throw bad("there is no check " + check->str());

  std::string call, reason;
  std::vector<std::string> memory;
  bool found = false;
  const auto read = [&](clang::ASTContext &context,
                        clang::CodeGenerator &generator, llvm::Module &module) {
    FileNames files(context.getSourceManager(), config.roots);
    const std::string main_file =
        files.name(context.getSourceManager().getMainFileID());
    for (const llvm::Function &f : module) {
      if (f.isDeclaration() || instance_id(f, main_file) != *program)
        continue;
      found = true;
      const auto *function = llvm::dyn_cast_or_null<clang::FunctionDecl>(
          generator.GetDeclForMangledName(f.getName()));
      if (!function) {
        reason = "the compiler made it up";
        return;
      }
      if (reason = cannot_call(*function); !reason.empty())
        return;
      // The compiler adds one for a large result and one for `this`.
      std::vector<const llvm::json::Value *> given;
      for (const llvm::Argument &a : f.args())
        if (a.getArgNo() < inputs->size() && !a.hasStructRetAttr())
          given.push_back(&(*inputs)[a.getArgNo()]);
      const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(function);
      const bool member = method && !method->isStatic();
      // A result that Core has in memory is one more.
      const bool more = passing(*function, f).carried_result.has_value();
      if (function->getNumParams() + member != given.size() ||
          f.arg_size() + more != inputs->size())
        throw bad("the number of inputs is wrong");
      std::string on;
      if (member) {
        const auto text = given.front()->getAsString();
        if (!text)
          throw bad("an input is not a pointer");
        on = pointer_literal(*text, method->getThisType(), context, memory);
        given.erase(given.begin());
      }
      if (module.getFunction("main")) {
        reason = "its file has a `main` of its own";
        return;
      }
      clang::PrintingPolicy policy = context.getPrintingPolicy();
      policy.SuppressUnwrittenScope = true;
      policy.AnonymousTagNameStyle = 0;
      std::vector<std::string> arguments;
      for (unsigned i = 0; i < given.size(); ++i) {
        const clang::QualType type = function->getParamDecl(i)->getType();
        const auto text = given[i]->getAsString();
        if (const auto small = small_class(type, context); small && text) {
          arguments.push_back(
              class_literal(*text, type, *small, context, memory));
          if (arguments.back().empty()) {
            reason = "a test cannot make an object of a parameter's class";
            return;
          }
          continue;
        }
        if ((type->isPointerType() || type->isReferenceType()) && text) {
          arguments.push_back(pointer_literal(*text, type, context, memory));
          continue;
        }
        if (type->isRecordType() && text && read_buffer(*text)) {
          arguments.push_back(pointer_literal(
              *text, context.getLValueReferenceType(type), context, memory));
          continue;
        }
        if (!type->isIntegralOrEnumerationType()) {
          reason = "a parameter is neither an integer nor a pointer";
          return;
        }
        llvm::APInt number(static_cast<unsigned>(context.getIntWidth(type)), 0);
        if (text == "true")
          number = 1;
        else if (!text || (*text != "false" && text->getAsInteger(10, number)))
          throw bad("an input is not a number");
        arguments.push_back(literal(number.zextOrTrunc(static_cast<unsigned>(
                                        context.getIntWidth(type))),
                                    type, context));
      }
      llvm::raw_string_ostream name(call);
      if (member)
        name << on << "->" << function->getNameAsString();
      else
        function->getNameForDiagnostic(name, policy, true);
      call += "(" + llvm::join(arguments, ", ") + ")";
      return;
    }
  };
  const auto from =
      llvm::find_if(config.commands, [&](const CompileCommand &command) {
        const std::string errors = compile(command, {}, read);
        if (!errors.empty() && !config.may_fail.contains(command.file))
          throw BadInput(errors);
        return found;
      });
  if (!found)
    throw BadInput("no file has code for " + program->str());

  llvm::json::Object answer;
  if (reason.empty()) {
    // Relative to the project, so that the test can be kept there.
    llvm::StringRef file = from->file;
    if (file.consume_front(config.roots.front().path))
      file.consume_front("/");
    std::vector<std::string> flags;
    for (size_t i = 1; i < from->arguments.size(); ++i) {
      const std::string &argument = from->arguments[i];
      if (argument == "-o" || argument == "-x")
        ++i;
      else if (argument != "-c" && argument != from->file)
        flags.push_back(argument);
    }
    std::ofstream test(out);
    test << "// Stemma: this call fails the check " << known->id << ".\n// "
         << known->description << ".\n//\n// Compile it with -I and the "
         << "project's directory, and\n//   " << joined(flags) << "\n//   "
         << joined(safety_flags) << " -fno-access-control\n// "
         << (known->traps
                 ? "It then ends with a trap."
                 : "The compiler has no check for just this, so it may "
                   "run to its end.")
         << "\n#include \"" << file.str()
         << "\"\n\n// `main` has no special meaning with "
            "-ffreestanding.\nextern \"C\" int main() {\n  "
         << llvm::join(memory, "\n  ") << (memory.empty() ? "" : "\n  ")
         << "static_cast<void>(" << call << ");\n  return 0;\n}\n";
    if (!test.flush())
      throw std::runtime_error(out.string() + ": cannot write");
    answer["call"] = call;
    answer["traps"] = known->traps;
  } else {
    answer["reason"] = reason;
  }
  llvm::outs() << llvm::json::Value(std::move(answer)) << "\n";
}

} // namespace stemma
