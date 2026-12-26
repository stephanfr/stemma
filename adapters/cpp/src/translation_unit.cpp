#include "translation_unit.h"

#include <set>

#include <clang/AST/ASTContext.h>
#include <clang/AST/Mangle.h>
#include <clang/AST/RecordLayout.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/TargetInfo.h>
#include <clang/UnifiedSymbolResolution/USRGeneration.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/DebugProgramInstruction.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/ModuleSlotTracker.h>

#include "apply.h"
#include "code_hash.h"
#include "made_loops.h"

namespace stemma {

namespace {

namespace core = core::v1;
namespace listing = listing::v0;

/// The reader's limit on `mem` types and integer widths.
constexpr uint64_t largest_type = 65536;

std::string usr(const clang::Decl &decl) {
  llvm::SmallString<128> id;
  return clang::index::generateUSRForDecl(&decl, id) ? "" : id.str().str();
}

bool is_lambda_call(const clang::FunctionDecl &function) {
  const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(&function);
  return method && method->getParent()->isLambda();
}

/// The function whose source this one was made from: the template of an
/// instantiation, and the enclosing function of a lambda.
const clang::FunctionDecl *source_function(const clang::FunctionDecl *found) {
  while (true) {
    // `using base::base` makes constructors that only call the base's own.
    if (const auto *made = llvm::dyn_cast<clang::CXXConstructorDecl>(found);
        made && made->getInheritedConstructor())
      found = made->getInheritedConstructor().getConstructor();
    if (const auto *pattern = found->getTemplateInstantiationPattern())
      found = pattern;
    if (!is_lambda_call(*found))
      return found;
    const clang::DeclContext *outer =
        llvm::cast<clang::CXXMethodDecl>(found)->getParent()->getParent();
    while (outer && !outer->isFunctionOrMethod())
      outer = outer->getParent();
    const auto *enclosing =
        outer ? llvm::dyn_cast<clang::FunctionDecl>(outer) : nullptr;
    if (!enclosing)
      return found;
    found = enclosing;
  }
}

class Reader : public clang::RecursiveASTVisitor<Reader> {
public:
  Reader(clang::ASTContext &context, FileNames &files, TranslationUnit &out)
      : context(context), sources(context.getSourceManager()), files(files),
        out(out), policy(context.getPrintingPolicy()),
        mangler(context.createMangleContext()) {
    policy.SuppressTagKeyword = true;
    policy.TerseOutput = true;
    policy.PolishForDeclaration = true;
  }

  // Symbols, in the order they are written.

  bool VisitFunctionDecl(clang::FunctionDecl *f) {
    // Calls name a virtual function that has no body anywhere.
    const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(f);
    const bool named = method && method->isPureVirtual() && !f->hasBody() &&
                       !llvm::isa<clang::CXXDestructorDecl>(method);
    if ((!f->isThisDeclarationADefinition() && !named) || is_lambda_call(*f))
      return true;
    const clang::FunctionTemplateDecl *described =
        f->getDescribedFunctionTemplate();
    const clang::SourceRange range =
        described ? described->getSourceRange() : f->getSourceRange();
    core::Symbol *symbol = add(*f, range, core::SYMBOL_KIND_FUNCTION);
    if (!symbol)
      return true;
    llvm::raw_string_ostream signature(*symbol->mutable_signature());
    f->print(signature, policy);

    const std::string id = symbol->id();
    std::vector<const clang::Stmt *> parts;
    if (const auto *constructor = llvm::dyn_cast<clang::CXXConstructorDecl>(f))
      for (const clang::CXXCtorInitializer *init : constructor->inits())
        if (init->isWritten())
          parts.push_back(init->getInit());
    if (const clang::Stmt *body = f->getBody())
      parts.push_back(body);
    unsigned count = 0;
    for (const clang::Stmt *part : parts)
      loops(part, id, "", count);
    return true;
  }

  bool VisitRecordDecl(clang::RecordDecl *record) {
    if (!record->isThisDeclarationADefinition() || is_lambda(record))
      return true;
    clang::SourceRange range = record->getSourceRange();
    if (const auto *c = llvm::dyn_cast<clang::CXXRecordDecl>(record))
      if (const auto *described = c->getDescribedClassTemplate())
        range = described->getSourceRange();
    core::Symbol *symbol = add(*record, range, core::SYMBOL_KIND_TYPE);
    if (!symbol)
      return true;
    symbol->set_signature(record->getKindName().str() + " " + symbol->name());

    // What the type holds, not what its member functions do: those have
    // symbols of their own.
    TokenHash hash(sources, context.getLangOpts());
    hash.add(written({range.getBegin(), record->getBraceRange().getBegin()}));
    add_fields(hash, *record);
    symbol->set_source_hash(hash.finish());
    return true;
  }

  bool VisitEnumDecl(clang::EnumDecl *e) {
    if (e->isThisDeclarationADefinition())
      if (core::Symbol *symbol =
              add(*e, e->getSourceRange(), core::SYMBOL_KIND_TYPE))
        symbol->set_signature("enum " + symbol->name());
    return true;
  }

  bool VisitFieldDecl(clang::FieldDecl *field) {
    if (is_lambda(field->getParent()))
      return true;
    const std::string owner = symbol_id(field->getParent());
    // An unnamed struct or union is seen through its own fields.
    if (field->isUnnamedBitField() || field->isAnonymousStructOrUnion() ||
        owner.empty())
      return true;
    if (core::Symbol *symbol =
            add(*field, field->getSourceRange(), core::SYMBOL_KIND_FIELD)) {
      symbol->set_owner(owner);
      symbol->set_signature(typed(*field));
    }
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *variable) {
    if (variable->isFileVarDecl() && variable->isThisDeclarationADefinition() !=
                                         clang::VarDecl::DeclarationOnly)
      if (core::Symbol *symbol = add(*variable, variable->getSourceRange(),
                                     core::SYMBOL_KIND_GLOBAL))
        symbol->set_signature(typed(*variable));
    return true;
  }

  /// Every type of the project that has a layout, instantiations included.
  void types() {
    // Laying out a type can add types, so the list may grow.
    for (size_t i = 0; i < context.getTypes().size(); ++i)
      if (const auto *type =
              llvm::dyn_cast<clang::RecordType>(context.getTypes()[i]))
        if (const clang::RecordDecl *definition =
                llvm::cast<clang::RecordDecl>(type->getDecl())->getDefinition();
            definition && files.known(sources.getFileID(sources.getExpansionLoc(
                              definition->getLocation()))))
          record_type(*definition);
  }

  /// The symbol of a definition, or an empty string if it has none.
  std::string symbol_id(const clang::Decl *definition) const {
    const auto found = ids.find(definition);
    return found == ids.end() ? "" : found->second;
  }

  /// The symbol of a member function that the compiler wrote, made here if the
  /// class is part of the project. It is at the class, and changes with it.
  std::string implicit(const clang::FunctionDecl &f) {
    const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(&f);
    if (!method || !f.isImplicit() || is_lambda(method->getParent()))
      return "";
    if (const std::string known = symbol_id(&f); !known.empty())
      return known;
    const clang::CXXRecordDecl *made_for = method->getParent();
    if (const auto *pattern = made_for->getTemplateInstantiationPattern())
      made_for = pattern;
    if (const auto *definition = made_for->getDefinition())
      made_for = definition;
    core::Symbol *symbol =
        add(f, made_for->getSourceRange(), core::SYMBOL_KIND_FUNCTION);
    if (!symbol)
      return "";
    llvm::raw_string_ostream signature(*symbol->mutable_signature());
    f.print(signature, policy);
    TokenHash hash(sources, context.getLangOpts());
    hash.add(symbol->signature());
    add_fields(hash, *made_for);
    symbol->set_source_hash(hash.finish());
    return symbol->id();
  }

  /// The loops written in a function.
  std::vector<FunctionInfo::Loop> loops_of(const std::string &function) const {
    std::vector<FunctionInfo::Loop> all;
    if (const auto found = loops_in.find(function); found != loops_in.end())
      for (const size_t i : found->second)
        all.push_back({out.symbols[i].id(), out.symbols[i].location()});
    return all;
  }

  std::string internal_suffix() const {
    const std::string &main = files.name(sources.getMainFileID());
    return " in " + main;
  }

  /// A small class with its record type, which this adds to the package.
  std::optional<SmallClass> small(clang::QualType type) {
    auto found = small_class(type, context);
    if (!found)
      return std::nullopt;
    found->type = record_type(
        *type.getCanonicalType()->getAsCXXRecordDecl()->getDefinition());
    bool complete = !found->type.empty();
    for (SmallClass::Field &field : found->fields)
      for (SmallClass::Within &within : field.within) {
        within.type = record_type(*within.declared);
        complete &= !within.type.empty();
      }
    return complete ? found : std::nullopt;
  }

  /// The type as memory holds it, or nothing if it is too large.
  std::optional<core::Type> held(clang::QualType source) {
    core::Type type;
    return set_type(type, source) ? std::optional(type) : std::nullopt;
  }

private:
  static bool is_lambda(const clang::RecordDecl *record) {
    const auto *c = llvm::dyn_cast<clang::CXXRecordDecl>(record);
    return c && c->isLambda();
  }

  clang::CharSourceRange written(clang::SourceRange range) const {
    return written_range(range, sources, context.getLangOpts());
  }

  std::string typed(const clang::ValueDecl &decl) const {
    std::string text;
    llvm::raw_string_ostream stream(text);
    decl.getType().print(stream, policy, decl.getName());
    return text;
  }

  /// Adds a symbol, or returns null if the declaration is not in the project
  /// or was added before.
  core::Symbol *add(const clang::NamedDecl &decl, clang::SourceRange range,
                    core::SymbolKind kind) {
    // Attributes in front of a declaration are not part of its range.
    for (const clang::Attr *attribute : decl.attrs())
      if (!attribute->isImplicit() && attribute->getLocation().isValid() &&
          attribute->getLocation().isFileID() &&
          sources.isBeforeInTranslationUnit(attribute->getLocation(),
                                            range.getBegin()))
        range.setBegin(attribute->getLocation());
    const clang::CharSourceRange text = written(range);
    if (text.isInvalid() || !files.known(sources.getFileID(text.getBegin())))
      return nullptr;
    std::string id = usr(decl);
    if (id.empty() || ids.contains(&decl))
      return nullptr;
    // Clang gives some definitions the same ID, such as overloads that differ
    // only in their constraints. They are numbered in the order written.
    if (const unsigned earlier = seen[id]++)
      id += "~" + std::to_string(earlier + 1);
    ids.emplace(&decl, id);

    core::Symbol symbol;
    symbol.set_id(id);
    symbol.set_kind(kind);
    symbol.set_name(decl.getQualifiedNameAsString());
    *symbol.mutable_location() = location(text, sources, files);
    TokenHash hash(sources, context.getLangOpts());
    hash.add(text);
    symbol.set_source_hash(hash.finish());
    out.symbols.push_back(std::move(symbol));
    return &out.symbols.back();
  }

  void add_fields(TokenHash &hash, const clang::RecordDecl &record) {
    const auto *c = llvm::dyn_cast<clang::CXXRecordDecl>(&record);
    for (const clang::Decl *member : record.decls()) {
      if (const auto *field = llvm::dyn_cast<clang::FieldDecl>(member)) {
        // The members of an unnamed struct or union follow below.
        if (!field->isImplicit())
          hash.add(written(field->getSourceRange()));
        for (const clang::Attr *attribute : field->attrs())
          hash.add(written(attribute->getRange()));
        hash.add(";");
      } else if (const auto *nested = llvm::dyn_cast<clang::RecordDecl>(member);
                 nested && nested->isAnonymousStructOrUnion()) {
        hash.add(written(nested->getSourceRange()));
      }
    }
    if (c && c->isPolymorphic())
      hash.add("polymorphic");
  }

  /// Loops are numbered in the order they are written, within the loop around
  /// them: `<function>/1.0` is the first loop in the function's second loop.
  void loops(const clang::Stmt *s, const std::string &function,
             const std::string &path, unsigned &count) {
    if (!s)
      return;
    const char *keyword = llvm::isa<clang::ForStmt>(s)           ? "for"
                          : llvm::isa<clang::CXXForRangeStmt>(s) ? "for"
                          : llvm::isa<clang::WhileStmt>(s)       ? "while"
                          : llvm::isa<clang::DoStmt>(s)          ? "do"
                                                                 : nullptr;
    if (!keyword) {
      if (const auto *lambda = llvm::dyn_cast<clang::LambdaExpr>(s)) {
        for (const clang::Expr *init : lambda->capture_inits())
          loops(init, function, path, count);
        loops(lambda->getBody(), function, path, count);
        return;
      }
      for (const clang::Stmt *child : s->children())
        loops(child, function, path, count);
      return;
    }

    const std::string own = path + std::to_string(count++);
    if (const clang::CharSourceRange text = written(s->getSourceRange());
        text.isValid()) {
      core::Symbol symbol;
      symbol.set_id(function + "/" + own);
      symbol.set_kind(core::SYMBOL_KIND_LOOP);
      symbol.set_name(keyword);
      symbol.set_owner(function);
      *symbol.mutable_location() = location(text, sources, files);
      TokenHash hash(sources, context.getLangOpts());
      hash.add(text);
      symbol.set_source_hash(hash.finish());
      loops_in[function].push_back(out.symbols.size());
      out.symbols.push_back(std::move(symbol));
    }
    unsigned inner = 0;
    if (const auto *range = llvm::dyn_cast<clang::CXXForRangeStmt>(s)) {
      // Its other children are made up by the compiler.
      loops(range->getInit(), function, own + ".", inner);
      loops(range->getRangeInit(), function, own + ".", inner);
      loops(range->getBody(), function, own + ".", inner);
    } else {
      for (const clang::Stmt *child : s->children())
        loops(child, function, own + ".", inner);
    }
  }

  // Types

  /// The name of a type that has fields a contract can refer to, or an empty
  /// string if it is seen as bytes only: unions, bit-fields, virtual bases and
  /// anything too large.
  std::string record_type(const clang::RecordDecl &record) {
    const auto *key = llvm::cast<clang::RecordDecl>(record.getCanonicalDecl());
    if (const auto found = record_names.find(key); found != record_names.end())
      return found->second;
    std::string &name = record_names[key];
    if (record.isInvalidDecl() || record.isDependentType() || record.isUnion())
      return name;

    const clang::ASTRecordLayout &layout = context.getASTRecordLayout(&record);
    core::TypeDef type;
    type.mutable_layout()->set_size(
        static_cast<uint64_t>(layout.getSize().getQuantity()));
    type.mutable_layout()->set_align(
        static_cast<uint64_t>(layout.getAlignment().getQuantity()));
    const auto field = [&](const std::string &field_name, uint64_t offset) {
      core::Field &added = *type.add_fields();
      added.set_name(field_name);
      added.set_offset(offset);
      return added.mutable_type();
    };
    if (const auto *c = llvm::dyn_cast<clang::CXXRecordDecl>(&record)) {
      if (c->getNumVBases())
        return name;
      if (layout.hasOwnVFPtr())
        field("(vtable)", 0)->mutable_ptr();
      for (const clang::CXXBaseSpecifier &base : c->bases()) {
        const auto *parent = base.getType()->getAsCXXRecordDecl();
        // An empty base takes no room and may share its address.
        if (parent->isEmpty())
          continue;
        if (!set_type(
                *field("(base " + base.getType().getAsString(policy) + ")",
                       static_cast<uint64_t>(
                           layout.getBaseClassOffset(parent).getQuantity())),
                base.getType()))
          return name;
      }
    }
    const std::vector<std::string> captured = captures(record);
    for (const clang::FieldDecl *f : record.fields()) {
      if (f->isBitField())
        return name;
      if (f->isZeroSize(context))
        continue;
      const uint64_t offset = layout.getFieldOffset(f->getFieldIndex()) / 8;
      if (f->isAnonymousStructOrUnion() && members(*f, offset, type))
        continue;
      const std::string field_name =
          f->getFieldIndex() < captured.size() ? captured[f->getFieldIndex()]
          : f->getName().empty()
              ? "(unnamed " + std::to_string(f->getFieldIndex()) + ")"
              : f->getName().str();
      if (!set_type(*field(field_name, offset), f->getType()))
        return name;
    }
    inherit(type);

    const clang::QualType canonical(context.getCanonicalTagType(&record));
    std::string mangled;
    {
      llvm::raw_string_ostream stream(mangled);
      mangler->mangleCanonicalTypeName(canonical, stream);
    }
    if (!record.isExternallyVisible())
      mangled += internal_suffix();
    type.set_name(mangled);
    type.set_source_name(record.getDeclName() ||
                                 record.getTypedefNameForAnonDecl()
                             ? canonical.getAsString(policy)
                             : "(unnamed)");
    out.types.push_back(std::move(type));
    return record_names[key] = mangled;
  }

  /// What a lambda captures, one name for each of its fields.
  static std::vector<std::string> captures(const clang::RecordDecl &record) {
    std::vector<std::string> names;
    if (is_lambda(&record))
      for (const clang::LambdaCapture &capture :
           llvm::cast<clang::CXXRecordDecl>(record).captures())
        names.push_back(capture.capturesThis() ? "(this)"
                        : capture.capturesVariable()
                            ? capture.getCapturedVar()->getName().str()
                            : "(size)");
    return names;
  }

  static bool has_field(const core::TypeDef &type, const std::string &name) {
    return llvm::any_of(type.fields(), [&](const core::Field &field) {
      return field.name() == name;
    });
  }

  /// Adds the members of an unnamed struct or union, which C++ names like those
  /// of the class around it. Those of a union share their bytes.
  bool members(const clang::FieldDecl &unnamed, uint64_t offset,
               core::TypeDef &type) {
    const clang::RecordDecl &inner = *unnamed.getType()->getAsRecordDecl();
    const clang::ASTRecordLayout &layout = context.getASTRecordLayout(&inner);
    core::TypeDef added;
    for (const clang::FieldDecl *f : inner.fields()) {
      if (f->isBitField())
        return false;
      if (f->isZeroSize(context))
        continue;
      const uint64_t at =
          offset + layout.getFieldOffset(f->getFieldIndex()) / 8;
      if (f->isAnonymousStructOrUnion() && members(*f, at, added))
        continue;
      core::Field &field = *added.add_fields();
      field.set_name(f->getName().str());
      field.set_offset(at);
      if (f->getName().empty() ||
          !set_type(*field.mutable_type(), f->getType()))
        return false;
    }
    type.mutable_fields()->MergeFrom(added.fields());
    return true;
  }

  /// Puts the fields of a base class in its place, where C++ finds them by
  /// their names too. A base stays whole if a name would come twice.
  void inherit(core::TypeDef &type) {
    core::TypeDef flat;
    for (int i = 0; i < type.fields_size(); ++i) {
      const core::Field &field = type.fields(i);
      const auto base =
          field.name().starts_with("(base ") && field.type().has_rec()
              ? llvm::find_if(out.types,
                              [&](const core::TypeDef &known) {
                                return known.name() == field.type().rec();
                              })
              : out.types.end();
      const bool clash =
          base == out.types.end() ||
          llvm::any_of(base->fields(), [&](const core::Field &inner) {
            return has_field(type, inner.name()) ||
                   has_field(flat, inner.name());
          });
      if (clash) {
        *flat.add_fields() = field;
        continue;
      }
      for (const core::Field &inner : base->fields()) {
        core::Field &added = *flat.add_fields();
        added = inner;
        added.set_offset(field.offset() + inner.offset());
      }
    }
    type.mutable_fields()->Swap(flat.mutable_fields());
  }

  bool set_type(core::Type &type, clang::QualType source) {
    source = source.getCanonicalType();
    const uint64_t size = static_cast<uint64_t>(
        source->isReferenceType()
            ? 8
            : context.getTypeSizeInChars(source).getQuantity());
    if (source->isPointerType() || source->isReferenceType() ||
        source->isNullPtrType()) {
      type.mutable_ptr();
      return true;
    }
    if (source->isBooleanType()) {
      type.mutable_bool_();
      return true;
    }
    if (source->isIntegralOrEnumerationType()) {
      type.set_bv(static_cast<uint32_t>(context.getTypeSize(source)));
      return true;
    }
    if (const auto *record = source->getAsRecordDecl()) {
      if (const std::string name = record_type(*record->getDefinition());
          !name.empty()) {
        type.set_rec(name);
        return true;
      }
    }
    if (size == 0 || size > largest_type)
      return false;
    type.set_mem(static_cast<uint32_t>(size));
    return true;
  }

  clang::ASTContext &context;
  const clang::SourceManager &sources;
  FileNames &files;
  TranslationUnit &out;
  clang::PrintingPolicy policy;
  std::unique_ptr<clang::MangleContext> mangler;
  std::map<std::string, unsigned> seen;
  std::map<const clang::Decl *, std::string> ids;
  /// By function, as indexes into the symbols.
  std::map<std::string, std::vector<size_t>> loops_in;
  std::map<const clang::RecordDecl *, std::string> record_names;
};

/// Reads the IR of a module as lines of text with their source lines.
class Lister {
public:
  Lister(const llvm::Module &module, const FileNames &files,
         TranslationUnit &out)
      : files(files), out(out), slots(&module) {}

  listing::Function function(const llvm::Function &f) {
    slots.incorporateFunction(f);
    variables.clear();
    for (const llvm::BasicBlock &block : f)
      for (const llvm::Instruction &i : block)
        for (const llvm::DbgVariableRecord &record :
             llvm::filterDbgVars(i.getDbgRecordRange()))
          if (record.isDbgDeclare())
            variables.try_emplace(record.getAddress(), record.getVariable());

    listing::Function result;
    for (const llvm::BasicBlock &block : f) {
      std::string label;
      llvm::raw_string_ostream stream(label);
      block.printAsOperand(stream, false, slots);
      result.add_lines()->set_text(label.substr(1) + ":");
      for (const llvm::Instruction &i : block)
        instruction(i, *result.add_lines());
    }
    return result;
  }

private:
  void instruction(const llvm::Instruction &i, listing::Line &line) {
    std::string text;
    llvm::raw_string_ostream stream(text);
    i.print(stream, slots);
    llvm::StringRef shown = llvm::StringRef(text).trim();
    // The source line says the same, and metadata numbers mean nothing here.
    shown = shown.substr(0, shown.rfind(", !dbg !"));
    std::string joined;
    for (llvm::StringRef part : llvm::split(shown, '\n'))
      joined += (joined.empty() ? "" : " ") + part.trim().str();
    line.set_text(joined);
    line.set_instruction(true);

    if (const llvm::DebugLoc &found = i.getDebugLoc();
        found && found.getLine() != 0) {
      place(line, *found);
      return;
    }
    // The compiler made it up. It gets the nearest source line, and a note
    // that says so.
    const llvm::DISubprogram *written = i.getFunction()->getSubprogram();
    if (!written) {
      line.set_note("in a function the compiler made up");
      return;
    }
    const auto *store = llvm::dyn_cast<llvm::StoreInst>(&i);
    if (const llvm::DILocalVariable *v = variable(&i)) {
      place(line, v->getFile(), v->getLine(), 0);
      line.set_note("storage of `" + v->getName().str() + "`");
    } else if (const llvm::DILocalVariable *saved =
                   store ? variable(store->getPointerOperand()) : nullptr;
               saved && &i.getFunction()->getEntryBlock() == i.getParent()) {
      place(line, saved->getFile(), saved->getLine(), 0);
      line.set_note("saves `" + saved->getName().str() + "` on entry");
    } else if (llvm::isa<llvm::AllocaInst>(i)) {
      if (const llvm::DILocation *use = first_use(i)) {
        place(line, *use);
        line.set_note("storage of a temporary first used here");
      } else {
        place(line, written->getFile(), written->getLine(), 0);
        line.set_note("storage only the compiler uses");
      }
    } else if (in_set_up(i)) {
      place(line, written->getFile(), written->getLine(), 0);
      line.set_note("part of the function's set-up");
    } else if (const llvm::DILocation *near = nearest(i)) {
      place(line, *near);
      line.set_note(llvm::isa<llvm::UncondBrInst>(i) ||
                            llvm::isa<llvm::CondBrInst>(i) ||
                            llvm::isa<llvm::PHINode>(i)
                        ? "implicit jump"
                    : llvm::isa<llvm::UnreachableInst>(i)
                        ? "the call before it does not return"
                        : "leads to clean-up code");
    } else {
      line.set_note("in a block with nothing from the source in it");
    }
  }

  /// The variable that lives at an address, if it is written in the source.
  /// `this` is not: it has no line.
  const llvm::DILocalVariable *variable(const llvm::Value *address) const {
    const auto found = variables.find(address);
    return found != variables.end() && found->second->getLine() ? found->second
                                                                : nullptr;
  }

  /// The first instruction, in the order they are written, that uses an
  /// address directly and has a source line.
  static const llvm::DILocation *first_use(const llvm::Instruction &address) {
    for (const llvm::BasicBlock &block : *address.getFunction())
      for (const llvm::Instruction &i : block)
        if (i.getDebugLoc() && i.getDebugLoc().getLine() &&
            llvm::is_contained(i.operand_values(), &address))
          return i.getDebugLoc().get();
    return nullptr;
  }

  /// The source line of the closest instruction in the same block that has one,
  /// earlier ones first.
  static const llvm::DILocation *nearest(const llvm::Instruction &i) {
    const auto usable = [](const llvm::Instruction *other) {
      return other->getDebugLoc() && other->getDebugLoc().getLine();
    };
    for (const auto *other = i.getPrevNode(); other;
         other = other->getPrevNode())
      if (usable(other))
        return other->getDebugLoc().get();
    for (const auto *other = i.getNextNode(); other;
         other = other->getNextNode())
      if (usable(other))
        return other->getDebugLoc().get();
    return nullptr;
  }

  /// Whether no instruction before this one in the entry block has a source
  /// line, so that none of the function's own code has run yet.
  static bool in_set_up(const llvm::Instruction &i) {
    const llvm::BasicBlock &entry = i.getFunction()->getEntryBlock();
    if (i.getParent() != &entry)
      return false;
    for (const llvm::Instruction &earlier : entry) {
      if (&earlier == &i)
        return true;
      if (earlier.getDebugLoc() && earlier.getDebugLoc().getLine())
        return false;
    }
    return false;
  }

  void place(listing::Line &line, const llvm::DILocation &found) {
    place(line, found.getFile(), found.getLine(), found.getColumn());
  }

  void place(listing::Line &line, const llvm::DIFile *file, unsigned number,
             unsigned column) {
    llvm::SmallString<256> path(file->getFilename());
    if (!llvm::sys::path::is_absolute(path)) {
      path = file->getDirectory();
      llvm::sys::path::append(path, file->getFilename());
    }
    llvm::sys::path::remove_dots(path, true);
    auto [index, added] = file_indexes.try_emplace(path.str().str(), 0);
    if (added) {
      out.files.push_back(files.name(path.str()));
      index->second = static_cast<uint32_t>(out.files.size());
    }
    line.set_file(index->second);
    line.set_line(number);
    line.set_column(column);
  }

  const FileNames &files;
  TranslationUnit &out;
  llvm::ModuleSlotTracker slots;
  std::map<const llvm::Value *, const llvm::DILocalVariable *> variables;
  std::map<std::string, uint32_t> file_indexes;
};

/// What the translator needs to know about a function's declaration.
FunctionInfo describe(const clang::FunctionDecl *decl,
                      const llvm::Function &compiled, Reader &reader,
                      const clang::PrintingPolicy &policy, FileNames &files) {
  FunctionInfo info;
  llvm::raw_string_ostream name(info.name);
  decl->getNameForDiagnostic(name, policy, true);
  const clang::FunctionDecl *source = source_function(decl);
  const clang::FunctionDecl *definition = nullptr;
  if (source->hasBody(definition))
    source = definition;
  info.symbol = reader.symbol_id(source);
  if (info.symbol.empty() && definition)
    info.symbol = reader.implicit(*source);
  // Its definition may be in another file of the project, which is known once
  // all of them are read.
  if (info.symbol.empty() && !definition)
    info.symbol = usr(*source);
  const clang::ASTContext &context = source->getASTContext();
  if (const clang::CharSourceRange range =
          written_range(source->getSourceRange(), context.getSourceManager(),
                        context.getLangOpts());
      range.isValid())
    info.location = location(range, context.getSourceManager(), files);
  info.returns_class = decl->getReturnType()->isRecordType();
  const Passing passed = passing(*decl, compiled);
  for (const Passing::Parameter &p : passed.parameters) {
    FunctionInfo::Parameter one{
        p.name, p.small ? reader.small(*p.small) : std::nullopt, p.in_memory};
    if (auto type = p.object ? reader.held(*p.object) : std::nullopt) {
      using What = Passing::Parameter::What;
      core::Refers &refers = one.refers.emplace();
      *refers.mutable_type() = std::move(*type);
      refers.set_what(p.what == What::Object  ? core::REFERRED_OBJECT
                      : p.what == What::Place ? core::REFERRED_PLACE
                                              : core::REFERRED_RESULT);
      if (p.carried)
        one.carried = size_of(*p.object, context);
    }
    info.parameters.push_back(std::move(one));
  }
  info.loops = reader.loops_of(info.symbol);
  if (passed.result)
    info.small_result = reader.small(*passed.result);
  if (passed.carried_result)
    if (auto type = reader.held(*passed.carried_result)) {
      FunctionInfo::Carried &result = info.carried_result.emplace();
      *result.refers.mutable_type() = std::move(*type);
      result.refers.set_what(core::REFERRED_RESULT);
      result.size = size_of(*passed.carried_result, context);
    }
  info.unchecked = decl->hasAttr<clang::NoSanitizeAttr>() ||
                   source->hasAttr<clang::NoSanitizeAttr>();
  info.has_open_enum =
      llvm::any_of(decl->parameters(), [](const clang::ParmVarDecl *p) {
        const auto *e = p->getType()->getAsEnumDecl();
        return e && !e->isFixed();
      });
  return info;
}

/// Translates the functions of the project that a file has code for.
void translate_all(llvm::Module &module, const FunctionInfos &infos,
                   core::View view, clang::ASTContext &context,
                   const std::vector<Root> &roots, TranslationUnit &out) {
  FileNames files(context.getSourceManager(), roots);
  SourceMap sources(context.getSourceManager(), context.getLangOpts(), files,
                    out.source_map);
  // The code of a release build stays as it is, since facts are about that.
  if (view == core::VIEW_SAFETY)
    for (const llvm::Function *f :
         name_virtual_calls(module, infos.virtual_calls))
      if (const auto info = infos.find(f->getName().str());
          info != infos.end() && !info->second.symbol.empty())
        out.translated.push_back(translate(*f, infos, sources, view));
  std::vector<llvm::Function *> wanted;
  for (llvm::Function &f : module) {
    const auto info = infos.find(f.getName().str());
    // Only functions of the project have a symbol.
    if (!f.isDeclaration() && info != infos.end() &&
        !info->second.symbol.empty())
      wanted.push_back(&f);
  }
  CodeHasher hasher(module);
  for (llvm::Function *f : wanted) {
    if (view == core::VIEW_SAFETY)
      write_out_made_loops(*f);
    TranslatedFunction made = translate(*f, infos, sources, view);
    if (view == core::VIEW_CONTRACT)
      if (const auto hash = hasher.hash(*f))
        made.program.set_build_hash(std::string(hash->begin(), hash->end()));
    out.translated.push_back(std::move(made));
  }
}

/// Makes the changes that facts allow, and translates what comes out.
void translate_changed(llvm::Module &module, FunctionInfos infos,
                       clang::ASTContext &context,
                       const std::vector<Root> &roots, TranslationUnit &out) {
  facts::v1::Facts &facts = out.facts;
  // By the number in the facts file.
  std::map<uint32_t, const TranslatedFunction *> found;
  for (int n = 0; n < facts.code_size(); ++n) {
    facts::v1::Code &code = *facts.mutable_code(n);
    for (const auto &[mangled, info] : infos)
      if (info.instance == code.instance())
        code.set_name(mangled);
    for (const TranslatedFunction &f : out.translated)
      if (f.program.view() == core::VIEW_CONTRACT &&
          f.info.instance == code.instance() &&
          f.program.build_hash() == code.build_hash())
        found[static_cast<uint32_t>(n) + 1] = &f;
  }
  const auto fill_calls = [&](const TranslatedFunction *f, auto &calls) {
    for (facts::v1::Call &call : calls)
      if (const auto at =
              f ? f->call_numbers.find({call.block(), call.statement()})
                : decltype(f->call_numbers.end()){};
          f && at != f->call_numbers.end()) {
        call.set_block_number(at->second.first);
        call.set_instruction_number(at->second.second);
      }
  };
  const auto of = [&](uint32_t code) {
    const auto f = found.find(code);
    return f == found.end() ? nullptr : f->second;
  };
  for (facts::v1::Copy &copy : *facts.mutable_copies()) {
    const TranslatedFunction *f = of(copy.code());
    fill_calls(f, *copy.mutable_calls());
    for (facts::v1::Never &never : *copy.mutable_never())
      if (f && f->block_numbers.contains(never.block()))
        never.set_block_number(f->block_numbers.at(never.block()));
  }
  for (facts::v1::Caller &caller : *facts.mutable_callers())
    fill_calls(of(caller.code()), *caller.mutable_calls());

  const Applied applied = apply(module, facts, Mode::Fill);
  FileNames files(context.getSourceManager(), roots);
  SourceMap sources(context.getSourceManager(), context.getLangOpts(), files,
                    out.source_map);
  // All names first, since the copies call each other.
  for (const int n : applied.copies) {
    const facts::v1::Copy &copy = facts.copies(n);
    FunctionInfo info =
        infos.at(facts.code(static_cast<int>(copy.code()) - 1).name());
    info.instance = copy.name();
    infos[copy.name()] = std::move(info);
  }
  const auto add = [&](const std::string &name, const std::string &hash) {
    out.translated.push_back(translate(*module.getFunction(name), infos,
                                       sources, core::VIEW_CONTRACT));
    out.translated.back().program.set_build_hash(hash);
    out.translated.back().changed = true;
  };
  for (const int n : applied.copies)
    add(facts.copies(n).name(), facts.copies(n).build_hash());
  for (const int n : applied.callers) {
    const facts::v1::Caller &caller = facts.callers(n);
    const facts::v1::Code &code =
        facts.code(static_cast<int>(caller.code()) - 1);
    infos.at(code.name()).instance = code.instance() + ".stemma";
    add(code.name(), caller.changed_hash());
    infos.at(code.name()).instance = code.instance();
  }
}

} // namespace

std::string instance_id(const llvm::Function &function,
                        const std::string &main_file) {
  const std::string mangled = function.getName().str();
  return function.hasLocalLinkage() ? mangled + " in " + main_file : mangled;
}

TranslationUnit read_translation_unit(const CompileCommand &command,
                                      const std::vector<Root> &roots,
                                      bool translated, bool release,
                                      const facts::v1::Facts &facts) {
  TranslationUnit out;
  out.facts = facts;
  FunctionInfos infos;
  std::string errors = compile(
      command, {},
      [&](clang::ASTContext &context, clang::CodeGenerator &generator,
          llvm::Module &module) {
        const clang::TargetInfo &target = context.getTargetInfo();
        out.target = target.getTriple().str();
        out.little_endian = target.isLittleEndian();
        out.pointer_width = static_cast<unsigned>(
            target.getPointerWidth(clang::LangAS::Default));

        FileNames files(context.getSourceManager(), roots);
        Reader reader(context, files, out);
        reader.TraverseDecl(context.getTranslationUnitDecl());

        const std::string main_file =
            files.name(context.getSourceManager().getMainFileID());
        infos.exceptions = context.getLangOpts().CXXExceptions;
        Lister lister(module, files, out);
        clang::PrintingPolicy policy = context.getPrintingPolicy();
        policy.TerseOutput = true;
        for (const llvm::Function &f : module) {
          FunctionInfo info;
          const std::string mangled = f.getName().str();
          if (const auto *decl = llvm::dyn_cast_or_null<clang::FunctionDecl>(
                  generator.GetDeclForMangledName(mangled)))
            info = describe(decl, f, reader, policy, files);
          info.instance = instance_id(f, main_file);
          infos[mangled] = info;
          if (f.isDeclaration())
            continue;
          ::stemma::listing::v0::Function result = lister.function(f);
          result.set_instance(info.instance);
          result.set_name(info.name.empty() ? mangled : info.name);
          result.set_symbol(info.symbol);
          out.functions.push_back(std::move(result));
        }
        std::map<std::string, const clang::CXXMethodDecl *> named;
        infos.virtual_calls = find_virtual_calls(context, named);
        for (const auto &[call, mangled] :
             match_virtual_calls(module, infos.virtual_calls)) {
          if (infos.contains(mangled))
            continue;
          // Only to look at: the code itself stays as it is.
          llvm::Function *seen = declared_by(*call, mangled, nullptr);
          const clang::CXXMethodDecl *method = named.at(mangled);
          FunctionInfo info = describe(method, *seen, reader, policy, files);
          info.instance = method->isExternallyVisible()
                              ? mangled
                              : mangled + " in " + main_file;
          infos[mangled] = std::move(info);
          delete seen;
        }
        // Last, since it can lay out types the code generator never needed.
        reader.types();
        if (release)
          translate_all(module, infos, ::stemma::core::v1::VIEW_CONTRACT,
                        context, roots, out);
        if (release && facts.callers_size())
          translate_changed(module, infos, context, roots, out);
      });
  if (errors.empty() && translated)
    errors =
        compile(command, safety_flags,
                [&](clang::ASTContext &context, clang::CodeGenerator &,
                    llvm::Module &module) {
                  translate_all(module, infos, ::stemma::core::v1::VIEW_SAFETY,
                                context, roots, out);
                });
  if (!errors.empty()) {
    out = {};
    out.errors = errors;
  }
  return out;
}

} // namespace stemma
