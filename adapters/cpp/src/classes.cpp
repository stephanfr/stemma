#include "classes.h"

#include <clang/AST/ASTContext.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/RecordLayout.h>
#include <clang/Basic/TargetInfo.h>

namespace stemma {

namespace {

constexpr unsigned register_width = 64;

/// How many bits of a class the compiled type carries, or 0 if it is not one
/// that Clang passes classes in.
uint64_t carried(const llvm::Type &compiled) {
  if (compiled.isPointerTy())
    return register_width;
  if (compiled.isIntegerTy() && compiled.getIntegerBitWidth() <= register_width)
    return compiled.getIntegerBitWidth();
  const auto *pair = llvm::dyn_cast<llvm::ArrayType>(&compiled);
  return pair && pair->getNumElements() == 2 &&
                 pair->getElementType()->isIntegerTy(register_width)
             ? 2 * register_width
             : 0;
}

/// Whether Clang passes the class in registers. Other targets have other
/// rules, so there every class stays a gap.
bool in_registers(clang::QualType type, const llvm::Type &compiled,
                  bool must_have_value, const clang::ASTContext &context) {
  if (!context.getTargetInfo().getTriple().isAArch64() ||
      !context.getTargetInfo().isLittleEndian() || must_have_value)
    return false;
  const auto small = small_class(type, context);
  if (!small || small->fields.back().offset + small->fields.back().width >
                    carried(compiled))
    return false;
  return !compiled.isPointerTy() ||
         (small->fields.size() == 1 && small->fields[0].pointer);
}

/// Whether it passes any other class in registers.
bool is_carried(clang::QualType type, const llvm::Type &compiled,
                bool must_have_value, const clang::ASTContext &context) {
  const auto *record = type.getCanonicalType()->getAsCXXRecordDecl();
  return context.getTargetInfo().getTriple().isAArch64() &&
         context.getTargetInfo().isLittleEndian() && !must_have_value &&
         record && record->canPassInRegisters() &&
         !type.isVolatileQualified() && !compiled.isPointerTy() &&
         context.getTypeSize(type) <= carried(compiled);
}

/// Adds the fields of a class that starts so many bits after the whole one.
/// Returns false if it holds anything else.
bool add_fields(const clang::CXXRecordDecl *record, unsigned start,
                const std::vector<SmallClass::Within> &within,
                const clang::ASTContext &context, SmallClass &result) {
  record = record ? record->getDefinition() : nullptr;
  if (!record || record->isInvalidDecl() || record->isUnion() ||
      record->isLambda() || record->getNumBases() || record->isDynamicClass() ||
      !record->isTriviallyCopyable() || record->field_empty())
    return false;
  const clang::ASTRecordLayout &layout = context.getASTRecordLayout(record);
  for (const clang::FieldDecl *field : record->fields()) {
    const clang::QualType held = field->getType().getCanonicalType();
    if (held.isVolatileQualified() || field->isBitField() ||
        field->getName().empty())
      return false;
    const unsigned offset =
        start +
        static_cast<unsigned>(layout.getFieldOffset(field->getFieldIndex()));
    if (const auto *inner = held->getAsCXXRecordDecl()) {
      std::vector<SmallClass::Within> path = within;
      path.push_back({field->getName().str(), inner->getDefinition(), ""});
      if (!add_fields(inner, offset, path, context, result))
        return false;
      continue;
    }
    const auto *builtin = held->getAs<clang::BuiltinType>();
    const auto *named = held->getAsEnumDecl();
    const bool pointer = held->isPointerType() || held->isReferenceType();
    // Without a fixed type, not every pattern of bits is an enumeration's.
    if (!pointer && !(builtin && builtin->isInteger()) &&
        !(named && named->isFixed() &&
          !named->getIntegerType()->isBooleanType()))
      return false;
    result.fields.push_back(
        {field->getName().str(), offset,
         pointer ? register_width
                 : static_cast<unsigned>(context.getTypeSize(held)),
         pointer, held->isBooleanType(), field->getType(), within});
  }
  return true;
}

} // namespace

std::optional<SmallClass> small_class(clang::QualType type,
                                      const clang::ASTContext &context) {
  const auto *record =
      type.isNull() ? nullptr : type.getCanonicalType()->getAsCXXRecordDecl();
  record = record ? record->getDefinition() : nullptr;
  if (!record || record->isInvalidDecl() || type.isVolatileQualified() ||
      !record->canPassInRegisters())
    return std::nullopt;
  const auto size =
      8 * context.getASTRecordLayout(record).getSize().getQuantity();
  if (size > 2 * register_width)
    return std::nullopt;
  SmallClass result;
  result.size = static_cast<unsigned>(size);
  if (!add_fields(record, 0, {}, context, result))
    return std::nullopt;
  return result;
}

ClassSize size_of(clang::QualType type, const clang::ASTContext &context) {
  const auto bytes = [](clang::CharUnits n) {
    return static_cast<uint64_t>(n.getQuantity());
  };
  return {bytes(context.getTypeSizeInChars(type)),
          bytes(context.getTypeInfoDataSizeInChars(type).Width),
          bytes(context.getTypeAlignInChars(type))};
}

Passing passing(const clang::FunctionDecl &declared,
                const llvm::Function &compiled) {
  Passing result;
  const clang::ASTContext &context = declared.getASTContext();
  if (in_registers(declared.getReturnType(), *compiled.getReturnType(),
                   compiled.hasRetAttribute(llvm::Attribute::NoUndef), context))
    result.result = declared.getReturnType();
  else if (is_carried(declared.getReturnType(), *compiled.getReturnType(),
                      compiled.hasRetAttribute(llvm::Attribute::NoUndef),
                      context))
    result.carried_result = declared.getReturnType();

  const unsigned first =
      compiled.arg_size() && compiled.getArg(0)->hasStructRetAttr();
  const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(&declared);
  const unsigned hidden = method && method->isInstance() &&
                          !method->isExplicitObjectMemberFunction();
  if (compiled.arg_size() != declared.getNumParams() + hidden + first)
    return result;
  using What = Passing::Parameter::What;
  if (first)
    result.parameters.push_back({"(result)", std::nullopt, false,
                                 declared.getReturnType(), What::Result});
  // An object that is being made has no value yet.
  if (hidden)
    result.parameters.push_back(
        {"this", std::nullopt, false,
         clang::QualType(context.getCanonicalTagType(method->getParent())),
         llvm::isa<clang::CXXConstructorDecl>(method) ? What::Place
                                                      : What::Object});
  for (unsigned i = 0; i < declared.getNumParams(); ++i) {
    const clang::ParmVarDecl &param = *declared.getParamDecl(i);
    const llvm::Argument &arg = *compiled.getArg(i + hidden + first);
    Passing::Parameter passed{param.getName().str(), std::nullopt, false};
    if (in_registers(param.getType(), *arg.getType(),
                     arg.hasAttribute(llvm::Attribute::NoUndef), context)) {
      passed.small = param.getType();
    } else if (param.getType()->isRecordType() &&
               arg.getType()->isPointerTy()) {
      passed.in_memory = true;
      passed.object = param.getType();
    } else if (is_carried(param.getType(), *arg.getType(),
                          arg.hasAttribute(llvm::Attribute::NoUndef),
                          context)) {
      passed.carried = true;
      passed.object = param.getType();
    }
    if (const auto *reference =
            param.getType()->getAs<clang::ReferenceType>()) {
      const clang::QualType object = reference->getPointeeType();
      if (object->isObjectType() && !object->isIncompleteType() &&
          !object.isVolatileQualified())
        passed.object = object;
    }
    result.parameters.push_back(std::move(passed));
  }
  return result;
}

} // namespace stemma
