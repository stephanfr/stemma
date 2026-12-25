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

} // namespace

std::optional<SmallClass> small_class(clang::QualType type,
                                      const clang::ASTContext &context) {
  const auto *record =
      type.isNull() ? nullptr : type.getCanonicalType()->getAsCXXRecordDecl();
  record = record ? record->getDefinition() : nullptr;
  if (!record || record->isInvalidDecl() || record->isUnion() ||
      record->isLambda() || record->getNumBases() || record->isDynamicClass() ||
      type.isVolatileQualified() || !record->isTriviallyCopyable() ||
      !record->canPassInRegisters())
    return std::nullopt;
  const clang::ASTRecordLayout &layout = context.getASTRecordLayout(record);
  SmallClass result;
  const auto size = 8 * layout.getSize().getQuantity();
  if (size > 2 * register_width)
    return std::nullopt;
  result.size = static_cast<unsigned>(size);
  for (const clang::FieldDecl *field : record->fields()) {
    const clang::QualType held = field->getType().getCanonicalType();
    const auto *builtin = held->getAs<clang::BuiltinType>();
    const bool pointer = held->isPointerType() || held->isReferenceType();
    // Not every pattern of bits is a `bool`.
    if (!(pointer || (builtin && builtin->isInteger())) ||
        held->isBooleanType() || held.isVolatileQualified() ||
        field->isBitField() || field->getName().empty())
      return std::nullopt;
    result.fields.push_back(
        {field->getName().str(),
         static_cast<unsigned>(layout.getFieldOffset(field->getFieldIndex())),
         pointer ? register_width
                 : static_cast<unsigned>(context.getTypeSize(held)),
         pointer});
  }
  if (result.fields.empty())
    return std::nullopt;
  return result;
}

Passing passing(const clang::FunctionDecl &declared,
                const llvm::Function &compiled) {
  Passing result;
  const clang::ASTContext &context = declared.getASTContext();
  if (in_registers(declared.getReturnType(), *compiled.getReturnType(),
                   compiled.hasRetAttribute(llvm::Attribute::NoUndef), context))
    result.result = declared.getReturnType();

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
                     arg.hasAttribute(llvm::Attribute::NoUndef), context))
      passed.small = param.getType();
    else
      passed.in_memory =
          param.getType()->isRecordType() && arg.getType()->isPointerTy();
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
