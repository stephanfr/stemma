#include "classes.h"

#include <clang/AST/ASTContext.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/RecordLayout.h>
#include <clang/Basic/TargetInfo.h>

namespace stemma {

namespace {

constexpr unsigned register_width = 64;

/// Whether Clang passes the class as an integer. Other targets have other
/// rules, so there every class stays a gap.
bool as_integer(clang::QualType type, const llvm::Type &compiled,
                bool must_have_value, const clang::ASTContext &context) {
  if (!context.getTargetInfo().getTriple().isAArch64() ||
      !context.getTargetInfo().isLittleEndian() || must_have_value ||
      !compiled.isIntegerTy() || compiled.getIntegerBitWidth() > register_width)
    return false;
  const auto small = small_class(type, context);
  return small && small->fields.back().offset + small->fields.back().width <=
                      compiled.getIntegerBitWidth();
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
  if (size > register_width)
    return std::nullopt;
  result.size = static_cast<unsigned>(size);
  for (const clang::FieldDecl *field : record->fields()) {
    const clang::QualType held = field->getType().getCanonicalType();
    const auto *builtin = held->getAs<clang::BuiltinType>();
    // Not every pattern of bits is a `bool`.
    if (!builtin || !builtin->isInteger() || held->isBooleanType() ||
        held.isVolatileQualified() || field->isBitField() ||
        field->getName().empty())
      return std::nullopt;
    result.fields.push_back(
        {field->getName().str(),
         static_cast<unsigned>(layout.getFieldOffset(field->getFieldIndex())),
         static_cast<unsigned>(context.getTypeSize(held))});
  }
  if (result.fields.empty())
    return std::nullopt;
  return result;
}

Passing passing(const clang::FunctionDecl &declared,
                const llvm::Function &compiled) {
  Passing result;
  const clang::ASTContext &context = declared.getASTContext();
  if (as_integer(declared.getReturnType(), *compiled.getReturnType(),
                 compiled.hasRetAttribute(llvm::Attribute::NoUndef), context))
    result.result = declared.getReturnType();

  const auto *method = llvm::dyn_cast<clang::CXXMethodDecl>(&declared);
  const unsigned hidden = method && method->isInstance() &&
                          !method->isExplicitObjectMemberFunction();
  if (compiled.arg_size() != declared.getNumParams() + hidden)
    return result;
  if (hidden)
    result.parameters.push_back({"this", std::nullopt});
  for (unsigned i = 0; i < declared.getNumParams(); ++i) {
    const clang::ParmVarDecl &param = *declared.getParamDecl(i);
    const llvm::Argument &arg = *compiled.getArg(i + hidden);
    Passing::Parameter passed{param.getName().str(), std::nullopt};
    if (as_integer(param.getType(), *arg.getType(),
                   arg.hasAttribute(llvm::Attribute::NoUndef), context))
      passed.small = param.getType();
    result.parameters.push_back(std::move(passed));
  }
  return result;
}

} // namespace stemma
