#pragma once

#include <optional>
#include <string>
#include <vector>

#include <clang/AST/Decl.h>
#include <llvm/IR/Function.h>

namespace stemma {

/// A class that holds nothing but integers, truth values, enumerations,
/// pointers and other such classes, and fits in two registers. Clang passes and
/// returns such a class as one integer, a pair of them, or a pointer, in the
/// byte order of memory. Its bits outside the fields have no defined value.
struct SmallClass {
  /// A class inside of it that a field is part of.
  struct Within {
    /// Of the member that holds it.
    std::string name;
    const clang::RecordDecl *declared;
    /// The name of its record type in the package.
    std::string type;
  };
  struct Field {
    std::string name;
    /// In bits.
    unsigned offset, width;
    bool pointer;
    /// A `bool`, for which not every pattern of bits is a value.
    bool truth;
    clang::QualType type;
    /// From the outside in.
    std::vector<Within> within;
  };
  /// The name of its record type in the package.
  std::string type;
  /// Those of classes inside of it take the place of the member.
  std::vector<Field> fields;
  /// In bits.
  unsigned size = 0;
};

/// The class if it is a small one, without the names of record types.
std::optional<SmallClass> small_class(clang::QualType type,
                                      const clang::ASTContext &context);

/// All in bytes. The padding at the end does not count as data, and need not be
/// copied.
struct ClassSize {
  uint64_t size, data, align;
};

ClassSize size_of(clang::QualType type, const clang::ASTContext &context);

/// How a function takes its parameters.
struct Passing {
  struct Parameter {
    std::string name;
    std::optional<clang::QualType> small;
    /// It is a class, and what is passed is where the caller has put a copy.
    bool in_memory = false;
    /// What a reference or `this` refers to, or the result that belongs where
    /// the pointer points.
    std::optional<clang::QualType> object = std::nullopt;
    enum class What { Object, Place, Result } what = What::Object;
    /// It is a class in registers that is no small one in the sense above, such
    /// as one with a base or a union. In Core, a pointer to a copy is passed.
    bool carried = false;
  };
  /// One for each parameter of the compiled function, or none if they do not
  /// match those in the source.
  std::vector<Parameter> parameters;
  std::optional<clang::QualType> result;
  /// The same for a result that would have to be such a copy.
  std::optional<clang::QualType> carried_result;
};
Passing passing(const clang::FunctionDecl &declared,
                const llvm::Function &compiled);

} // namespace stemma
