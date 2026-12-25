#pragma once

#include <optional>
#include <string>
#include <vector>

#include <clang/AST/Decl.h>
#include <llvm/IR/Function.h>

namespace stemma {

/// A class that holds nothing but integers and pointers and fits in two
/// registers. Clang passes and returns such a class as one integer, a pair of
/// them, or a pointer, in the byte order of memory. Its bits outside the fields
/// have no defined value.
struct SmallClass {
  struct Field {
    std::string name;
    /// In bits.
    unsigned offset, width;
    bool pointer;
  };
  /// The name of its record type in the package.
  std::string type;
  std::vector<Field> fields;
  /// In bits.
  unsigned size = 0;
};

/// The class if it is a small one, without the name of its record type.
std::optional<SmallClass> small_class(clang::QualType type,
                                      const clang::ASTContext &context);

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
  };
  /// One for each parameter of the compiled function, or none if they do not
  /// match those in the source.
  std::vector<Parameter> parameters;
  std::optional<clang::QualType> result;
};
Passing passing(const clang::FunctionDecl &declared,
                const llvm::Function &compiled);

} // namespace stemma
