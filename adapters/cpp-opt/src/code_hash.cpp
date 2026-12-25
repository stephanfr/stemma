#include "code_hash.h"

#include <set>
#include <string>

#include <llvm/IR/Constants.h>
#include <llvm/IR/DebugInfo.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Metadata.h>
#include <llvm/IR/Operator.h>
#include <llvm/Support/SHA256.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Transforms/Utils/Cloning.h>

namespace stemma {

namespace {

/// Writes out a function so that two texts are equal only if the code is.
class Writer {
public:
  Writer(llvm::raw_ostream &out, llvm::ModuleSlotTracker &slots)
      : out(out), slots(slots) {}

  /// `copy` has no names, and loses its attributes and metadata here.
  bool function(const llvm::Function &f, llvm::Function &copy) {
    out << "function " << f.getName() << " type " << *f.getFunctionType()
        << " convention " << f.getCallingConv() << " linkage " << f.getLinkage()
        << " alignment " << f.getAlign().valueOrOne().value() << " section "
        << f.getSection() << "\n";
    if (f.hasPersonalityFn()) {
      out << "personality ";
      constant(*f.getPersonalityFn());
      out << "\n";
    }
    if (f.hasGC() || f.hasPrefixData() || f.hasPrologueData())
      return false;
    attributes(f.getAttributes());
    slots.incorporateFunction(copy);
    for (const llvm::BasicBlock &block : copy)
      if (block.hasAddressTaken())
        return false;
    for (llvm::BasicBlock &block : copy) {
      out << "block\n";
      for (llvm::Instruction &i : block)
        if (!instruction(i))
          return false;
    }
    rest();
    return true;
  }

private:
  bool instruction(llvm::Instruction &i) {
    llvm::SmallVector<std::pair<unsigned, llvm::MDNode *>> attached;
    i.getAllMetadataOtherThanDebugLoc(attached);
    i.dropUnknownNonDebugMetadata();
    i.setDebugLoc({});
    llvm::AttributeList described;
    if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i)) {
      described = call->getAttributes();
      call->setAttributes({});
      if (llvm::any_of(call->args(), [](const llvm::Use &arg) {
            return llvm::isa<llvm::MetadataAsValue>(arg);
          }))
        return false;
    }
    // LLVM's own text has every flag. Numbers of attributes and metadata,
    // which mean nothing outside of this file, are what was taken off.
    i.print(out, slots);
    out << "\n";
    attributes(described);
    for (const auto &[kind, node] : attached) {
      out << "metadata " << kind << " ";
      metadata(node);
      out << "\n";
    }
    type(i.getType());
    if (const auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i))
      type(a->getAllocatedType());
    if (const auto *moved = llvm::dyn_cast<llvm::GetElementPtrInst>(&i))
      type(moved->getSourceElementType());
    for (const llvm::Value *operand : i.operand_values()) {
      type(operand->getType());
      if (const auto *c = llvm::dyn_cast<llvm::Constant>(operand))
        refers(*c);
    }
    return true;
  }

  void attributes(const llvm::AttributeList &all) {
    for (const unsigned index : all.indexes())
      if (all.hasAttributesAtIndex(index))
        out << "attributes " << index << " "
            << all.getAsString(index, /*InAttrGrp=*/true) << "\n";
  }

  void metadata(const llvm::Metadata *node) {
    // Only in builds with debug information, inside of what describes loops.
    if (llvm::isa_and_nonnull<llvm::DINode, llvm::DILocation>(node))
      return;
    if (!node) {
      out << "null ";
    } else if (const auto *s = llvm::dyn_cast<llvm::MDString>(node)) {
      out << s->getLength() << ":" << s->getString() << " ";
    } else if (const auto *c = llvm::dyn_cast<llvm::ConstantAsMetadata>(node)) {
      constant(*c->getValue());
      out << " ";
    } else if (const auto *all = llvm::dyn_cast<llvm::MDNode>(node)) {
      if (!open.insert(all).second) {
        out << "above ";
        return;
      }
      out << "( ";
      for (const llvm::MDOperand &part : all->operands())
        metadata(part);
      out << ") ";
      open.erase(all);
    } else {
      out << "other " << node->getMetadataID() << " ";
    }
  }

  void constant(const llvm::Constant &c) {
    c.printAsOperand(out, true, slots);
    refers(c);
  }

  void type(llvm::Type *t) {
    if (types.insert(t).second)
      new_types.push_back(t);
  }

  void refers(const llvm::Constant &c) {
    if (!constants.insert(&c).second)
      return;
    new_constants.push_back(&c);
  }

  /// What the code only names: classes, and the contents of constants.
  void rest() {
    for (size_t n = 0; n < new_constants.size(); ++n) {
      const llvm::Constant &c = *new_constants[n];
      if (const auto *global = llvm::dyn_cast<llvm::GlobalVariable>(&c)) {
        type(global->getValueType());
        out << "global " << global->getName() << " " << global->isThreadLocal()
            << global->isConstant() << " alignment "
            << global->getAlign().valueOrOne().value() << " "
            << *global->getValueType();
        if (global->isConstant() && global->hasInitializer()) {
          out << " ";
          constant(*global->getInitializer());
        }
        out << "\n";
        continue;
      }
      if (const auto *address = llvm::dyn_cast<llvm::GEPOperator>(&c))
        type(address->getSourceElementType());
      if (!llvm::isa<llvm::Function>(c))
        for (const llvm::Use &part : c.operands())
          if (const auto *inner = llvm::dyn_cast<llvm::Constant>(part))
            refers(*inner);
    }
    for (size_t n = 0; n < new_types.size(); ++n) {
      llvm::Type *t = new_types[n];
      if (const auto *made = llvm::dyn_cast<llvm::StructType>(t);
          made && made->hasName()) {
        out << "type ";
        t->print(out);
        out << "\n";
      }
      for (llvm::Type *part : t->subtypes())
        type(part);
    }
  }

  llvm::raw_ostream &out;
  llvm::ModuleSlotTracker &slots;
  std::set<const llvm::MDNode *> open;
  // In the order they are met, so that the text is the same each time.
  std::set<llvm::Type *> types;
  std::vector<llvm::Type *> new_types;
  std::set<const llvm::Constant *> constants;
  std::vector<const llvm::Constant *> new_constants;
};

} // namespace

CodeHasher::~CodeHasher() {
  for (llvm::Function *copy : copies)
    copy->eraseFromParent();
}

std::optional<CodeHash> CodeHasher::hash(llvm::Function &function) {
  if (function.isDeclaration())
    return std::nullopt;
  llvm::ValueToValueMapTy same;
  llvm::Function *copy = llvm::CloneFunction(&function, same);
  copies.push_back(copy);
  llvm::stripDebugInfo(*copy);
  for (llvm::Argument &a : copy->args())
    a.setName("");
  for (llvm::BasicBlock &block : *copy) {
    block.setName("");
    for (llvm::Instruction &i : block)
      i.setName("");
  }

  std::string text;
  llvm::raw_string_ostream out(text);
  out << "stemma code 1 " << module.getTargetTriple().str() << " "
      << module.getDataLayoutStr() << "\n";
  if (!Writer(out, slots).function(function, *copy))
    return std::nullopt;
  llvm::SHA256 sha;
  sha.update(text);
  return sha.final();
}

} // namespace stemma
