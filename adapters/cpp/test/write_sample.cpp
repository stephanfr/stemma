// Writes the package that tests/core/sample.core describes.
//
// This is written by hand on purpose. If it were generated from the text, or
// the text from it, a mistake shared by both could not be noticed.

#include <cstdint>
#include <cstdio>
#include <exception>
#include <initializer_list>
#include <string>
#include <utility>

#include "core.pb.h"
#include "package_writer.h"

using namespace stemma::core::v1;

namespace {

Type simple(void (*set)(Type &)) {
  Type type;
  set(type);
  return type;
}
const Type unit_t = simple([](Type &t) { t.mutable_unit(); });
const Type bool_t = simple([](Type &t) { t.mutable_bool_(); });
const Type int_t = simple([](Type &t) { t.mutable_int_(); });
const Type ptr_t = simple([](Type &t) { t.mutable_ptr(); });
const Type ref_t = simple([](Type &t) { t.mutable_ref(); });

Type bv_t(uint32_t width) {
  Type type;
  type.set_bv(width);
  return type;
}
Type mem_t(uint32_t bytes) {
  Type type;
  type.set_mem(bytes);
  return type;
}
Type seq_t(const Type &element) {
  Type type;
  *type.mutable_seq() = element;
  return type;
}
Type rec_t(const char *name) {
  Type type;
  type.set_rec(name);
  return type;
}

Expr op(Op code, std::initializer_list<Expr> args = {},
        std::initializer_list<uint32_t> index = {}) {
  Expr e;
  e.set_op(code);
  for (const Expr &arg : args)
    *e.add_args() = arg;
  for (uint32_t i : index)
    e.add_index(i);
  return e;
}
Expr named(Op code, const char *name, std::initializer_list<Expr> args = {}) {
  Expr e = op(code, args);
  e.set_name(name);
  return e;
}
Expr var(const char *name) { return named(OP_VAR, name); }
Expr bv(uint32_t width, uint64_t value) {
  Expr e = op(OP_BV, {}, {width});
  e.set_value(std::to_string(value));
  return e;
}
Expr num(int64_t value) {
  Expr e = op(OP_INT);
  e.set_value(std::to_string(value));
  return e;
}
Expr field(const Expr &record, const char *name) {
  return named(OP_FIELD, name, {record});
}

void locate(Location &l, uint32_t line, uint32_t column, uint32_t end_line,
            uint32_t end_column) {
  l.set_file("src/all.cpp");
  l.set_begin_line(line);
  l.set_begin_column(column);
  l.set_end_line(end_line);
  l.set_end_column(end_column);
}

Symbol &symbol(Package &package, const char *id, SymbolKind kind,
               const char *name, const char *signature, char hash) {
  Symbol &s = *package.add_symbols();
  s.set_id(id);
  s.set_kind(kind);
  s.set_name(name);
  s.set_signature(signature);
  s.set_source_hash(std::string(32, hash));
  return s;
}

void add_field(TypeDef &type, const char *name, const Type &field_type,
               int offset = -1) {
  Field &f = *type.add_fields();
  f.set_name(name);
  *f.mutable_type() = field_type;
  if (offset >= 0)
    f.set_offset(static_cast<uint64_t>(offset));
}

void variable(Variable &v, const char *name, const Type &type,
              const char *source_name = "") {
  v.set_name(name);
  *v.mutable_type() = type;
  v.set_source_name(source_name);
}

void refers(Variable &v, const Type &type, Referred what) {
  *v.mutable_refers()->mutable_type() = type;
  v.mutable_refers()->set_what(what);
}

void raises(Raise &r, const char *kind, const Type &payload) {
  r.set_kind(kind);
  *r.mutable_payload() = payload;
}

void add_tables(Package &package) {
  Header &header = *package.mutable_header();
  header.set_format_version(1);
  header.set_adapter_name("sample");
  header.set_adapter_version("0.1");
  header.set_language("c++");
  header.set_target("aarch64-none-elf");
  header.set_byte_order(BYTE_ORDER_LITTLE);
  header.set_pointer_width(64);
  header.set_revision("53dee45");
  header.set_build_config_hash(std::string(32, '\x01'));
  Setting &standard = *header.add_build_config();
  standard.set_key("std");
  standard.set_value("c++20");
  Setting &note = *header.add_build_config();
  note.set_key("note");
  note.set_value("a \"quote\", a \\ and\na line");

  Check &overflow = *package.add_checks();
  overflow.set_id("cpp.signed-overflow");
  overflow.set_description("Signed arithmetic does not overflow");
  Check &unreachable = *package.add_checks();
  unreachable.set_id("cpp.unreachable");
  unreachable.set_description("Control does not get here");

  TypeDef &pair = *package.add_types();
  pair.set_name("Pair");
  pair.set_source_name("demo::Pair");
  pair.mutable_layout()->set_size(16);
  pair.mutable_layout()->set_align(8);
  add_field(pair, "first", bv_t(32), 0);
  add_field(pair, "second", ptr_t, 8);
  TypeDef &box = *package.add_types();
  box.set_name("demo::Box<int>");
  box.set_source_name("demo::Box<int>");
  add_field(box, "pair", rec_t("Pair"));
  add_field(box, "items", seq_t(int_t));
  TypeDef &node = *package.add_types();
  node.set_name("Node");
  node.set_source_name("Node");
  node.set_is_object(true);
  add_field(node, "next", ref_t);
  add_field(node, "offset", int_t);

  locate(*symbol(package, "c:@F@all", SYMBOL_KIND_FUNCTION, "all",
                 "int all(int, int)", 2)
              .mutable_location(),
         3, 1, 9, 2);
  locate(*symbol(package, "c:@F@other", SYMBOL_KIND_FUNCTION, "other",
                 "int other(int)", 3)
              .mutable_location(),
         1, 1, 1, 20);
  locate(
      *symbol(package, "c:@S@Pair", SYMBOL_KIND_TYPE, "Pair", "struct Pair", 4)
           .mutable_location(),
      2, 1, 2, 9);
  Symbol &first = symbol(package, "c:@S@Pair@FI@first", SYMBOL_KIND_FIELD,
                         "first", "int first", 5);
  locate(*first.mutable_location(), 2, 3, 2, 9);
  first.set_owner("c:@S@Pair");
  locate(*symbol(package, "c:@table", SYMBOL_KIND_GLOBAL, "table",
                 "const char table[4]", 6)
              .mutable_location(),
         1, 30, 1, 40);
  Symbol &loop =
      symbol(package, "c:@F@all/0", SYMBOL_KIND_LOOP, "while", "", 8);
  locate(*loop.mutable_location(), 4, 3, 6, 4);
  loop.set_owner("c:@F@all");

  Global &table = *package.add_globals();
  table.set_name("table");
  table.set_source_type("const char[4]");
  table.set_size(4);
  table.set_align(1);
  table.set_constant(std::string("\x00\xff\x10\x7f", 4));
  Global &counter = *package.add_globals();
  counter.set_name("counter");
  counter.set_source_type("int");
  counter.set_size(4);
  counter.set_align(4);

  locate(*package.add_source_map()->mutable_location(), 4, 3, 4, 20);
  SourceEntry &made_up = *package.add_source_map();
  locate(*made_up.mutable_location(), 5, 3, 5, 9);
  made_up.set_synthesized(true);

  Gap &assembly = *package.add_gaps();
  assembly.set_reason("cpp.inline-asm");
  assembly.set_explanation("Inline assembly");
  locate(*assembly.mutable_location(), 6, 3, 6, 9);
  assembly.set_symbol("c:@F@all");
  assembly.set_instance("statements");
  Gap &throws = *package.add_gaps();
  throws.set_reason("cpp.exceptions");
  throws.set_explanation("The function throws");
  locate(*throws.mutable_location(), 7, 3, 7, 9);
  throws.set_symbol("c:@F@other");

  Declaration &other = *package.add_declarations();
  other.set_instance("_Z5otheri");
  other.set_symbol("c:@F@other");
  *other.add_params() = bv_t(32);
  *other.mutable_returns() = bv_t(32);
  raises(*other.add_raises(), "cpp.exception", int_t);
  raises(*other.add_raises(), "rust.panic", unit_t);
  Declaration &none = *package.add_declarations();
  none.set_instance("_Z4nonev");
  none.set_symbol("c:@F@other");
  *none.mutable_returns() = unit_t;
}

Block &block(Program &program, const char *name) {
  Block &b = *program.add_blocks();
  b.set_name(name);
  b.mutable_ending()->set_source(1);
  return b;
}

Statement &statement(Block &block, uint32_t source = 1) {
  Statement &s = *block.add_statements();
  s.set_source(source);
  return s;
}

void assign(Block &block, const char *target, const Expr &value) {
  Assign &s = *statement(block).mutable_assign();
  s.set_target(target);
  *s.mutable_value() = value;
}

void assume(Block &block, const Expr &condition, AssumeReason reason) {
  Assume &s = *statement(block, 2).mutable_assume();
  *s.mutable_condition() = condition;
  s.set_reason(reason);
}

void alloc(Block &block, const Expr &size, uint64_t align, RegionKind kind) {
  Alloc &s = *statement(block, 2).mutable_alloc();
  s.set_target("x.addr");
  *s.mutable_size() = size;
  s.set_align(align);
  s.set_kind(kind);
}

Atomic &atomic(Block &block, const char *target, Action action, Order order,
               std::initializer_list<Expr> args) {
  Atomic &s = *statement(block).mutable_atomic();
  s.set_target(target);
  s.set_action(action);
  s.set_order(order);
  *s.mutable_type() = bv_t(32);
  *s.mutable_pointer() = var("p");
  for (const Expr &arg : args)
    *s.add_args() = arg;
  return s;
}

Call &call(Block &block, const char *target, const char *callee) {
  Call &s = *statement(block).mutable_call();
  s.set_target(target);
  if (callee)
    s.set_direct(callee);
  return s;
}

void add_statements_program(Package &package) {
  Program &p = *package.add_programs();
  p.set_instance("statements");
  p.set_symbol("c:@F@all");
  p.set_view(VIEW_SAFETY);
  p.set_build_hash(std::string(32, '\x07'));
  variable(*p.add_params(), "a", bv_t(32), "a");
  variable(*p.add_params(), "p", ptr_t);
  refers(*p.mutable_params(1), rec_t("Pair"), REFERRED_OBJECT);
  variable(*p.add_params(), "n", bv_t(64));
  *p.mutable_returns() = bv_t(32);
  raises(*p.add_raises(), "cpp.exception", int_t);
  raises(*p.add_raises(), "rust.panic", unit_t);
  variable(*p.add_locals(), "x", bv_t(32), "x");
  variable(*p.add_locals(), "x.addr", ptr_t);
  variable(*p.add_locals(), "r", ref_t);
  variable(*p.add_locals(), "i", int_t);
  variable(*p.add_locals(), "m", mem_t(16));

  const Expr a = var("a"), ptr = var("p"), n = var("n"), x = var("x"),
             slot = var("x.addr"), one = bv(32, 1);

  Block &entry = block(p, "entry");
  Assert &no_overflow = *statement(entry).mutable_assert_();
  *no_overflow.mutable_condition() =
      op(OP_NOT, {op(OP_SADD_OVERFLOWS, {a, one})});
  no_overflow.set_check("cpp.signed-overflow");
  assign(entry, "x", op(OP_BVADD, {a, one}));
  statement(entry).set_havoc("i");
  assume(entry, op(OP_ALIGNED, {ptr, bv(64, 4)}), ASSUME_REASON_ABI);
  assume(entry, op(OP_ULE, {x, one}), ASSUME_REASON_TYPE_RANGE);
  assume(entry, op(OP_LIVE, {ptr}), ASSUME_REASON_ALLOCATION);
  alloc(entry, bv(64, 16), 8, REGION_KIND_STACK);
  alloc(entry, n, 1, REGION_KIND_HEAP);
  alloc(entry, n, 1, REGION_KIND_GLOBAL);
  Store &store = *statement(entry).mutable_store();
  *store.mutable_type() = bv_t(32);
  *store.mutable_pointer() = slot;
  *store.mutable_value() = x;
  Load &load = *statement(entry).mutable_load();
  load.set_target("m");
  *load.mutable_type() = mem_t(16);
  *load.mutable_pointer() = slot;
  Copy &copy = *statement(entry).mutable_copy();
  *copy.mutable_destination() = slot;
  *copy.mutable_source() = ptr;
  *copy.mutable_count() = n;
  Fill &fill = *statement(entry).mutable_fill();
  *fill.mutable_destination() = slot;
  *fill.mutable_byte() = bv(8, 0);
  *fill.mutable_count() = bv(64, 16);
  atomic(entry, "x", ACTION_LOAD, ORDER_ACQUIRE, {});
  atomic(entry, "", ACTION_STORE, ORDER_RELEASE, {x});
  atomic(entry, "x", ACTION_EXCHANGE, ORDER_ACQ_REL, {a});
  atomic(entry, "x", ACTION_ADD, ORDER_RELAXED, {one});
  atomic(entry, "x", ACTION_OR, ORDER_SEQ_CST, {a});
  atomic(entry, "x", ACTION_COMPARE_EXCHANGE, ORDER_SEQ_CST, {x, a})
      .set_failure(ORDER_ACQUIRE);
  *statement(entry).mutable_free() = slot;
  New_ &create = *statement(entry).mutable_new_();
  create.set_target("r");
  create.set_object("Node");
  Set &set = *statement(entry).mutable_set();
  *set.mutable_reference() = var("r");
  set.set_object("Node");
  set.set_field("offset");
  *set.mutable_value() = op(OP_ADD, {var("i"), num(1)});
  Get &get = *statement(entry).mutable_get();
  get.set_target("i");
  *get.mutable_reference() = var("r");
  get.set_object("Node");
  get.set_field("offset");
  call(entry, "", "_Z4nonev");
  Call &handled = call(entry, "x", "_Z5otheri");
  *handled.add_args() = x;
  handled.set_raises_to("handler");
  *call(entry, "x", "_Z5otheri").add_args() = x;
  Call &indirect = call(entry, "", nullptr);
  *indirect.mutable_indirect() = ptr;
  *indirect.add_args() = a;
  *indirect.add_args() = n;
  Call &computed = call(entry, "x", nullptr);
  *computed.mutable_indirect() = op(OP_PTR_ADD, {ptr, bv(64, 8)});
  computed.set_raises_to("handler");
  statement(entry).set_gap(1);
  entry.mutable_ending()->set_goto_("head");

  Block &head = block(p, "head");
  head.set_loop("c:@F@all/0");
  If &more = *head.mutable_ending()->mutable_if_();
  *more.mutable_condition() = op(OP_ULT, {x, bv(32, 10)});
  more.set_then("body");
  more.set_else_("done");

  Block &body = block(p, "body");
  assign(body, "x", op(OP_BVADD, {x, one}));
  body.mutable_ending()->set_goto_("head");

  Switch &choice = *block(p, "done").mutable_ending()->mutable_switch_();
  *choice.mutable_value() = x;
  Case &zero = *choice.add_cases();
  zero.set_value("0");
  zero.set_block("zero");
  Case &seven = *choice.add_cases();
  seven.set_value("7");
  seven.set_block("never");
  choice.set_else_("finish");

  RaiseExit &panic = *block(p, "zero").mutable_ending()->mutable_raise();
  panic.set_kind("rust.panic");
  *panic.mutable_payload() = op(OP_UNIT);

  block(p, "never").mutable_ending()->set_unreachable("cpp.unreachable");

  Ending &finish = *block(p, "finish").mutable_ending();
  finish.set_source(2);
  *finish.mutable_return_() = x;

  If &which = *block(p, "handler").mutable_ending()->mutable_if_();
  *which.mutable_condition() = named(OP_RAISED_IS, "cpp.exception");
  which.set_then("rethrow");
  which.set_else_("zero");

  RaiseExit &again = *block(p, "rethrow").mutable_ending()->mutable_raise();
  again.set_kind("cpp.exception");
  *again.mutable_payload() = named(OP_RAISED_VALUE, "cpp.exception");
}

void add_expressions_program(Package &package) {
  Program &program = *package.add_programs();
  program.set_instance("expressions");
  program.set_symbol("c:@F@all");
  program.set_view(VIEW_BOTH);
  const std::pair<const char *, Type> params[] = {
      {"a", bv_t(32)},     {"b", bv_t(32)},      {"i", int_t},
      {"s", seq_t(int_t)}, {"t", bool_t},        {"p", ptr_t},
      {"m", mem_t(8)},     {"q", rec_t("Pair")}, {"x", rec_t("demo::Box<int>")},
      {"u", ptr_t},
  };
  for (const auto &[name, type] : params)
    variable(*program.add_params(), name, type);
  refers(*program.mutable_params(5), bv_t(32), REFERRED_PLACE);
  refers(*program.mutable_params(9), mem_t(16), REFERRED_RESULT);
  *program.mutable_returns() = unit_t;
  const std::pair<const char *, Type> locals[] = {
      {"v", bv_t(32)}, {"w", bv_t(64)},      {"y", bool_t},
      {"j", int_t},    {"z", seq_t(int_t)},  {"e", ptr_t},
      {"n", mem_t(8)}, {"k", rec_t("Pair")}, {"l", rec_t("demo::Box<int>")},
      {"o", ref_t},
  };
  for (const auto &[name, type] : locals)
    variable(*program.add_locals(), name, type);

  const Expr a = var("a"), b = var("b"), i = var("i"), s = var("s"),
             t = var("t"), p = var("p"), m = var("m"), q = var("q"),
             x = var("x"), four = bv(64, 4), null = op(OP_NULL_PTR);

  Block &entry = block(program, "entry");
  assign(entry, "v", op(OP_BVSUB, {op(OP_BVMUL, {a, b}), op(OP_BVNEG, {a})}));
  assign(entry, "v",
         op(OP_UDIV, {op(OP_UREM, {a, b}),
                      op(OP_SDIV, {op(OP_SREM, {a, b}), bv(32, 4294967295)})}));
  assign(entry, "v",
         op(OP_BVAND,
            {op(OP_BVOR, {a, b}), op(OP_BVXOR, {a, op(OP_BVNOT, {b})})}));
  assign(entry, "v", op(OP_SHL, {op(OP_LSHR, {a, b}), op(OP_ASHR, {a, b})}));
  assign(entry, "y",
         op(OP_OR, {op(OP_AND, {op(OP_ULT, {a, b}), op(OP_ULE, {a, b})}),
                    op(OP_AND, {op(OP_SLT, {a, b}), op(OP_SLE, {a, b})})}));
  assign(entry, "w",
         op(OP_CONCAT, {op(OP_TRUNC, {op(OP_ZEXT, {a}, {64})}, {8}),
                        op(OP_EXTRACT, {op(OP_SEXT, {a}, {64})}, {55, 0})}));
  assign(entry, "y",
         op(OP_IMPLIES,
            {op(OP_UADD_OVERFLOWS, {a, b}), op(OP_USUB_OVERFLOWS, {a, b})}));
  assign(entry, "y",
         op(OP_EQ,
            {op(OP_SSUB_OVERFLOWS, {a, b}), op(OP_UMUL_OVERFLOWS, {a, b})}));
  assign(entry, "y",
         op(OP_NE,
            {op(OP_SMUL_OVERFLOWS, {a, b}), op(OP_SDIV_OVERFLOWS, {a, b})}));
  assign(entry, "v",
         op(OP_INT_TO_BV,
            {op(OP_ADD,
                {op(OP_UINT, {a}), op(OP_MUL, {op(OP_SINT, {b}), num(-5)})})},
            {32}));
  assign(entry, "j",
         op(OP_ITE,
            {op(OP_NOT, {t}),
             op(OP_SUB, {op(OP_DIV, {i, num(2)}), op(OP_MOD, {i, num(3)})}),
             num(0)}));
  assign(
      entry, "y",
      op(OP_EQ, {op(OP_OR, {op(OP_LT, {i, num(1)}), op(OP_LE, {i, num(2)})}),
                 op(OP_OR, {op(OP_GT, {i, num(3)}), op(OP_GE, {i, num(4)})})}));
  assign(entry, "y",
         op(OP_AND,
            {op(OP_TRUE), op(OP_NOT, {op(OP_IMPLIES, {op(OP_FALSE), t})})}));
  Expr literal = op(OP_SEQ, {num(1), num(-2), i});
  *literal.mutable_type() = int_t;
  assign(
      entry, "z",
      op(OP_UPDATE,
         {op(OP_APPEND, {op(OP_SLICE, {s, num(0), op(OP_LEN, {s})}), literal}),
          num(0), op(OP_AT, {s, num(0)})}));
  assign(entry, "n",
         op(OP_MEM_CONCAT,
            {op(OP_MEM_SLICE, {m}, {0, 4}), op(OP_BV_TO_MEM, {a})}));
  assign(entry, "n", op(OP_PTR_TO_MEM, {op(OP_MEM_TO_PTR, {m})}));
  assign(entry, "w", op(OP_MEM_TO_BV, {m}));
  assign(
      entry, "y",
      op(OP_AND, {op(OP_AND, {op(OP_MEM_INITIALIZED, {m}), op(OP_LIVE, {p})}),
                  op(OP_IN_BOUNDS, {p, four})}));
  assign(
      entry, "y",
      op(OP_AND, {op(OP_ALIGNED, {p, four}), op(OP_INITIALIZED, {p, four})}));
  assign(entry, "e",
         op(OP_PTR_ADD, {named(OP_GLOBAL, "table"), op(OP_OFFSET, {p})}));
  assign(entry, "y",
         op(OP_AND, {op(OP_EQ, {op(OP_REGION, {p}), op(OP_REGION, {null})}),
                     op(OP_EQ, {op(OP_ADDR, {p}), bv(64, 0)})}));
  assign(entry, "o", op(OP_NULL_REF));
  Expr record = named(OP_RECORD, "Pair", {a, p});
  record.add_fields("first");
  record.add_fields("second");
  assign(entry, "k", record);
  assign(entry, "k",
         named(OP_WITH, "first", {q, field(field(x, "pair"), "first")}));
  assign(
      entry, "l",
      named(OP_WITH, "pair", {x, named(OP_WITH, "second", {var("k"), null})}));
  *entry.mutable_ending()->mutable_return_() = op(OP_UNIT);
}

} // namespace

int main(int argc, char **argv) try {
  if (argc != 2) {
    std::fprintf(stderr, "usage: write_sample FILE\n");
    return 1;
  }
  Package package;
  add_tables(package);
  add_statements_program(package);
  add_expressions_program(package);
  stemma::write_package(package, argv[1]);
  return 0;
} catch (const std::exception &error) {
  std::fprintf(stderr, "write_sample: %s\n", error.what());
  return 2;
}
