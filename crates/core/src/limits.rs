//! The reader's limits. A package that exceeds one is rejected as a whole.

/// Size of a package file, binary or text.
pub const PACKAGE_BYTES: usize = 256 << 20;
/// Nesting of expressions. Together with the levels around an expression, this
/// must stay below the 100 levels that Protocol Buffers readers accept.
pub const EXPR_DEPTH: usize = 64;
/// Nesting of `seq` types.
pub const TYPE_DEPTH: usize = 8;
/// Records inside records.
pub const RECORD_DEPTH: usize = 32;
/// Widest fixed-width integer, in bits.
pub const BV_WIDTH: u32 = 65_536;
/// Largest `mem` value, in bytes.
pub const MEM_BYTES: u32 = 65_536;
/// Digits in one integer constant. A 65,536-bit number has 19,729.
pub const DIGITS: usize = 20_000;
/// Length of one name or description, in bytes.
pub const STRING_BYTES: usize = 65_536;
/// Blocks times locals in one program, which bounds the memory that checking
/// for unassigned locals takes.
pub const BLOCKS_TIMES_LOCALS: usize = 1 << 28;
