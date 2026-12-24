//! The operators: one table that the binary form, the text form and the
//! validator share.

use crate::proto;

macro_rules! operators {
    ($($op:ident $text:literal $indexes:literal $args:literal;)*) => {
        /// An operator applied to arguments.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum Op { $($op),* }

        impl Op {
            pub const ALL: &'static [Op] = &[$(Op::$op),*];

            /// Its name or symbol in the text form.
            pub fn text(self) -> &'static str {
                match self { $(Op::$op => $text),* }
            }
            /// How many constant indexes it takes, as in `extract<7, 0>(x)`.
            pub fn indexes(self) -> usize {
                match self { $(Op::$op => $indexes),* }
            }
            pub fn args(self) -> usize {
                match self { $(Op::$op => $args),* }
            }
            pub(crate) fn to_proto(self) -> proto::Op {
                match self { $(Op::$op => proto::Op::$op),* }
            }
            /// `None` for the kinds of expression that are not operators.
            pub(crate) fn from_proto(op: proto::Op) -> Option<Op> {
                match op { $(proto::Op::$op => Some(Op::$op),)* _ => None }
            }
        }
    };
}

// Operator, text, number of constant indexes, number of arguments.
operators! {
    Bvadd "bvadd" 0 2;
    Bvsub "bvsub" 0 2;
    Bvmul "bvmul" 0 2;
    Bvneg "bvneg" 0 1;
    Udiv "udiv" 0 2;
    Urem "urem" 0 2;
    Sdiv "sdiv" 0 2;
    Srem "srem" 0 2;
    Bvand "bvand" 0 2;
    Bvor "bvor" 0 2;
    Bvxor "bvxor" 0 2;
    Bvnot "bvnot" 0 1;
    Shl "shl" 0 2;
    Lshr "lshr" 0 2;
    Ashr "ashr" 0 2;
    Ult "ult" 0 2;
    Ule "ule" 0 2;
    Slt "slt" 0 2;
    Sle "sle" 0 2;
    Zext "zext" 1 1;
    Sext "sext" 1 1;
    Trunc "trunc" 1 1;
    Concat "concat" 0 2;
    Extract "extract" 2 1;
    UaddOverflows "uadd_overflows" 0 2;
    SaddOverflows "sadd_overflows" 0 2;
    UsubOverflows "usub_overflows" 0 2;
    SsubOverflows "ssub_overflows" 0 2;
    UmulOverflows "umul_overflows" 0 2;
    SmulOverflows "smul_overflows" 0 2;
    SdivOverflows "sdiv_overflows" 0 2;
    Uint "uint" 0 1;
    Sint "sint" 0 1;
    IntToBv "bv" 1 1;
    Eq "==" 0 2;
    Ne "!=" 0 2;
    Not "!" 0 1;
    And "&&" 0 2;
    Or "||" 0 2;
    Implies "==>" 0 2;
    Ite "ite" 0 3;
    Add "+" 0 2;
    Sub "-" 0 2;
    Mul "*" 0 2;
    Div "div" 0 2;
    Mod "mod" 0 2;
    Lt "<" 0 2;
    Le "<=" 0 2;
    Gt ">" 0 2;
    Ge ">=" 0 2;
    Len "len" 0 1;
    At "at" 0 2;
    Slice "slice" 0 3;
    Append "++" 0 2;
    Update "update" 0 3;
    MemSlice "mem_slice" 2 1;
    MemConcat "mem_concat" 0 2;
    MemInitialized "mem_initialized" 0 1;
    MemToBv "mem_to_bv" 0 1;
    BvToMem "bv_to_mem" 0 1;
    MemToPtr "mem_to_ptr" 0 1;
    PtrToMem "ptr_to_mem" 0 1;
    PtrAdd "ptr_add" 0 2;
    Region "region" 0 1;
    Offset "offset" 0 1;
    Addr "addr" 0 1;
    Live "live" 0 1;
    InBounds "in_bounds" 0 2;
    Aligned "aligned" 0 2;
    Initialized "initialized" 0 2;
}

impl Op {
    /// Written between its arguments, or before a single one, as a symbol.
    pub fn is_symbol(self) -> bool {
        !self.text().starts_with(|c: char| c.is_ascii_alphabetic())
    }

    pub(crate) fn from_name(name: &str) -> Option<Op> {
        Op::ALL.iter().copied().find(|op| !op.is_symbol() && op.text() == name)
    }

    /// How tightly an infix operator binds; higher is tighter.
    pub(crate) fn infix(symbol: &str) -> Option<(Op, u8)> {
        let op = *Op::ALL.iter().find(|op| op.args() == 2 && op.text() == symbol)?;
        let level = match op {
            Op::Implies => 1,
            Op::Or => 2,
            Op::And => 3,
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => 4,
            Op::Append => 5,
            Op::Add | Op::Sub => 6,
            Op::Mul => 7,
            _ => return None,
        };
        Some((op, level))
    }
}
