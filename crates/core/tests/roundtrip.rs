//! Random syntax trees must survive both forms unchanged, even those that
//! the validator would reject.

use proptest::collection::vec;
use proptest::option;
use proptest::prelude::*;
use stemma_core::ast::*;
use stemma_core::{Op, decode, encode, parse, print, read_text};

/// Names that look plain, are reserved, or need quotes.
fn name() -> impl Strategy<Value = String> {
    prop_oneof![
        "[a-z_][a-z0-9_]{0,6}",
        "[a-z]{1,4}[.-][a-z]{1,4}([.-][a-z0-9]{1,4})?",
        proptest::sample::select(vec![
            "if",
            "zext",
            "bv",
            "offset",
            "none",
            "raised_kind",
            "len",
            "to",
            "as",
            "size",
            "end",
            "bv32",
            "program",
            "block",
            "source",
            "synthesized",
        ])
        .prop_map(String::from),
        any::<String>().prop_filter("empty means missing", |s| !s.is_empty()),
    ]
}

fn ty() -> impl Strategy<Value = Type> {
    let leaf = prop_oneof![
        Just(Type::Unit),
        Just(Type::Bool),
        (1..100u32).prop_map(Type::Bv),
        Just(Type::Int),
        name().prop_map(Type::Rec),
        Just(Type::Ptr),
        (1..100u32).prop_map(Type::Mem),
        Just(Type::Ref),
    ];
    leaf.prop_recursive(4, 4, 1, |inner| inner.prop_map(|t| Type::Seq(Box::new(t))))
}

fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        name().prop_map(Expr::Var),
        any::<bool>().prop_map(Expr::Bool),
        (1..200u32, any::<u128>())
            .prop_map(|(width, value)| Expr::Bv { width, value: value.into() }),
        any::<i128>().prop_map(|value| Expr::Int(value.into())),
        Just(Expr::Unit),
        Just(Expr::NullPtr),
        Just(Expr::NullRef),
        name().prop_map(Expr::Global),
        name().prop_map(Expr::RaisedIs),
        name().prop_map(Expr::RaisedValue),
    ];
    leaf.prop_recursive(5, 24, 3, |inner| {
        prop_oneof![
            4 => (proptest::sample::select(Op::ALL), vec(inner.clone(), 3), vec(any::<u32>(), 2))
                .prop_map(|(op, mut args, mut index)| {
                    args.truncate(op.args());
                    index.truncate(op.indexes());
                    Expr::Op { op, index, args }
                }),
            1 => (ty(), vec(inner.clone(), 0..3))
                .prop_map(|(element, items)| Expr::Seq { element, items }),
            1 => (name(), vec((name(), inner.clone()), 0..3))
                .prop_map(|(name, fields)| Expr::Record { name, fields }),
            1 => (inner.clone(), name())
                .prop_map(|(e, field)| Expr::Field { record: Box::new(e), field }),
            1 => (inner.clone(), name(), inner).prop_map(|(e, field, value)| Expr::With {
                record: Box::new(e),
                field,
                value: Box::new(value),
            }),
        ]
    })
}

fn statement() -> impl Strategy<Value = StatementKind> {
    let e = || expr();
    prop_oneof![
        (name(), e()).prop_map(|(target, value)| StatementKind::Assign { target, value }),
        name().prop_map(|target| StatementKind::Havoc { target }),
        (e(), name()).prop_map(|(condition, check)| StatementKind::Assert { condition, check }),
        e().prop_map(|condition| StatementKind::Assume { condition, reason: AssumeReason::Abi }),
        (
            option::of(name()),
            prop_oneof![name().prop_map(Callee::Direct), e().prop_map(Callee::Indirect)],
            vec(e(), 0..3),
            option::of(name())
        )
            .prop_map(|(target, callee, args, raises_to)| StatementKind::Call {
                target,
                callee,
                args,
                raises_to
            }),
        (name(), ty(), e()).prop_map(|(target, ty, pointer)| StatementKind::Load {
            target,
            ty,
            pointer
        }),
        (ty(), e(), e()).prop_map(|(ty, pointer, value)| StatementKind::Store {
            ty,
            pointer,
            value
        }),
        (name(), e(), any::<u64>()).prop_map(|(target, size, align)| StatementKind::Alloc {
            target,
            size,
            align,
            kind: RegionKind::Heap
        }),
        (e(), e(), e()).prop_map(|(destination, source, count)| StatementKind::Copy {
            destination,
            source,
            count
        }),
        (e(), e(), e()).prop_map(|(destination, byte, count)| StatementKind::Fill {
            destination,
            byte,
            count
        }),
        e().prop_map(|pointer| StatementKind::Free { pointer }),
        (name(), e(), name(), name()).prop_map(|(target, reference, object, field)| {
            StatementKind::Get { target, reference, object, field }
        }),
        (e(), name(), name(), e()).prop_map(|(reference, object, field, value)| {
            StatementKind::Set { reference, object, field, value }
        }),
        (name(), name()).prop_map(|(target, object)| StatementKind::New { target, object }),
        any::<u32>().prop_map(|gap| StatementKind::Gap { gap }),
        (
            option::of(name()),
            proptest::sample::select(&Action::ALL[..]),
            proptest::sample::select(&Order::ALL[..]),
            option::of(proptest::sample::select(&Order::ALL[..])),
            ty(),
            e(),
            vec(e(), 2)
        )
            .prop_map(
                |(target, (_, action), (_, order), failure, ty, pointer, mut args)| {
                    args.truncate(action.args());
                    let failure = failure.map(|(_, order)| order);
                    StatementKind::Atomic(Box::new(Atomic {
                        target,
                        action,
                        order,
                        failure,
                        ty,
                        pointer,
                        args,
                    }))
                }
            ),
    ]
}

fn ending() -> impl Strategy<Value = EndingKind> {
    prop_oneof![
        name().prop_map(EndingKind::Goto),
        (expr(), name(), name()).prop_map(|(condition, then, otherwise)| EndingKind::If {
            condition,
            then,
            otherwise
        }),
        (expr(), vec((any::<u64>().prop_map(BigUint::from), name()), 0..3), name())
            .prop_map(|(value, cases, otherwise)| EndingKind::Switch { value, cases, otherwise }),
        expr().prop_map(EndingKind::Return),
        (name(), expr()).prop_map(|(kind, payload)| EndingKind::Raise { kind, payload }),
        name().prop_map(|check| EndingKind::Unreachable { check }),
    ]
}

fn block() -> impl Strategy<Value = Block> {
    (name(), option::of(name()), vec((any::<u32>(), statement()), 0..3), any::<u32>(), ending())
        .prop_map(|(name, loop_id, statements, source, kind)| Block {
            name,
            loop_id,
            statements: statements
                .into_iter()
                .map(|(source, kind)| Statement { source, kind })
                .collect(),
            ending: Ending { source, kind },
        })
}

fn variable() -> impl Strategy<Value = Variable> {
    let what = proptest::sample::select(vec![Referred::Object, Referred::Place, Referred::Result]);
    let refers = (ty(), what).prop_map(|(ty, what)| Refers { ty, what });
    (name(), ty(), option::of(name()), option::of(refers))
        .prop_map(|(name, ty, source_name, refers)| Variable { name, ty, source_name, refers })
}

fn program() -> impl Strategy<Value = Program> {
    let raise = (name(), ty()).prop_map(|(kind, payload)| Raise { kind, payload });
    (
        (name(), name(), option::of(any::<Hash>())),
        proptest::sample::select(vec![View::Safety, View::Contract, View::Both]),
        (vec(variable(), 0..3), ty(), vec(raise, 0..3), vec(variable(), 0..3)),
        vec(block(), 0..3),
    )
        .prop_map(|((instance, symbol, build_hash), view, signature, blocks)| {
            let (params, returns, raises, locals) = signature;
            Program { instance, symbol, view, build_hash, params, returns, raises, locals, blocks }
        })
}

fn type_def() -> impl Strategy<Value = TypeDef> {
    let layout = (any::<u64>(), any::<u64>()).prop_map(|(size, align)| Layout { size, align });
    let field = (name(), ty(), option::of(any::<u64>())).prop_map(|(name, ty, offset)| Field {
        name,
        ty,
        offset,
    });
    (name(), any::<String>(), any::<bool>(), option::of(layout), vec(field, 0..4)).prop_map(
        |(name, source_name, is_object, layout, fields)| TypeDef {
            name,
            source_name,
            is_object,
            layout,
            fields,
        },
    )
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 1000, ..Default::default() })]

    #[test]
    fn any_package_survives_both_forms(
        programs in vec(program(), 0..2),
        types in vec(type_def(), 0..3),
        explanation in any::<String>(),
    ) {
        let mut package = read_text(include_str!("../../../tests/core/sample.core")).unwrap();
        package.programs = programs;
        package.types = types;
        package.gaps[0].explanation = explanation;
        let text = print(&package);
        prop_assert_eq!(&parse(&text).map_err(|e| TestCaseError::fail(format!("{e}\n{text}")))?, &package);
        prop_assert_eq!(&decode(&encode(&package)).unwrap(), &package);
    }

    #[test]
    fn random_text_never_crashes_the_parser(text in "[a-z0-9 (){}<>:=.,@\"\\\\-]{0,80}") {
        let _ = parse(&text);
        let sample = include_str!("../../../tests/core/sample.core");
        let _ = parse(&sample.replacen("bvadd(a, 1:bv32)", &text, 1));
    }
}
