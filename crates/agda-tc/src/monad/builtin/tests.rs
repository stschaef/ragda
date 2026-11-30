//! Tests for the builtin table.
//!
//! The first half checks the table itself (lookup, the two namespaces, the
//! lambda-peeling in `getPrimName`, duplicate detection, the kits).
//!
//! **The second half is the point of the module.**  Each of those tests asserts
//! the same property twice — once with the table empty and once after the
//! pragmas have been bound — and the two answers differ.  They are therefore
//! not tests of this module in isolation: they are tests that
//! [`refresh_derived_registries`] wakes machinery that was written, tested and
//! unreachable, at five sites:
//!
//! | site | before | after |
//! |---|---|---|
//! | `reduce.rs`'s `split_nat_literal` | `plus 3 zero` is stuck on the literal | it normalises to `suc (suc (suc zero))` |
//! | `conversion/atom.rs`'s `constructor_form` | `2 ≟ suc (suc zero)` is `UnequalTerms` | they are convertible |
//! | `conversion/cubical.rs`'s interval lattice | four De Morgan laws are undecided | all four are decided, and a non-law still is not |
//! | `meta_vars.rs`'s `inverseSubst` | `?m (primINeg i)` is a neutral argument | it inverts to `i := primINeg t` |
//! | `levelType'` | no `Level` type at all | `El LevelUniv (Def Agda.Primitive.Level)` |
//!
//! Each "before" assertion checks the *specific* failure, not merely that
//! something went wrong, so that it cannot pass for an unrelated reason.

use super::*;
use crate::meta_vars::{inverse_subst, InvertError};
use crate::monad::state::{
    Definition, Defn, FunctionData, FunctionFlags, IsAbstract, IsOpaque, Language, TCState,
};
use crate::syntax_internal::{
    Blocker, Clause, ClauseRecursive, ConHead, ConHeadId, DBPatVar, Pattern, PatternInfoId,
    Telescope,
};
use agda_syntax::common::{
    default_arg_info, unnamed, Arg, Catchall, ConOrigin, DataOrRecord, ExpandedEllipsis, Induction,
    NamedArg,
};
use agda_syntax::position::Range;
use agda_utils::intern;

/* -------------------------------------------------------------------------- */
/* Fixture                                                                    */
/* -------------------------------------------------------------------------- */

/// The same shape as `reduce`'s and `conversion`'s fixtures, rebuilt here
/// because both of those are private to their own `tests` module.
struct Fix {
    st: TCState,
    info: ArgInfoId,
    /// `Set₀`.
    set0: SortId,
    /// The type `Set₀`, good enough for every definition here.
    ty: Type,
}

fn fix() -> Fix {
    let mut st = TCState::new();
    let info = st.terms.intern_arg_info(default_arg_info());
    let l0 = st.terms.closed_level(Tier::Persistent, 0);
    let l1 = st.terms.closed_level(Tier::Persistent, 1);
    let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let set1 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let term = st.terms.sort_term(Tier::Persistent, set0);
    Fix {
        st,
        info,
        set0,
        ty: Type { sort: set1, term },
    }
}

impl Fix {
    fn tc(&mut self) -> Tc<'_> {
        Tc::new(&mut self.st)
    }

    fn con_head(&mut self, name: u32) -> ConHeadId {
        let ch = ConHead {
            name: QNameId(name),
            data_record: DataOrRecord::IsData,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        };
        self.st.terms.intern_con_head(ch)
    }

    fn var(&mut self, i: u32) -> TermId {
        self.st.terms.var(Tier::Persistent, i, &[])
    }

    fn def(&mut self, f: u32, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.st.terms.def(Tier::Persistent, QNameId(f), &es)
    }

    fn con(&mut self, c: ConHeadId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.st
            .terms
            .con(Tier::Persistent, c, ConOrigin::ConOCon, &es)
    }

    fn nat(&mut self, n: u32) -> TermId {
        let l = self.st.terms.intern_literal(Literal::LitNat(n.into()));
        self.st.terms.lit(Tier::Persistent, l)
    }

    fn pv(&self, name: &str, index: u32) -> NamedArg<crate::syntax_internal::DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::VarP(
                PatternInfoId(0),
                DBPatVar {
                    name: intern(name),
                    index,
                },
            )),
        )
    }

    fn pc(
        &self,
        c: ConHeadId,
        args: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>>,
    ) -> NamedArg<crate::syntax_internal::DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::ConP(
                c,
                Box::new(crate::syntax_internal::ConPatternInfo {
                    info: PatternInfoId(0),
                    record: false,
                    fall_through: false,
                    ty: None,
                    lazy: false,
                    prio: 0,
                }),
                args.into_boxed_slice(),
            )),
        )
    }

    fn clause(
        &self,
        pats: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>>,
        body: Option<TermId>,
    ) -> Clause {
        Clause {
            lhs_range: Range::NONE,
            full_range: Range::NONE,
            tel: Telescope::empty(),
            named_pats: pats.into_boxed_slice(),
            body,
            ty: None,
            catchall: Catchall::NoCatchall,
            recursive: ClauseRecursive::NotRecursive,
            unreachable: Some(false),
            ellipsis: ExpandedEllipsis::NoEllipsis,
            where_module: None,
        }
    }

    fn add_def(&mut self, name: u32, the_def: Defn) -> crate::monad::state::DefId {
        let ty = self.st.terms.promote_ty(self.ty);
        self.st.add_definition(Definition {
            name: QNameId(name),
            ty,
            modality: agda_syntax::common::default_modality(),
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: crate::monad::state::MutualId(0),
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: Default::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            // `notBlocked ()`: the definition itself is not blocked.  Not
            // `always()` — see `Blocker`'s doc; `never()` is `UnblockOnAny []`.
            blocked: Blocker::never(),
            language: Language::WithoutK,
            the_def,
        })
    }

    /// A *terminating* function, compiled to a case tree.  Termination matters:
    /// The reduction-permission gate refuses to unfold a function whose termination is
    /// unconfirmed.
    fn add_fun(&mut self, name: u32, clauses: Vec<Clause>) {
        let d = self.add_def(
            name,
            Defn::Function(Box::new(FunctionData {
                clauses: clauses.into_boxed_slice(),
                compiled: None,
                split_tree: None,
                treeless: None,
                mutual: None,
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                projection: None,
                flags: FunctionFlags::default(),
                ext_lam: None,
                with: None,
                is_kan_op: None,
                inv: Default::default(),
                opaque: IsOpaque::TransparentDef,
            })),
        );
        let mut tc = Tc::new(&mut self.st);
        crate::compiled_clause::compile_definition(&mut tc, d, crate::compiled_clause::CoverageCheck::Skip)
            .expect("compilation")
            .expect("a tree");
    }

    fn show(&self, t: TermId) -> String {
        show_term(&self.st.terms, t)
    }
}

/// A tiny structural printer, so that assertions read as terms.  Deliberately
/// not `crate::pretty`: a test that depends on the printer's layout is a test of
/// the printer.
fn show_term(terms: &Terms, t: TermId) -> String {
    let mut s = String::new();
    go(terms, t, &mut s);
    fn go(terms: &Terms, t: TermId, out: &mut String) {
        match terms.term(t) {
            Term::Var(i, _) => out.push_str(&format!("@{i}")),
            Term::Lit(l) => match &*terms.literal(l) {
                Literal::LitNat(n) => out.push_str(&format!("{n}")),
                _ => out.push_str("<lit>"),
            },
            Term::Def(q, _) => {
                out.push_str(&format!("(d{}", q.0));
                for e in terms.spine(t) {
                    if let Some(a) = e.is_apply() {
                        out.push(' ');
                        go(terms, a, out);
                    }
                }
                out.push(')');
            }
            Term::Con(c, _, _) => {
                out.push_str(&format!("(c{}", terms.con_head(c).name.0));
                for e in terms.spine(t) {
                    if let Some(a) = e.is_apply() {
                        out.push(' ');
                        go(terms, a, out);
                    }
                }
                out.push(')');
            }
            _ => out.push_str("<term>"),
        }
    }
    s
}

/// `Nat`, `zero`, `suc` and `plus`, as a module would define them, and the two
/// pragmas that bind the builtins.
///
/// `QNameId`s: 10 `Nat`, 20 `zero`, 21 `suc`, 200 `plus`.
fn peano(f: &mut Fix) -> (ConHeadId, ConHeadId) {
    let zero = f.con_head(20);
    let suc = f.con_head(21);
    // plus zero      n = n
    let n = f.var(0);
    let c1 = f.clause(vec![f.pc(zero, vec![]), f.pv("n", 0)], Some(n));
    // plus (suc m)   n = suc (plus m n)
    let m = f.var(1);
    let n2 = f.var(0);
    let rec = f.def(200, &[m, n2]);
    let body = f.con(suc, &[rec]);
    let c2 = f.clause(
        vec![f.pc(suc, vec![f.pv("m", 1)]), f.pv("n", 0)],
        Some(body),
    );
    f.add_fun(200, vec![c1, c2]);
    (zero, suc)
}

/// The `{-# BUILTIN NATURAL/ZERO/SUC #-}` pragmas.
fn bind_peano(f: &mut Fix, zero: ConHeadId, suc: ConHeadId) {
    let nat = f.def(10, &[]);
    let z = f.con(zero, &[]);
    let s = f.con(suc, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, nat).expect("NATURAL");
    bind_builtin_name(&mut tc, BuiltinId::BuiltinZero, z).expect("ZERO");
    bind_builtin_name(&mut tc, BuiltinId::BuiltinSuc, s).expect("SUC");
}

/* -------------------------------------------------------------------------- */
/* The table                                                                  */
/* -------------------------------------------------------------------------- */

#[test]
fn an_unbound_builtin_is_none_rather_than_an_error() {
    let st = TCState::new();
    assert!(get_builtin(&st, BuiltinId::BuiltinNat).is_none());
    assert!(get_builtin_name(&st, BuiltinId::BuiltinZero).is_none());
    assert!(get_primitive(&st, PrimitiveId::PrimIMax).is_none());
    assert!(get_builtin_rewrite_relations(&st).is_none());
    // …and the erroring variants do error, with the upstream constructor name.
    let e = get_builtin_(&st, BuiltinId::BuiltinNat).unwrap_err();
    assert!(
        matches!(&e, TCErr::TypeError(d)
            if matches!(&d.kind, TypeError::GenericError(s) if s.contains("NoBindingForBuiltin"))),
        "expected NoBindingForBuiltin, got {e:?}"
    );
}

#[test]
fn builtins_and_primitives_are_two_namespaces() {
    let mut f = fix();
    let nat = f.def(10, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, nat).unwrap();
    bind_primitive(&mut tc, PrimitiveId::PrimIMax, PrimFun::new(QNameId(24), 2)).unwrap();

    // A `BuiltinId` key never answers a `PrimitiveId` question, and vice versa.
    assert_eq!(get_builtin(&tc, BuiltinId::BuiltinNat), Some(nat));
    assert!(get_primitive(&tc, PrimitiveId::PrimIMax).is_some());
    assert_eq!(
        get_primitive_name(&tc, PrimitiveId::PrimIMax),
        Some(QNameId(24))
    );
    assert!(is_primitive(&tc, PrimitiveId::PrimIMax, QNameId(24)));
    assert!(!is_primitive(&tc, PrimitiveId::PrimIMax, QNameId(25)));
    // `getName'` reaches both.
    assert_eq!(get_name(&tc, BuiltinId::BuiltinNat), Some(QNameId(10)));
    assert_eq!(get_name(&tc, PrimitiveId::PrimIMax), Some(QNameId(24)));
}

#[test]
fn a_duplicate_binding_is_an_error_in_both_namespaces() {
    let mut f = fix();
    let nat = f.def(10, &[]);
    let other = f.def(11, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, nat).unwrap();
    let e = bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, other).unwrap_err();
    assert!(matches!(&e, TCErr::TypeError(d)
        if matches!(&d.kind, TypeError::GenericError(s)
            if s.contains("DuplicateBuiltinBinding"))));

    bind_primitive(&mut tc, PrimitiveId::PrimIMax, PrimFun::new(QNameId(24), 2)).unwrap();
    let e = bind_primitive(&mut tc, PrimitiveId::PrimIMax, PrimFun::new(QNameId(25), 2)).unwrap_err();
    assert!(matches!(&e, TCErr::TypeError(d)
        if matches!(&d.kind, TypeError::GenericError(s)
            if s.contains("DuplicatePrimitiveBinding"))));
}

#[test]
fn get_prim_name_peels_the_polymorphic_lambdas() {
    // `{-# BUILTIN EQUALITY _≡_ #-}` where `_≡_` is universe *and* type
    // polymorphic binds `λ {a} → λ {A} → Def Id`, and the name wanted is `Id`.
    // Upstream: "Don't know why up to 2 hidden lambdas need to be stripped."
    let mut f = fix();
    let inner = f.def(30, &[]);
    let info = f.info;
    let l1 = f
        .st
        .terms
        .lam(Tier::Persistent, info, Abs::abs(intern("A"), inner));
    let l2 = f
        .st
        .terms
        .lam(Tier::Persistent, info, Abs::abs(intern("a"), l1));
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinEquality, l2).unwrap();
    assert_eq!(
        get_builtin_name(&tc, BuiltinId::BuiltinEquality),
        Some(QNameId(30))
    );
    assert_eq!(prim_equality_name(&mut tc).unwrap(), QNameId(30));
    // The stored *term* is still the lambda; only the name is peeled.
    assert_eq!(get_builtin(&tc, BuiltinId::BuiltinEquality), Some(l2));
}

#[test]
fn rewrite_relations_accumulate_rather_than_clash() {
    let mut f = fix();
    let mut tc = f.tc();
    bind_builtin_rewrite_relation(&mut tc, QNameId(40));
    bind_builtin_rewrite_relation(&mut tc, QNameId(41));
    bind_builtin_rewrite_relation(&mut tc, QNameId(40));
    let rs = get_builtin_rewrite_relations(&tc).expect("bound");
    assert_eq!(rs.len(), 2);
    assert!(rs.contains(&QNameId(40)) && rs.contains(&QNameId(41)));
}

#[test]
fn an_imported_builtin_is_visible_and_a_local_one_shadows_it() {
    let mut f = fix();
    let imported_nat = f.def(10, &[]);
    let local_nat = f.def(11, &[]);

    let mut other = BuiltinThings::new();
    other.insert_local(
        SomeBuiltin::BuiltinName(BuiltinId::BuiltinNat),
        Builtin::Builtin(f.st.terms.promote(imported_nat)),
    );
    let mut tc = f.tc();
    merge_imported_builtins(&mut tc, &other);
    assert_eq!(get_builtin(&tc, BuiltinId::BuiltinNat), Some(imported_nat));

    // `bindBuiltinName` checks `stBuiltinThings`, i.e. both halves, so a local
    // re-binding of an imported builtin is the duplicate error — as upstream.
    assert!(bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, local_nat).is_err());
}

#[test]
fn the_sort_kit_is_a_bijection_on_the_six_universe_names() {
    let mut f = fix();
    for (i, b) in [
        BuiltinId::BuiltinProp,
        BuiltinId::BuiltinSet,
        BuiltinId::BuiltinStrictSet,
        BuiltinId::BuiltinPropOmega,
        BuiltinId::BuiltinSetOmega,
        BuiltinId::BuiltinSSetOmega,
    ]
    .into_iter()
    .enumerate()
    {
        let t = f.def(50 + i as u32, &[]);
        let mut tc = f.tc();
        // Partway through, the kit is not yet available.
        assert!(sort_kit(&tc).is_err());
        bind_builtin_name(&mut tc, b, t).unwrap();
    }
    let tc = f.tc();
    let kit = sort_kit(&tc).expect("all six bound");
    for size in [UnivSize::USmall, UnivSize::ULarge] {
        for u in [Univ::UProp, Univ::UType, Univ::USSet] {
            let q = kit.name_of_univ(size, u);
            assert_eq!(kit.is_name_of_univ(q), Some((size, u)));
        }
    }
    assert_eq!(kit.is_name_of_univ(QNameId(999)), None);
    assert_eq!(infallible_sort_kit(&tc), Some(kit));
}

#[test]
fn the_path_view_presents_a_path_as_the_pathp_it_abbreviates() {
    let mut f = fix();
    let path = f.def(60, &[]);
    let pathp = f.def(61, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinPath, path).unwrap();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinPathP, pathp).unwrap();

    let info = f.info;
    let (l, a, u, v) = (f.var(3), f.var(2), f.var(1), f.var(0));
    let set0 = f.set0;
    let t = f.def(60, &[l, a, u, v]);
    let mut tc = f.tc();
    let view = path_view(&mut tc, Type { sort: set0, term: t });
    let PathView::PathType { name, ty, lhs, .. } = view else {
        panic!("expected a PathType, got {view:?}");
    };
    // The head became `PathP` and the type argument became a constant line.
    assert_eq!(name, QNameId(61));
    assert!(matches!(tc.st.terms.view(ty.1), Term::Lam(..)));
    assert_eq!(lhs.1, u);

    // A `Def` that is neither is not a path, however many arguments it has.
    let other = f.def(62, &[l, a, u, v]);
    let mut tc = f.tc();
    let ov = path_view(&mut tc, Type { sort: set0, term: other });
    assert!(!ov.is_path_type());
    // …but `boldPathView` takes it, which is exactly what it is for.
    assert!(bold_path_view(
        &tc.st.terms,
        Type { sort: set0, term: other }
    )
    .is_path_type());
    let _ = info;
}

#[test]
fn the_equality_view_splits_the_parameters_off_the_last_three_arguments() {
    let mut f = fix();
    let eq = f.def(70, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinEquality, eq).unwrap();
    // `_≡_ {a} {A} u v` : four arguments, of which one is a parameter.
    let (lvl, a, u, v) = (f.var(3), f.var(2), f.var(1), f.var(0));
    let set0 = f.set0;
    let t = f.def(70, &[lvl, a, u, v]);
    let mut tc = f.tc();
    let view = equality_view(&mut tc, RangeId::NONE, Type { sort: set0, term: t }).unwrap();
    let EqualityView::EqualityType(d) = &view else {
        panic!("expected an EqualityType, got {view:?}");
    };
    assert_eq!(d.params.len(), 1);
    assert_eq!(d.params[0].1, lvl);
    assert_eq!((d.ty.1, d.lhs.1, d.rhs.1), (a, u, v));
    // `equalityUnview . equalityView` is the identity on the term.  Structural
    // rather than by handle: the view is rebuilt on the scratch tier, which has
    // its own intern table, so the two ids differ even though the terms do not.
    let back = equality_unview(&mut tc, &view);
    assert_eq!(
        show_term(&tc.st.terms, back.term),
        show_term(&tc.st.terms, t)
    );
    assert_eq!(back.sort, Type { sort: set0, term: t }.sort);
}

#[test]
fn get_name_of_constrained_refuses_an_unconstrained_primitive() {
    let st = TCState::new();
    assert!(get_name_of_constrained(&st, PrimitiveId::PrimHComp).is_ok());
    let e = get_name_of_constrained(&st, PrimitiveId::PrimIMax).unwrap_err();
    assert!(matches!(&e, TCErr::TypeError(d)
        if matches!(d.kind, TypeError::Impossible(_))));
}

/* -------------------------------------------------------------------------- */
/* Previously inert #1: the literal/constructor duality in `reduce.rs`        */
/* -------------------------------------------------------------------------- */

#[test]
fn a_nat_literal_reduces_through_suc_once_the_pragmas_are_bound() {
    let mut f = fix();
    let (zero, suc) = peano(&mut f);
    f.add_def(10, Defn::Axiom { constr_transp: false });

    let three = f.nat(3);
    let z = f.con(zero, &[]);
    let t = f.def(200, &[three, z]);

    // Before: the case tree has `zero`/`suc` branches and the scrutinee is a
    // literal, so the match is stuck.  `reduce.rs`'s `split_nat_literal` is
    // written and tested but takes its early-out, because nothing has said
    // which `QName` is `suc`.
    {
        let mut tc = f.tc();
        let b = crate::reduce::whnf(&mut tc, t).expect("reduction");
        assert!(
            matches!(b, crate::syntax_internal::Blocked::NotBlocked(..)),
            "expected a stuck term before the builtins are bound"
        );
        assert_eq!(f.show(*b.value()), "(d200 3 (c20))");
    }

    // The pragmas.  Nothing else changes.
    bind_peano(&mut f, zero, suc);
    assert_eq!(
        f.st.reduce_cache_mut().nat_constructors(),
        Some((QNameId(20), QNameId(21))),
        "binding ZERO and SUC must write the evaluator's registry"
    );

    // After: `3` matches the `suc` branch by subtracting one, and the whole
    // recursion runs.  The result is the literal `3`, not `suc (suc (suc
    // zero))`: whnf ports `reduceNat` (`Reduce.hs:646`), so a constructor-form
    // natural reduces to a literal, exactly as `agda`'s `normalise` does.
    let mut tc = f.tc();
    let n = crate::reduce::normalise(&mut tc, t).expect("normalise");
    assert_eq!(f.show(n), "3");
}

#[test]
fn binding_zero_without_suc_leaves_the_duality_off() {
    // The registry takes both names at once, so a half-bound module must not
    // switch the rule on with a stale or guessed second name.
    let mut f = fix();
    let (zero, suc) = peano(&mut f);
    let z = f.con(zero, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinZero, z).unwrap();
    assert_eq!(f.st.reduce_cache_mut().nat_constructors(), None);

    let s = f.con(suc, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinSuc, s).unwrap();
    assert_eq!(
        f.st.reduce_cache_mut().nat_constructors(),
        Some((QNameId(20), QNameId(21)))
    );
}

/* -------------------------------------------------------------------------- */
/* Previously inert #2: `constructorForm` in `conversion/atom.rs`             */
/* -------------------------------------------------------------------------- */

#[test]
fn a_literal_is_convertible_with_its_constructor_form_once_bound() {
    let mut f = fix();
    let zero = f.con_head(20);
    let suc = f.con_head(21);
    f.add_def(10, Defn::Axiom { constr_transp: false });

    let nat_term = f.def(10, &[]);
    let set0 = f.set0;
    let nat_ty = Type {
        sort: set0,
        term: nat_term,
    };
    let two = f.nat(2);
    let z = f.con(zero, &[]);
    let one_c = f.con(suc, &[z]);
    let two_c = f.con(suc, &[one_c]);

    // Before: `compareAtom` sees `Lit 2` against `Con suc _` and has no way to
    // relate them — `conversion/atom.rs`'s `constructor_form` returns its
    // argument unchanged.
    {
        let mut tc = f.tc();
        let e = crate::conversion::compare_term(
            &mut tc,
            crate::monad::base::Comparison::CmpEq,
            nat_ty,
            two,
            two_c,
        )
        .expect_err("2 and suc (suc zero) must not be convertible with no builtins");
        assert!(
            matches!(&e, TCErr::TypeError(d) if matches!(d.kind, TypeError::UnequalTerms { .. })),
            "expected a genuine conversion failure, got {e:?}"
        );
    }

    bind_peano(&mut f, zero, suc);

    // After: the literal is rewritten to `suc 1`, then to `suc (suc 0)`, and
    // the two agree.
    let mut tc = f.tc();
    crate::conversion::compare_term(
        &mut tc,
        crate::monad::base::Comparison::CmpEq,
        nat_ty,
        two,
        two_c,
    )
    .expect("2 == suc (suc zero)");

    // And this module's own `constructorForm` agrees with the one inside
    // `compareAtom`, one layer at a time.
    let two = f.nat(2);
    let mut tc = f.tc();
    let cf = constructor_form(&mut tc, two);
    assert_eq!(f.show(cf), "(c21 1)");
    // A non-literal, and a literal with the builtins missing, are identities.
    let mut tc = f.tc();
    let v = tc.st.terms.var(Tier::Scratch, 0, &[]);
    assert_eq!(constructor_form(&mut tc, v), v);
}

/* -------------------------------------------------------------------------- */
/* Previously inert #3: the interval lattice in `conversion/cubical.rs`       */
/* -------------------------------------------------------------------------- */

/// The *declarations*: `I`, `i0`, `i1` and the three primitive functions,
/// without any pragma.  `QNameId`s: 80 `I`, 81 `i0`, 82 `i1`, 83 `primIMin`,
/// 84 `primIMax`, 85 `primINeg`.
fn declare_interval(f: &mut Fix) -> (ConHeadId, ConHeadId) {
    let izero = f.con_head(81);
    let ione = f.con_head(82);
    for q in [80, 83, 84, 85] {
        f.add_def(q, Defn::Axiom { constr_transp: false });
    }
    (izero, ione)
}

/// The `{-# BUILTIN INTERVAL/IZERO/IONE #-}` pragmas and the three `primitive`
/// blocks.
fn bind_interval_pragmas(f: &mut Fix, izero: ConHeadId, ione: ConHeadId) {
    let i = f.def(80, &[]);
    let i0 = f.con(izero, &[]);
    let i1 = f.con(ione, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinInterval, i).unwrap();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinIZero, i0).unwrap();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinIOne, i1).unwrap();
    bind_primitive(&mut tc, PrimitiveId::PrimIMin, PrimFun::new(QNameId(83), 2)).unwrap();
    bind_primitive(&mut tc, PrimitiveId::PrimIMax, PrimFun::new(QNameId(84), 2)).unwrap();
    bind_primitive(&mut tc, PrimitiveId::PrimINeg, PrimFun::new(QNameId(85), 1)).unwrap();
}

/// Both at once, for the tests that do not care about the "before" state.
fn bind_interval(f: &mut Fix) -> (ConHeadId, ConHeadId) {
    let (izero, ione) = declare_interval(f);
    bind_interval_pragmas(f, izero, ione);
    (izero, ione)
}

#[test]
fn binding_the_interval_pragmas_fills_the_cubical_registry() {
    let mut f = fix();
    assert_eq!(f.st.cubical_names(), CubicalNames::default());
    bind_interval(&mut f);
    assert_eq!(
        f.st.cubical_names(),
        CubicalNames {
            izero: Some(QNameId(81)),
            ione: Some(QNameId(82)),
            imin: Some(QNameId(83)),
            imax: Some(QNameId(84)),
            ineg: Some(QNameId(85)),
            interval: Some(QNameId(80)),
            is_one: None,
        }
    );
}

#[test]
fn the_interval_lattice_decides_laws_it_could_not_decide_before() {
    let mut f = fix();
    // Everything except the *table* is set up up front — the constructors, the
    // three primitive definitions and the terms — so that the only difference
    // between the two halves of each assertion is whether the pragmas have been
    // bound.  Otherwise the "before" half could be failing because `primINeg`
    // is not in the signature, which would prove nothing.
    let (izero, ione) = declare_interval(&mut f);
    let i0 = f.con(izero, &[]);
    let i1 = f.con(ione, &[]);
    let x = f.var(0);
    let y = f.var(1);
    let neg_i0 = f.def(85, &[i0]);
    let neg_x = f.def(85, &[x]);
    let neg_neg_x = f.def(85, &[neg_x]);
    let neg_y = f.def(85, &[y]);
    let i0_and_x = f.def(83, &[i0, x]);
    let x_and_y = f.def(83, &[x, y]);
    let neg_x_and_y = f.def(85, &[x_and_y]);
    let negx_or_negy = f.def(84, &[neg_x, neg_y]);

    let set0 = f.set0;
    let ity_term = f.def(80, &[]);
    let ity = Type {
        sort: set0,
        term: ity_term,
    };

    // Four laws of a De Morgan algebra.  Each is a *definitional* equality that
    // the interval lattice decides and that ordinary conversion cannot: both
    // sides are neutral `Def`s with different heads.
    let laws: &[(&str, TermId, TermId)] = &[
        ("¬ i0 = i1", neg_i0, i1),
        ("i0 ∧ x = i0", i0_and_x, i0),
        ("¬ ¬ x = x", neg_neg_x, x),
        ("¬ (x ∧ y) = ¬ x ∨ ¬ y", neg_x_and_y, negx_or_negy),
    ];

    // Before: with no names registered every interval expression is an opaque
    // atom, so `decomposeInterval` returns a single neutral literal and nothing
    // is decided.  That is sound — it decides *less* — and it is what
    // `cubical.rs`'s module header promises.
    for (name, a, b) in laws {
        let mut tc = f.tc();
        let e = crate::conversion::cubical::compare_interval(
            &mut tc,
            crate::monad::base::Comparison::CmpEq,
            ity,
            *a,
            *b,
        )
        .expect_err(name);
        // Specifically a conversion outcome — a rejection or a "need more
        // information" — and not an `__IMPOSSIBLE__`, a depth limit or a
        // missing definition, which would make this assertion vacuous.
        assert!(
            matches!(
                &e,
                TCErr::PatternErr(_)
                    | TCErr::TypeError(_)
            ) && !matches!(&e, TCErr::TypeError(d) if matches!(d.kind, TypeError::Impossible(_))),
            "{name}: expected an undecided conversion before the pragmas, got {e:?}"
        );
    }

    bind_interval_pragmas(&mut f, izero, ione);

    // After: every one of them goes through.
    for (name, a, b) in laws {
        let mut tc = f.tc();
        crate::conversion::cubical::compare_interval(
            &mut tc,
            crate::monad::base::Comparison::CmpEq,
            ity,
            *a,
            *b,
        )
        .unwrap_or_else(|e| panic!("{name} should now hold, got {e:?}"));
    }

    // And a non-law is still rejected, so this is not "everything passes".
    let mut tc = f.tc();
    assert!(crate::conversion::cubical::compare_interval(
        &mut tc,
        crate::monad::base::Comparison::CmpEq,
        ity,
        i0,
        i1
    )
    .is_err());
}

#[test]
fn the_interval_view_round_trips_once_the_names_are_known() {
    let mut f = fix();
    let (izero, ione) = bind_interval(&mut f);
    let i0 = f.con(izero, &[]);
    let i1 = f.con(ione, &[]);
    let x = f.var(0);
    let neg_x = f.def(85, &[x]);
    let min = f.def(83, &[x, i0]);

    let mut tc = f.tc();
    assert_eq!(interval_view(&mut tc, i0), IntervalView::IZero);
    assert_eq!(interval_view(&mut tc, i1), IntervalView::IOne);
    assert!(is_ione(interval_view(&mut tc, i1)));
    assert_eq!(interval_view(&mut tc, neg_x), IntervalView::INeg(x));
    assert_eq!(interval_view(&mut tc, min), IntervalView::IMin(x, i0));

    // `intervalUnview . intervalView` is the identity, up to the arena's
    // hash-consing making it literally the same handle on the persistent tier.
    let mut tc = f.tc();
    for t in [i0, i1, neg_x, min] {
        let v = interval_view(&mut tc, t);
        let back = interval_unview(&mut tc, v).expect("all names bound");
        assert_eq!(
            show_term(&tc.st.terms, back),
            show_term(&tc.st.terms, t),
            "round trip"
        );
    }
}

/* -------------------------------------------------------------------------- */
/* Previously inert #4: the `primINeg` inversion in `meta_vars.rs`            */
/* -------------------------------------------------------------------------- */

#[test]
fn the_pattern_unifier_can_invert_primineg_once_it_is_bound() {
    // `?m (primINeg i) =?= t` is solvable, because `primINeg` is a definitional
    // involution: the solution is `i := primINeg t`.  `meta_vars.rs` implements
    // that and guards it on `cubical_names().ineg`, so with the table empty the
    // argument is merely a neutral `Def` and the equation cannot be inverted at
    // all — only pruned.
    let mut f = fix();
    let (izero, ione) = declare_interval(&mut f);
    let x = f.var(0);
    let neg_x = f.def(85, &[x]);
    let info = f.info;
    let tel = Telescope::empty();

    {
        let mut tc = f.tc();
        let r = inverse_subst(&mut tc, &tel, &[(info, neg_x)]).expect("no error");
        assert!(
            matches!(r, Err(InvertError::NeutralArg)),
            "expected a neutral argument before the pragmas, got {r:?}"
        );
    }

    bind_interval_pragmas(&mut f, izero, ione);

    let mut tc = f.tc();
    let r = inverse_subst(&mut tc, &tel, &[(info, neg_x)])
        .expect("no error")
        .expect("the spine is now invertible");
    assert_eq!(r.len(), 1);
    let (i, sol) = r[0];
    assert_eq!(i, 0, "the solution is for variable 0");
    // …and the solution is `primINeg` of the telescope variable, i.e. the
    // involution applied to the other side.
    assert_eq!(show_term(&tc.st.terms, sol), "(d85 @0)");
}

/* -------------------------------------------------------------------------- */
/* Previously inert #5: `levelType'` in `conversion/levels.rs`                */
/* -------------------------------------------------------------------------- */

#[test]
fn the_level_kit_answers_once_the_level_pragmas_are_bound() {
    let mut f = fix();
    {
        let tc = f.tc();
        assert!(!have_levels(&tc));
        assert!(builtin_level_kit(&tc).is_none());
        assert!(require_levels(&tc).is_err());
    }
    {
        let mut tc = f.tc();
        // `levelType'` is what `conversion/levels.rs` says it is waiting for.
        assert!(level_type_(&mut tc).is_none());
        assert!(level_type(&mut tc).is_err());
    }

    for (i, b) in [
        BuiltinId::BuiltinLevelUniv,
        BuiltinId::BuiltinLevel,
        BuiltinId::BuiltinLevelZero,
        BuiltinId::BuiltinLevelSuc,
        BuiltinId::BuiltinLevelMax,
    ]
    .into_iter()
    .enumerate()
    {
        let t = f.def(90 + i as u32, &[]);
        let mut tc = f.tc();
        bind_builtin_name(&mut tc, b, t).unwrap();
    }

    let tc = f.tc();
    assert!(have_levels(&tc));
    assert_eq!(
        builtin_level_kit(&tc),
        Some(LevelKit {
            type_name: QNameId(91),
            zero_name: QNameId(92),
            suc_name: QNameId(93),
            max_name: QNameId(94),
        })
    );

    // The type is now `El LevelUniv (Def Level)` — the real
    // `Agda.Primitive.Level` — rather than the `Set₀` stand-in
    // `conversion/levels.rs` falls back to.
    let mut tc = f.tc();
    let ty = level_type(&mut tc).expect("all four bound");
    assert_eq!(
        tc.st.terms.view_sort(ty.sort),
        crate::syntax_internal::Sort::LevelUniv
    );
    assert!(matches!(tc.st.terms.view(ty.term), Term::Def(q, _) if q == QNameId(91)));
    assert_eq!(level_type_(&mut tc), Some(ty));

    // `isLevelType` agrees, and says no to something else.
    let mut tc = f.tc();
    assert!(is_level_type(&mut tc, ty).unwrap());
    let other = tc.st.terms.def(Tier::Persistent, QNameId(99), &[]);
    let set0 = f.set0;
    let mut tc = f.tc();
    assert!(!is_level_type(
        &mut tc,
        Type {
            sort: set0,
            term: other
        }
    )
    .unwrap());
}

/* -------------------------------------------------------------------------- */
/* litType                                                                    */
/* -------------------------------------------------------------------------- */

#[test]
fn lit_type_requires_zero_and_suc_for_a_positive_nat() {
    let mut f = fix();
    let zero = f.con_head(20);
    let suc = f.con_head(21);
    f.add_def(10, Defn::Axiom { constr_transp: false });

    {
        let mut tc = f.tc();
        assert!(lit_type(&mut tc, &Literal::LitNat(0u32.into())).is_err());
    }
    // Binding NATURAL alone is not enough: `litType` forces ZERO too.
    let nat = f.def(10, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinNat, nat).unwrap();
    assert!(lit_type(&mut tc, &Literal::LitNat(0u32.into())).is_err());

    let z = f.con(zero, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinZero, z).unwrap();
    // `0` is now fine, but `1` needs SUC as well.
    assert_eq!(
        lit_type(&mut tc, &Literal::LitNat(0u32.into()))
            .expect("NATURAL and ZERO suffice for 0")
            .term,
        nat
    );
    assert!(lit_type(&mut tc, &Literal::LitNat(1u32.into())).is_err());

    let s = f.con(suc, &[]);
    let mut tc = f.tc();
    bind_builtin_name(&mut tc, BuiltinId::BuiltinSuc, s).unwrap();
    assert_eq!(
        lit_type(&mut tc, &Literal::LitNat(1u32.into()))
            .expect("all three bound")
            .term,
        nat
    );
}

/* -------------------------------------------------------------------------- */
/* The generation counter                                                     */
/* -------------------------------------------------------------------------- */

#[test]
fn a_binding_invalidates_the_reduction_cache() {
    // A term reduced *before* the pragmas must not be served from the whnf memo
    // afterwards: the table is an input to reduction, so changing it changes the
    // answer.  That is why `refresh_derived_registries` bumps the generation.
    let mut f = fix();
    let (zero, suc) = peano(&mut f);
    let three = f.nat(3);
    let z = f.con(zero, &[]);
    let t = f.def(200, &[three, z]);

    let mut tc = f.tc();
    let _ = crate::reduce::whnf(&mut tc, t).expect("reduction");
    let g0 = f.st.reduce_generation();

    bind_peano(&mut f, zero, suc);
    assert!(
        f.st.reduce_generation() > g0,
        "binding a builtin must invalidate the reduction cache"
    );

    let mut tc = f.tc();
    let n = crate::reduce::normalise(&mut tc, t).expect("normalise");
    // The literal, since whnf ports `reduceNat`; a stale memo would have
    // served the stuck term from before the pragmas instead.
    assert_eq!(f.show(n), "3");
}

#[test]
fn re_deriving_an_unchanged_table_does_not_churn_the_generation() {
    let mut f = fix();
    bind_interval(&mut f);
    let g0 = f.st.reduce_generation();
    refresh_derived_registries(&mut f.st);
    refresh_derived_registries(&mut f.st);
    assert_eq!(f.st.reduce_generation(), g0);
}

