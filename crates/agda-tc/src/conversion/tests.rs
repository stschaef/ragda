//! Tests for the conversion checker, the pattern unifier and the constraint
//! solver.
//!
//! These are not shape assertions: every one of them runs the real
//! `compareTerm`/`compareSort`/`compareLevel` over real arena terms, and the
//! solver tests check the *solution recorded in the meta store*, not just that
//! a call returned `Ok`.

mod lossy;
mod records;
mod solver;

use super::*;
use crate::conversion::levels::{self, LevelView};
use crate::conversion::sorts;
use crate::monad::base::{Comparison, Judgement, MetaInstantiation, Tc, TCErr};
use crate::monad::context::CxEntry;
use crate::monad::state::{
    Constraint, Definition, Defn, DatatypeData, FunctionData, FunctionFlags, IsAbstract,
    IsOpaque, Language, Polarity, TCState,
};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Blocker, ConHead, Dom, Elim, PlusLevel, QNameId, SortId, Tele,
    TeleEntry, Term, TermId, Tier, Type, Univ,
};
use crate::telescope::Teletype;
use agda_syntax::common::{
    default_arg_info, ConOrigin, DataOrRecord, Induction, MetaId,
};
use agda_syntax::top_level_module_name::ModuleNameHash;
use agda_utils::intern;

/* -------------------------------------------------------------------------- */
/* Fixture                                                                    */
/* -------------------------------------------------------------------------- */

struct Fix {
    st: TCState,
    info: ArgInfoId,
    /// `Set₀`, as a sort and as a type.
    set0: SortId,
    /// The type `Set₀`, i.e. `El Set₁ (Sort Set₀)`.
    ty_set0: Type,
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
        ty_set0: Type {
            sort: set1,
            term,
        },
    }
}

impl Fix {
    fn tc(&mut self) -> Tc<'_> {
        Tc::new(&mut self.st)
    }

    fn set(&mut self, n: u32) -> SortId {
        let l = self.st.terms.closed_level(Tier::Persistent, n);
        self.st.terms.univ_sort(Tier::Persistent, Univ::UType, l)
    }

    /// A postulated type `A : Set₀`, as a `QNameId` and a `Type`.
    fn postulate_type(&mut self, q: u32) -> Type {
        let name = QNameId(q);
        let ty = self.ty_set0;
        self.add_def(name, ty, Defn::Axiom { constr_transp: false });
        let term = self.st.terms.def(Tier::Persistent, name, &[]);
        Type {
            sort: self.set0,
            term,
        }
    }

    fn add_def(&mut self, name: QNameId, ty: Type, the_def: Defn) {
        let ty = self.st.terms.promote_ty(ty);
        self.st.add_definition(Definition {
            name,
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
            blocked: Blocker::always(),
            language: Language::WithoutK,
            the_def,
        });
    }

    /// A data type `D : Set₀` with one constructor `c : A → D`.
    fn data_with_con(&mut self, d: u32, c: u32, arg: Type) -> crate::syntax_internal::ConHeadId {
        let ty = self.ty_set0;
        let pty = self.st.terms.promote_ty(ty);
        self.add_def(
            QNameId(d),
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                    universe_check_off: false,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: Box::new([QNameId(c)]),
                sort: pty,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
                transp_ix: None,
            })),
        );
        let dty = self.st.terms.def(Tier::Persistent, QNameId(d), &[]);
        let dty = Type {
            sort: self.set0,
            term: dty,
        };
        let ch = self.st.terms.intern_con_head(ConHead {
            name: QNameId(c),
            data_record: DataOrRecord::IsData,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        });
        // `c : A → D`
        let dom = self.st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info: self.info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(arg.sort),
                value: arg.term,
            },
        );
        let cod = Abs {
            name: intern("_"),
            kind: AbsKind::NoAbs,
            body: dty,
        };
        let pi = self.st.terms.pi(Tier::Persistent, dom, cod);
        let cty = Type {
            sort: self.set0,
            term: pi,
        };
        self.add_def(
            QNameId(c),
            cty,
            Defn::Constructor(Box::new(crate::monad::state::ConstructorData {
inline: false,
                n_pars: 0,
                arity: 1,
                src_con: ch,
                data_name: QNameId(d),
                abstr: IsAbstract::ConcreteDef,
                inductive: Induction::Inductive,
                comp: None,
                proj: None,
                forced: Box::new([]),
                erased: None,
                erasure: false,
            })),
        );
        ch
    }

    /// A postulated function `f : A → A`.
    fn postulate_fun(&mut self, q: u32, a: Type) {
        let dom = self.st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info: self.info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        );
        let cod = Abs {
            name: intern("_"),
            kind: AbsKind::NoAbs,
            body: a,
        };
        let pi = self.st.terms.pi(Tier::Persistent, dom, cod);
        self.add_def(
            QNameId(q),
            Type {
                sort: self.set0,
                term: pi,
            },
            Defn::Axiom {
                constr_transp: false,
            },
        );
    }

    /// An absurd lambda: a function with exactly one clause and no body.
    fn absurd_fun(&mut self, q: u32, a: Type) {
        let clause = crate::syntax_internal::Clause {
            lhs_range: agda_syntax::position::Range::default(),
            full_range: agda_syntax::position::Range::default(),
            tel: Tele::empty(),
            named_pats: Box::new([]),
            body: None,
            ty: None,
            catchall: agda_syntax::common::Catchall::NoCatchall,
            recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
            unreachable: Some(false),
            ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
            where_module: None,
        };
        self.add_def(
            QNameId(q),
            a,
            Defn::Function(Box::new(FunctionData {
                clauses: Box::new([clause]),
                compiled: None,
                split_tree: None,
                treeless: None,
                mutual: None,
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                projection: None,
                flags: FunctionFlags(0),
                ext_lam: None,
                with: None,
                is_kan_op: None,
                inv: Default::default(),
                opaque: IsOpaque::TransparentDef,
            })),
        );
    }

    fn var(&mut self, i: u32) -> TermId {
        self.st.terms.var(Tier::Persistent, i, &[])
    }

    fn dom_of(&mut self, a: Type) -> crate::syntax_internal::DomId {
        self.st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info: self.info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        )
    }

    /// `(x : a) -> b`, with `b` not mentioning `x`.
    fn arrow(&mut self, a: Type, b: Type) -> Type {
        let dom = self.dom_of(a);
        let cod = Abs {
            name: intern("x"),
            kind: AbsKind::NoAbs,
            body: b,
        };
        let pi = self.st.terms.pi(Tier::Persistent, dom, cod);
        Type {
            sort: self.set0,
            term: pi,
        }
    }
}

/// Run `k` in a context extended by `n` copies of `a`, named `x0 … x(n-1)`.
fn in_context<R>(
    fx: &mut Fix,
    a: Type,
    n: u32,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let dom = fx.dom_of(a);
    let mut tc = fx.tc();
    let entries: Vec<CxEntry> = (0..n)
        .map(|i| CxEntry {
            name: intern(&format!("x{i}")),
            dom,
        })
        .collect();
    let tel = Tele {
        entries: entries
            .iter()
            .map(|e| TeleEntry {
                name: e.name,
                dom: e.dom,
            })
            .collect(),
    };
    tc.add_context_tele(&tel, k)
}

/* -------------------------------------------------------------------------- */
/* Level arithmetic                                                           */
/* -------------------------------------------------------------------------- */

#[test]
fn level_max_is_canonical() {
    let mut fx = fix();
    let a = fx.var(0);
    let b = fx.var(1);
    // `3 ⊔ (a+1) ⊔ (a+5) ⊔ (b+0)` keeps only the largest offset per atom ...
    let v = levels::level_max_view(
        &mut fx.st.terms,
        Tier::Persistent,
        3,
        &[
            PlusLevel { n: 1, atom: a },
            PlusLevel { n: 5, atom: a },
            PlusLevel { n: 0, atom: b },
        ],
    );
    assert_eq!(v.plus.len(), 2);
    assert_eq!(v.plus.iter().find(|p| p.atom == a).unwrap().n, 5);
    // ... and drops the closed part, because `a+5` already reaches past 3.
    assert_eq!(v.constant, 0);
    // Order-insensitive: the same summands in another order give the same
    // level, which is what makes `LevelId` equality sound.
    let w = levels::level_max_view(
        &mut fx.st.terms,
        Tier::Persistent,
        0,
        &[
            PlusLevel { n: 0, atom: b },
            PlusLevel { n: 5, atom: a },
        ],
    );
    assert_eq!(v, w);
    let lv = levels::alloc(&mut fx.st.terms, Tier::Persistent, &v);
    let lw = levels::alloc(&mut fx.st.terms, Tier::Persistent, &w);
    assert_eq!(lv, lw, "the persistent tier hash-conses equal levels");
}

#[test]
fn level_summands_are_ordered_by_ord_term_not_by_handle() {
    // `ℓ i1` written by the user (`ConOCon`) and `ℓ i1` reduced out of
    // `ℓ (φ ∨ i1)` (`ConOSystem`) are two handles for one atom under
    // upstream's `Eq Term`.  Allocated user-`i1` atom, then `ℓ φ`, then the
    // system one, `TermId` order put them on opposite sides of `ℓ φ`, so
    // `ℓ i1 ⊔ ℓ φ` and `ℓ φ ⊔ ℓ i1'` paired `ℓ i1` with `ℓ φ` positionally
    // and `equalLevel` failed — the warm/cold split of
    // `scripts/cubical-census/repro/iwc/IwcMain2.agda`.
    let mut fx = fix();
    let i_ty = fx.ty_set0;
    let ch = fx.data_with_con(900, 901, i_ty);
    let info = fx.info;
    let c_user = fx.st.terms.con(Tier::Persistent, ch, ConOrigin::ConOCon, &[]);
    let c_sys = fx.st.terms.con(Tier::Persistent, ch, ConOrigin::ConOSystem, &[]);
    let v0 = fx.var(0);
    let x = fx.st.terms.var(Tier::Persistent, 2, &[Elim::Apply(info, c_user)]);
    let y = fx.st.terms.var(Tier::Persistent, 2, &[Elim::Apply(info, v0)]);
    let x2 = fx.st.terms.var(Tier::Persistent, 2, &[Elim::Apply(info, c_sys)]);
    assert!(x < y && y < x2, "the handles straddle `ℓ φ`");
    let p = |atom| PlusLevel { n: 0, atom };
    let a = levels::level_max_view(&mut fx.st.terms, Tier::Persistent, 0, &[p(x), p(y)]);
    let b = levels::level_max_view(&mut fx.st.terms, Tier::Persistent, 0, &[p(y), p(x2)]);
    assert_eq!(a.plus.len(), 2);
    assert_eq!(b.plus.len(), 2);
    for (s, t) in a.plus.iter().zip(b.plus.iter()) {
        assert_eq!(
            crate::syntax_internal::ord::compare_term(&fx.st.terms, s.atom, t.atom),
            std::cmp::Ordering::Equal,
            "summands must pair up positionally: {a:?} vs {b:?}"
        );
    }
    // The arena's own constructor agrees with the smart constructor.
    let la = fx.st.terms.max_level(Tier::Persistent, 0, &[p(x), p(y)]);
    let lb = fx.st.terms.max_level(Tier::Persistent, 0, &[p(y), p(x2)]);
    let pa: Vec<TermId> = fx.st.terms.level_plus(la).iter().map(|q| q.atom).collect();
    let pb: Vec<TermId> = fx.st.terms.level_plus(lb).iter().map(|q| q.atom).collect();
    assert_eq!(pa, vec![y, x]);
    assert_eq!(pb, vec![y, x2]);
    // `levelMax`'s `fromListWith max` merges the two `ℓ i1`s, keeping the
    // larger offset and the smaller handle; it never merges `ℓ φ` into them.
    let m = levels::level_max_view(
        &mut fx.st.terms,
        Tier::Persistent,
        0,
        &[PlusLevel { n: 3, atom: x2 }, p(y), PlusLevel { n: 1, atom: x }],
    );
    assert_eq!(m.plus.as_slice(), &[p(y), PlusLevel { n: 3, atom: x }]);
    // And `equalLevel` accepts the two orders.
    let mut tc = fx.tc();
    assert!(levels::equal_level(&mut tc, &a, &b).is_ok());
}

#[test]
fn level_max_flattens_nested_level_atoms() {
    let mut fx = fix();
    let a = fx.var(0);
    // An atom that is itself `Level (2 ⊔ a)` at offset 3 must flatten to
    // `5 ⊔ (a+3)`.
    let inner = levels::level_max(
        &mut fx.st.terms,
        Tier::Persistent,
        2,
        &[PlusLevel { n: 0, atom: a }],
    );
    let inner_tm = fx.st.terms.level_term(Tier::Persistent, inner);
    let v = levels::level_max_view(
        &mut fx.st.terms,
        Tier::Persistent,
        0,
        &[PlusLevel {
            n: 3,
            atom: inner_tm,
        }],
    );
    assert_eq!(v.constant, 5);
    assert_eq!(v.plus.len(), 1);
    assert_eq!(v.plus[0].n, 3);
    assert_eq!(v.plus[0].atom, a);
}

/// `levelView'` decodes `primLevelZero`/`primLevelSuc`/`primLevelMax`
/// applications itself:
///
/// ```haskell
/// Def s [Apply arg]              | s == lsuc  -> levelSuc <$> view (unArg arg)
/// Def z []                       | z == lzero -> return $ ClosedLevel 0
/// Def m [Apply arg1, Apply arg2] | m == lmax  -> levelLub <$> view arg1 <*> view arg2
/// ```
///
/// This port has no native evaluator for the three primitives — a
/// `Defn::Primitive` reduces only through compiled clauses, and these have
/// none — so without these arms `a ⊔ b` stayed one opaque atom: `Set (a ⊔ b)`
/// and `Set (b ⊔ a)` were different levels, and `Set (a ⊔ a)` did not even
/// match `Set a`.  Both equalities are asserted below, and the third assertion
/// is the one that stops the decoding from being a blanket "levels are equal":
/// `a ⊔ b` is still not `a`.
#[test]
fn level_view_decodes_the_level_builtins() {
    use crate::monad::builtin::bind_builtin_name;
    use agda_syntax::builtin::BuiltinId;

    let mut fx = fix();
    // Four postulates standing in for `Agda.Primitive`'s level kit, plus two
    // level atoms `a` and `b`.
    for q in [10u32, 11, 12, 13, 14, 15] {
        let _ = fx.postulate_type(q);
    }
    let info = fx.info;
    let lzero = fx.st.terms.def(Tier::Persistent, QNameId(10), &[]);
    let lsuc = fx.st.terms.def(Tier::Persistent, QNameId(11), &[]);
    let lmax = fx.st.terms.def(Tier::Persistent, QNameId(12), &[]);
    let lvl = fx.st.terms.def(Tier::Persistent, QNameId(13), &[]);
    let a = fx.st.terms.def(Tier::Persistent, QNameId(14), &[]);
    let b = fx.st.terms.def(Tier::Persistent, QNameId(15), &[]);
    {
        let mut tc = fx.tc();
        for (id, t) in [
            (BuiltinId::BuiltinLevel, lvl),
            (BuiltinId::BuiltinLevelZero, lzero),
            (BuiltinId::BuiltinLevelSuc, lsuc),
            (BuiltinId::BuiltinLevelMax, lmax),
        ] {
            bind_builtin_name(&mut tc, id, t).expect("a fresh binding");
        }
    }
    let max = |fx: &mut Fix, x: TermId, y: TermId| {
        fx.st.terms.def(
            Tier::Persistent,
            QNameId(12),
            &[Elim::Apply(info, x), Elim::Apply(info, y)],
        )
    };
    let ab = max(&mut fx, a, b);
    let ba = max(&mut fx, b, a);
    let aa = max(&mut fx, a, a);
    let suc_a = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(11), &[Elim::Apply(info, a)]);
    let mut tc = fx.tc();
    let v_ab = levels::level_view(&mut tc, ab).expect("a level");
    let v_ba = levels::level_view(&mut tc, ba).expect("a level");
    let v_aa = levels::level_view(&mut tc, aa).expect("a level");
    let v_a = levels::level_view(&mut tc, a).expect("a level");
    let v_zero = levels::level_view(&mut tc, lzero).expect("a level");
    let v_suc_a = levels::level_view(&mut tc, suc_a).expect("a level");
    assert_eq!(v_ab.plus.len(), 2, "`a ⊔ b` has two summands, not one atom");
    assert_eq!(v_ab, v_ba, "`⊔` is commutative after canonicalisation");
    assert_eq!(v_aa, v_a, "`a ⊔ a` is `a`");
    assert_ne!(v_ab, v_a, "`a ⊔ b` is still not `a`");
    assert_eq!(v_zero, LevelView { constant: 0, plus: smallvec::smallvec![] });
    assert_eq!(v_suc_a, levels::level_suc(&v_a), "`lsuc a` is `a + 1`");
}

/// `syn_eq` reads an application of the level builtins as the level it
/// denotes when the other side is a level node: `lsuc a` against `a + 1` is
/// equal, against `a + 0` (or `a ⊔ a`) it is not, and `a ⊔ (a + 1)` against
/// `(a + 1) ⊔ a` is equal whatever order the summands are in.
#[test]
fn syntactic_equality_reads_the_level_builtins() {
    use crate::monad::builtin::bind_builtin_name;
    use crate::syntax_internal::PlusLevel;
    use agda_syntax::builtin::BuiltinId;

    let mut fx = fix();
    for q in [10u32, 11, 12, 13, 14] {
        let _ = fx.postulate_type(q);
    }
    let info = fx.info;
    let lzero = fx.st.terms.def(Tier::Persistent, QNameId(10), &[]);
    let lsuc = fx.st.terms.def(Tier::Persistent, QNameId(11), &[]);
    let lmax = fx.st.terms.def(Tier::Persistent, QNameId(12), &[]);
    let lvl = fx.st.terms.def(Tier::Persistent, QNameId(13), &[]);
    let a = fx.st.terms.def(Tier::Persistent, QNameId(14), &[]);
    {
        let mut tc = fx.tc();
        for (id, t) in [
            (BuiltinId::BuiltinLevel, lvl),
            (BuiltinId::BuiltinLevelZero, lzero),
            (BuiltinId::BuiltinLevelSuc, lsuc),
            (BuiltinId::BuiltinLevelMax, lmax),
        ] {
            bind_builtin_name(&mut tc, id, t).expect("a fresh binding");
        }
    }
    let suc_a = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(11), &[Elim::Apply(info, a)]);
    let node = |fx: &mut Fix, ps: &[(u32, TermId)]| {
        let ps: Vec<PlusLevel> = ps.iter().map(|&(n, atom)| PlusLevel { n, atom }).collect();
        let l = fx.st.terms.max_level(Tier::Scratch, 0, &ps);
        fx.st.terms.level_term(Tier::Scratch, l)
    };
    let a1 = node(&mut fx, &[(1, a)]);
    let a0 = node(&mut fx, &[(0, a)]);
    let mut tc = fx.tc();
    assert!(syn_eq::syntactic_equal(&mut tc, suc_a, a1).expect("no error"), "`lsuc a` is `a + 1`");
    assert!(syn_eq::syntactic_equal(&mut tc, a1, suc_a).expect("no error"), "symmetric");
    assert!(!syn_eq::syntactic_equal(&mut tc, suc_a, a0).expect("no error"), "`lsuc a` is not `a`");
    assert!(!syn_eq::syntactic_equal(&mut tc, a0, suc_a).expect("no error"), "symmetric");
}

#[test]
fn sub_level_and_max_diff() {
    let mut fx = fix();
    let a = fx.var(0);
    let v = LevelView {
        constant: 4,
        plus: smallvec::smallvec![PlusLevel { n: 2, atom: a }],
    };
    assert_eq!(
        levels::sub_level(2, &v),
        Some(LevelView {
            constant: 2,
            plus: smallvec::smallvec![PlusLevel { n: 0, atom: a }],
        })
    );
    assert_eq!(levels::sub_level(3, &v), None);

    // `levelMaxDiff (a ⊔ 4) (a) = 4`
    let b = LevelView {
        constant: 0,
        plus: smallvec::smallvec![PlusLevel { n: 2, atom: a }],
    };
    assert_eq!(levels::level_max_diff(&fx.st.terms, &v, &b), Some(LevelView::closed(4)));
    // and there is no `c` with `a = c ⊔ (a ⊔ 4)`.
    assert_eq!(levels::level_max_diff(&fx.st.terms, &b, &v), None);
}

#[test]
fn leq_level_decides_closed_levels() {
    let mut fx = fix();
    let mut tc = fx.tc();
    assert!(levels::leq_level(&mut tc, &LevelView::closed(3), &LevelView::closed(5)).is_ok());
    assert!(levels::leq_level(&mut tc, &LevelView::closed(5), &LevelView::closed(5)).is_ok());
    assert!(
        levels::leq_level(&mut tc, &LevelView::closed(5), &LevelView::closed(3)).is_err(),
        "5 =< 3 must be a conversion error, not a postponement"
    );
    assert!(levels::equal_level(&mut tc, &LevelView::closed(2), &LevelView::closed(2)).is_ok());
    assert!(levels::equal_level(&mut tc, &LevelView::closed(2), &LevelView::closed(3)).is_err());
}

/// `a =< a` for a level *variable* `a`, when the two sides are two separately
/// allocated scratch nodes.
///
/// This is the shape [`crate::reduce::normalise`] hands `leqLevel`: it
/// allocates into the scratch tier, which is deliberately *not* hash-consed,
/// so two structurally identical atoms come back with different `TermId`s.
/// `subsumes` compares atoms by id, so without the promotion in
/// `normalise_level` every one of these comparisons failed — which rejected
/// every universe-polymorphic data type, since `fitsIn` checks the
/// constructor's sort against the data type's with `leqSort`.
///
/// The `assert_ne!` is load-bearing: if the scratch tier ever started
/// interning, the rest of the test would pass for the wrong reason.
#[test]
fn leq_level_is_reflexive_on_a_scratch_allocated_level_variable() {
    let mut fx = fix();
    let a1 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let a2 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    assert_ne!(a1, a2, "the scratch tier is not interned; see the doc comment");

    let mut tc = fx.tc();
    let (la, lb) = (levels::atomic(a1), levels::atomic(a2));
    assert!(
        levels::leq_level(&mut tc, &la, &lb).is_ok(),
        "a =< a must hold by reflexivity"
    );
    assert!(levels::equal_level(&mut tc, &la, &lb).is_ok(), "a == a");
    // `a =< a + 1` and `a + 1 </= a`: the offsets still have to be compared.
    let lb1 = levels::level_suc(&lb);
    assert!(levels::leq_level(&mut tc, &la, &lb1).is_ok(), "a =< a + 1");
    assert!(
        levels::leq_level(&mut tc, &lb1, &la).is_err(),
        "a + 1 =< a must still be refused"
    );
    // A *different* variable must still not compare: `b =< a` is not provable.
    let c = tc.st.terms.var(Tier::Scratch, 3, &[]);
    let lc = levels::atomic(c);
    assert!(
        levels::leq_level(&mut tc, &lc, &la).is_err(),
        "@3 =< @2 is not reflexivity and must be refused"
    );
}

/// The same, one layer up: `leqSort (Set a) (Set a)`.  This is the exact
/// comparison `fitsIn` makes for `data D {a} (A : Set a) (x : A) : Set a`.
#[test]
fn leq_sort_is_reflexive_on_a_scratch_allocated_universe_polymorphic_sort() {
    let mut fx = fix();
    let set_var = |fx: &mut Fix, i: u32| -> SortId {
        let a = fx.st.terms.var(Tier::Scratch, i, &[]);
        let l = fx
            .st
            .terms
            .max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: a }]);
        fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, l)
    };
    let s1 = set_var(&mut fx, 2);
    let s2 = set_var(&mut fx, 2);
    let s3 = set_var(&mut fx, 3);
    assert_ne!(s1, s2, "the scratch tier is not interned");

    let mut tc = fx.tc();
    assert!(sorts::leq_sort(&mut tc, s1, s2).is_ok(), "Set a =< Set a");
    assert!(sorts::equal_sort(&mut tc, s1, s2).is_ok(), "Set a == Set a");
    assert!(
        sorts::leq_sort(&mut tc, s3, s1).is_err(),
        "Set b =< Set a must still be refused"
    );
}

/* -------------------------------------------------------------------------- */
/* Sorts                                                                      */
/* -------------------------------------------------------------------------- */

#[test]
fn compare_sort_decides_universes() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let s1 = fx.set(1);
    let mut tc = fx.tc();
    assert!(sorts::equal_sort(&mut tc, s0, s0).is_ok());
    assert!(sorts::leq_sort(&mut tc, s0, s1).is_ok());
    assert!(sorts::leq_sort(&mut tc, s1, s0).is_err());
    assert!(sorts::equal_sort(&mut tc, s0, s1).is_err());
}

#[test]
fn sort_reduction_computes_univ_fun_and_pi_sorts() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let s1 = fx.set(1);
    let s2 = fx.set(2);
    let a = fx.postulate_type(1);
    let dom = fx.dom_of(a);

    // `univSort (Set 0) = Set 1`.
    let us = fx.st.terms.univ_sort_of(Tier::Persistent, s0);
    // `funSort (Set 0) (Set 1) = Set 1`.
    let fs = fx.st.terms.fun_sort(Tier::Persistent, s0, s1);
    // `piSort a (Set 1) (λ_. Set 2) = Set 2` (non-dependent codomain).
    let ps = fx.st.terms.pi_sort(
        Tier::Persistent,
        dom,
        s1,
        Abs {
            name: intern("x"),
            kind: AbsKind::NoAbs,
            body: s2,
        },
    );

    let mut tc = fx.tc();
    assert!(sorts::equal_sort(&mut tc, us, s1).is_ok(), "univSort Set0 = Set1");
    assert!(sorts::equal_sort(&mut tc, fs, s1).is_ok(), "funSort Set0 Set1 = Set1");
    assert!(sorts::equal_sort(&mut tc, ps, s2).is_ok(), "piSort _ Set1 Set2 = Set2");
    assert!(sorts::equal_sort(&mut tc, us, s2).is_err());
}

#[test]
fn a_dependent_pi_sort_lands_in_set_omega() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let a = fx.postulate_type(1);
    let dom = fx.dom_of(a);
    // `(x : A) -> Set x`: the codomain sort mentions `x` strongly rigidly, so
    // `piSort` is `Setω`.
    let v0 = fx.var(0);
    let l = levels::level_max(
        &mut fx.st.terms,
        Tier::Persistent,
        0,
        &[PlusLevel { n: 0, atom: v0 }],
    );
    let dep = fx
        .st
        .terms
        .univ_sort(Tier::Persistent, Univ::UType, l);
    let ps = fx.st.terms.pi_sort(
        Tier::Persistent,
        dom,
        s0,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: dep,
        },
    );
    let omega = fx.st.terms.inf_sort(Tier::Persistent, Univ::UType, 0);
    let mut tc = fx.tc();
    let r = sorts::reduce_sort(&mut tc, ps).unwrap();
    assert!(sorts::equal_sort(&mut tc, *r.value(), omega).is_ok());
}

/* -------------------------------------------------------------------------- */
/* Conversion                                                                 */
/* -------------------------------------------------------------------------- */

#[test]
fn identical_terms_are_equal_for_free() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let v = fx.var(0);
    let f = fx.st.terms.def(Tier::Persistent, QNameId(2), &[Elim::Apply(fx.info, v)]);
    in_context(&mut fx, a, 1, |tc| {
        assert!(super::equal_term(tc, a, f, f).is_ok());
    });
}

#[test]
fn neutral_spines_are_compared_pointwise() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let x = fx.var(0);
    let y = fx.var(1);
    let info = fx.info;
    let fx_ = fx.st.terms.def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, x)]);
    let fy = fx.st.terms.def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, y)]);
    in_context(&mut fx, a, 2, |tc| {
        assert!(super::equal_term(tc, a, fx_, fx_).is_ok());
        assert!(
            super::equal_term(tc, a, fx_, fy).is_err(),
            "f x = f y must fail: x and y are distinct variables"
        );
    });
}

/// `absBody`, not `unAbs`.
///
/// `compareDom` runs its continuation *inside* the binder, and a `NoAbs` body
/// still lives outside it, so entering the binder to compare it must raise it
/// by one.  `(x : A) → f y` has two spellings that both reach `equalFun`:
/// `Abs "x" (f @1)`, which a named binder (`A.Pi`) produces, and
/// `NoAbs (f @0)`, which `A → B` (`A.Fun`) produces.  They denote the same
/// type and must compare equal.
///
/// Reading `.body` on both sides instead compared `f @1` with `f @0` and
/// rejected it.  That is what made `f = _::_` fail where `f x xs = x :: xs`
/// checked — the constructor's declared type `(x : A) (xs : List A) → List A`
/// is a named telescope, the ascription `A → List A → List A` is not — and it
/// is why `LIST`/`NIL`/`CONS` could not be bound in `rules::builtin`.
///
/// The second half is the half that matters: raising must not make *everything*
/// equal.  `(x : A) → f x` names the bound variable and is a different type.
#[test]
fn a_no_abs_codomain_is_raised_before_it_is_compared() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let info = fx.info;
    let set0 = fx.set0;
    let v0 = fx.var(0);
    let v1 = fx.var(1);
    let f0 = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, v0)]);
    let f1 = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, v1)]);
    let ty0 = Type {
        sort: set0,
        term: f0,
    };
    let ty1 = Type {
        sort: set0,
        term: f1,
    };
    let dom = fx.dom_of(a);
    // `(x : A) → f y`, with the body *under* the binder: `y` is `@1`.
    let abs_ok = fx.st.terms.pi(
        Tier::Persistent,
        dom,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: ty1,
        },
    );
    // `(x : A) → f x`: the same shape, naming the *bound* variable.
    let abs_bad = fx.st.terms.pi(
        Tier::Persistent,
        dom,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: ty0,
        },
    );
    let abs_ok = Type {
        sort: set0,
        term: abs_ok,
    };
    let abs_bad = Type {
        sort: set0,
        term: abs_bad,
    };
    // `A → f y`, with the body *outside* the binder: `y` is `@0`.
    let no_abs = fx.arrow(a, ty0);
    in_context(&mut fx, a, 1, |tc| {
        assert!(
            super::compare_type(tc, Comparison::CmpEq, abs_ok, no_abs).is_ok(),
            "the Abs and NoAbs spellings of `(x : A) → f y` must be equal"
        );
        assert!(
            super::compare_type(tc, Comparison::CmpEq, abs_bad, no_abs).is_err(),
            "`(x : A) → f x` is not `(x : A) → f y`; the raise must not be a no-op"
        );
    });
}

#[test]
fn eta_holds_at_function_types() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let ata = fx.arrow(a, a);
    let info = fx.info;
    // `f` and `λ x → f x` are equal at `A → A`.
    let f = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let v0 = fx.var(0);
    let fx0 = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, v0)]);
    let lam = fx.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: fx0,
        },
    );
    let mut tc = fx.tc();
    assert!(
        super::equal_term(&mut tc, ata, f, lam).is_ok(),
        "eta: f = λ x → f x"
    );
    assert!(super::equal_term(&mut tc, ata, lam, f).is_ok());
}

#[test]
fn constructors_are_compared_at_their_argument_types() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let ch = fx.data_with_con(3, 4, a);
    let dty_term = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let dty = Type {
        sort: fx.set0,
        term: dty_term,
    };
    let info = fx.info;
    let x = fx.var(0);
    let y = fx.var(1);
    let cx = fx
        .st
        .terms
        .con(Tier::Persistent, ch, ConOrigin::ConOCon, &[Elim::Apply(info, x)]);
    let cy = fx
        .st
        .terms
        .con(Tier::Persistent, ch, ConOrigin::ConOCon, &[Elim::Apply(info, y)]);
    in_context(&mut fx, a, 2, |tc| {
        assert!(super::equal_term(tc, dty, cx, cx).is_ok());
        assert!(super::equal_term(tc, dty, cx, cy).is_err());
    });
}

#[test]
fn pi_types_compare_domain_and_codomain() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let b = fx.postulate_type(2);
    let aa = fx.arrow(a, a);
    let ab = fx.arrow(a, b);
    let mut tc = fx.tc();
    assert!(super::equal_type(&mut tc, aa, aa).is_ok());
    assert!(super::equal_type(&mut tc, aa, ab).is_err());
}

/// A name for `both_absurd`'s guard to read, interned so that `Terms::qname`
/// can find it.  `QNameId` is the index into that table, so the returned
/// handle is what the rest of the fixture must use.
fn intern_named(fx: &mut Fix, s: &str) -> QNameId {
    use agda_syntax::abstract_syntax::name::{ModuleName, Name, NameId, QName};
    use agda_syntax::concrete::name::{Name as CName, NameInScope, NamePart};
    use agda_syntax::fixity::Fixity_;
    use agda_syntax::position::Range;
    use agda_syntax::top_level_module_name::boot::ModuleNameHash;
    use agda_utils::{intern, List1};
    let cn = |t: &str| CName::Name {
        range: Range::None,
        in_scope: NameInScope::InScope,
        parts: List1::from_vec(vec![NamePart::Id(intern(t))]).unwrap().into(),
    };
    let mk = |t: &str, id: u64| Name::from(agda_syntax::abstract_syntax::name::NameData {
        id: NameId(id, ModuleNameHash(7)),
        concrete: cn(t),
        canonical: cn(t),
        binding_site: Range::None,
        fixity: Fixity_::default(),
        is_record_name: false,
    });
    let n = fx.st.terms.qnames().len() as u64;
    fx.st.terms.intern_qname(QName::new(
        ModuleName::from_list(vec![mk("M", 1000 + n)]),
        mk(s, n),
    ))
}

/// `bothAbsurd` is about the **generated** `.absurdlambda`, not about any
/// function with a bodiless clause.
///
/// This test used to assert the opposite — that two bodiless functions with
/// arbitrary names compare equal — which is what made
/// `~/agda/test/Fail/Issue2580` exit 0: `abort A {}` is bodiless, so
/// `abort Bool {x}` and `abort Bool {y}` took this arm and were never
/// compared at all.  `agda` 2.9.0 reports `[UnequalTerms]`.
#[test]
fn both_absurd_needs_the_generated_name_not_just_a_missing_body() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    // Two bodiless functions the *user* could have written.
    let f = intern_named(&mut fx, "abort");
    let g = intern_named(&mut fx, "abort2");
    fx.absurd_fun(f.0, a);
    fx.absurd_fun(g.0, a);
    assert!(
        !both_absurd(&fx.tc(), f, g),
        "a user-written absurd match is not an absurd lambda"
    );
    let ft = fx.st.terms.def(Tier::Persistent, f, &[]);
    let gt = fx.st.terms.def(Tier::Persistent, g, &[]);
    let mut tc = fx.tc();
    assert!(
        super::equal_term(&mut tc, a, ft, gt).is_err(),
        "two distinct heads must not compare equal"
    );
}

/// The other half: the generated name *does* take the arm, provided the
/// double check upstream also makes (a single clause with no body) passes.
#[test]
fn both_absurd_lambdas_are_equal() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let f = intern_named(&mut fx, ".absurdlambda");
    let g = intern_named(&mut fx, ".absurdlambda");
    fx.absurd_fun(f.0, a);
    fx.absurd_fun(g.0, a);
    assert!(both_absurd(&fx.tc(), f, g));
    let ft = fx.st.terms.def(Tier::Persistent, f, &[]);
    let gt = fx.st.terms.def(Tier::Persistent, g, &[]);
    let mut tc = fx.tc();
    assert!(super::equal_term(&mut tc, a, ft, gt).is_ok());
}

/* -------------------------------------------------------------------------- */
/* Metavariables                                                              */
/* -------------------------------------------------------------------------- */

/// Create `?m : a` in the current context, and return the meta together with
/// `?m` applied to the context.
fn new_meta(tc: &mut Tc<'_>, a: Type) -> (MetaId, TermId) {
    crate::meta_vars::new_value_meta(tc, a).unwrap()
}

fn solution(fx: &Fix, m: MetaId) -> Option<(usize, TermId)> {
    match fx.st.meta(m).instantiation {
        MetaInstantiation::InstV(i) => {
            let inst = fx.st.instantiation(i);
            Some((inst.tel.len(), inst.body.get()))
        }
        _ => None,
    }
}

#[test]
fn pattern_unification_solves_a_meta() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let m = in_context(&mut fx, a, 2, |tc| {
        let (m, mt) = new_meta(tc, a);
        // `?m x0 x1 =?= x1`, where the context is `x0 x1` and `x1` is de Bruijn
        // index 0.
        let target = tc.st.terms.var(Tier::Scratch, 0, &[]);
        super::equal_term(tc, a, mt, target).unwrap();
        m
    });
    let (arity, body) = solution(&fx, m).expect("the meta must be solved");
    assert_eq!(arity, 2, "the solution abstracts over both context variables");
    // The body is `x1`, which inside the meta's own telescope is index 0.
    assert!(matches!(fx.st.terms.view(body), Term::Var(0, _)), "{body:?}");
}

#[test]
fn a_solved_meta_instantiates_to_the_right_argument() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let info = fx.info;
    let m = in_context(&mut fx, a, 2, |tc| {
        let (m, mt) = new_meta(tc, a);
        let target = tc.st.terms.var(Tier::Scratch, 1, &[]);
        super::equal_term(tc, a, mt, target).unwrap();
        m
    });
    // `?m u v` must instantiate to `u`, the *first* context variable.
    let u = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let v = fx.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let app = fx.st.terms.meta_v(
        Tier::Persistent,
        m,
        &[Elim::Apply(info, u), Elim::Apply(info, v)],
    );
    let mut tc = fx.tc();
    let r = crate::reduce::instantiate(&mut tc, app).unwrap();
    assert_eq!(r, u, "?m u v must be u");
}

#[test]
fn the_occurs_check_rejects_a_self_referential_solution() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let ch = fx.data_with_con(3, 4, a);
    let info = fx.info;
    let r = in_context(&mut fx, a, 1, |tc| {
        let (m, mt) = new_meta(tc, a);
        // `?m x =?= c (?m x)`: the meta occurs strongly rigidly under a
        // constructor, so there is no solution.
        let inner = tc
            .st
            .terms
            .con(Tier::Scratch, ch, ConOrigin::ConOCon, &[Elim::Apply(info, mt)]);
        let sp = tc.st.terms.spine(mt).to_vec();
        let vars = crate::free::free_var_map(&mut tc.st.terms, &sp);
        (m, crate::meta_vars::occurs::occurs_check(tc, m, &vars, inner))
    });
    assert!(r.1.is_err(), "occursCheck must reject ?m := c (?m x)");
    assert!(
        solution(&fx, r.0).is_none(),
        "and it must leave the meta unsolved"
    );
}

#[test]
fn the_occurs_check_rejects_an_out_of_scope_variable() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    // A meta created in the *empty* context cannot depend on a variable.
    let mut tc = fx.tc();
    let (m, _) = new_meta(&mut tc, a);
    drop(tc);
    let r = in_context(&mut fx, a, 1, |tc| {
        let v = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let empty = crate::free::VarMap::new();
        crate::meta_vars::occurs::occurs_check(tc, m, &empty, v)
    });
    assert!(r.is_err(), "?m (created in []) := x must be rejected");
}

#[test]
fn a_non_pattern_spine_does_not_solve_the_meta() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let ch = fx.data_with_con(3, 4, a);
    let info = fx.info;
    let dty_term = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let dty = Type {
        sort: fx.set0,
        term: dty_term,
    };
    let m = in_context(&mut fx, a, 1, |tc| {
        // `?m : D` in context `x : A`, but applied to `c x` rather than `x`.
        let tel = tc.context_telescope();
        let mm = crate::meta_vars::new_meta_with(
            tc,
            Judgement::HasType {
                cmp: Comparison::CmpLeq,
                ty: Teletype { tel, ty: dty },
            },
            crate::monad::base::MetaKind::Normal,
            MetaInstantiation::OpenMeta(crate::monad::base::MetaKind::Normal),
        )
        .unwrap();
        let x = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let cx = tc
            .st
            .terms
            .con(Tier::Scratch, ch, ConOrigin::ConOCon, &[Elim::Apply(info, x)]);
        let mt = tc.st.terms.meta_v(Tier::Scratch, mm, &[Elim::Apply(info, cx)]);
        // `?m (c x) =?= c x` is *not* a Miller pattern.  It must not be
        // silently solved; either it postpones or it errors, but the meta
        // stays open.
        let _ = super::equal_term(tc, dty, mt, cx);
        mm
    });
    assert!(
        solution(&fx, m).is_none(),
        "a constructor in the spine is matchable, so nothing may be assigned"
    );
}

#[test]
fn comparing_a_meta_with_itself_prunes_the_differing_argument() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let info = fx.info;
    let m = in_context(&mut fx, a, 2, |tc| {
        let (m, _) = new_meta(tc, a);
        let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let x1 = tc.st.terms.var(Tier::Scratch, 1, &[]);
        // `?m x1 x0 =?= ?m x1 x1`: the second argument differs, so it is
        // pruned away.
        let lhs = tc.st.terms.meta_v(
            Tier::Scratch,
            m,
            &[Elim::Apply(info, x1), Elim::Apply(info, x0)],
        );
        let rhs = tc.st.terms.meta_v(
            Tier::Scratch,
            m,
            &[Elim::Apply(info, x1), Elim::Apply(info, x1)],
        );
        let _ = super::equal_term(tc, a, lhs, rhs);
        m
    });
    let (arity, body) = solution(&fx, m).expect("pruning solves the old meta");
    assert_eq!(arity, 2);
    // The solution is a *smaller* meta applied to the surviving argument only.
    let Term::MetaV(m2, _) = fx.st.terms.view(body) else {
        panic!("expected the pruned meta, got {:?}", fx.st.terms.view(body));
    };
    assert_ne!(m2, m);
    assert_eq!(
        fx.st.terms.spine(body).len(),
        1,
        "the pruned meta takes one argument, not two"
    );
}

#[test]
fn killing_no_arguments_is_a_no_op() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let (m, r) = in_context(&mut fx, a, 2, |tc| {
        let (m, _) = new_meta(tc, a);
        let r = crate::meta_vars::occurs::kill_args(tc, &[false, false], m).unwrap();
        (m, r)
    });
    assert_eq!(r, crate::meta_vars::occurs::PruneResult::NothingToPrune);
    assert!(solution(&fx, m).is_none());
}

#[test]
fn a_frozen_meta_is_never_assigned() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let m = in_context(&mut fx, a, 1, |tc| {
        let (m, mt) = new_meta(tc, a);
        tc.st.set_frozen(m, crate::monad::base::Frozen::Frozen);
        let target = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let _ = super::equal_term(tc, a, mt, target);
        m
    });
    assert!(solution(&fx, m).is_none(), "a frozen meta must stay open");
}

/* -------------------------------------------------------------------------- */
/* Levels and sorts through the solver                                        */
/* -------------------------------------------------------------------------- */

#[test]
fn a_level_meta_is_solved_by_a_sort_comparison() {
    use crate::monad::builtin::bind_builtin_name;
    use agda_syntax::builtin::BuiltinId;
    let mut fx = fix();
    let s0 = fx.set(0);
    // `newLevelMeta` is `=<< levelType`, which requires the level kit
    // (`requireLevels`): four postulates stand in for `Agda.Primitive`'s.
    for q in [10u32, 11, 12, 13] {
        let _ = fx.postulate_type(q);
    }
    let kit: Vec<TermId> = [10u32, 11, 12, 13]
        .iter()
        .map(|q| fx.st.terms.def(Tier::Persistent, QNameId(*q), &[]))
        .collect();
    let mut tc = fx.tc();
    for (id, t) in [
        (BuiltinId::BuiltinLevelZero, kit[0]),
        (BuiltinId::BuiltinLevelSuc, kit[1]),
        (BuiltinId::BuiltinLevelMax, kit[2]),
        (BuiltinId::BuiltinLevel, kit[3]),
    ] {
        bind_builtin_name(&mut tc, id, t).expect("a fresh binding");
    }
    let lm = crate::meta_vars::new_level_meta(&mut tc).unwrap();
    let sm = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, lm);
    // `Set ?l =< Set 0` forces `?l = 0`.
    sorts::leq_sort(&mut tc, sm, s0).unwrap();
    let lv = levels::view(&tc.st.terms, lm);
    let atom = lv.plus[0].atom;
    let Term::MetaV(m, _) = tc.st.terms.view(atom) else {
        panic!("expected a level meta");
    };
    drop(tc);
    let (_, body) = solution(&fx, m).expect("the level meta must be solved");
    let Term::Level(l) = fx.st.terms.view(body) else {
        panic!("the solution must be a level, got {:?}", fx.st.terms.view(body));
    };
    let v = levels::view(&fx.st.terms, l);
    assert_eq!(v, LevelView::closed(0));
}

#[test]
fn a_sort_meta_is_solved_by_equal_sort() {
    let mut fx = fix();
    let s1 = fx.set(1);
    let mut tc = fx.tc();
    let sm = crate::meta_vars::new_sort_meta(&mut tc).unwrap();
    sorts::equal_sort(&mut tc, sm, s1).unwrap();
    let crate::syntax_internal::Sort::MetaS(m, _) = tc.st.terms.view_sort(sm) else {
        panic!("expected a sort meta");
    };
    drop(tc);
    let (_, body) = solution(&fx, m).expect("the sort meta must be solved");
    assert!(
        matches!(fx.st.terms.view(body), Term::Sort(s) if s == s1),
        "the solution must be Set 1"
    );
}

/* -------------------------------------------------------------------------- */
/* Constraints                                                                */
/* -------------------------------------------------------------------------- */

#[test]
fn a_blocked_comparison_parks_a_constraint_and_solving_the_meta_wakes_it() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let b = fx.postulate_type(2);
    let info = fx.info;
    // `?t : Set₀` is an unsolved *type*.  Comparing two terms at `?t` blocks.
    let mut tc = fx.tc();
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
    let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let set0_tm = tc.st.terms.sort_term(Tier::Persistent, s0);
    let ty_set0 = Type {
        sort: s1,
        term: set0_tm,
    };
    let (tm, tt) = new_meta(&mut tc, ty_set0);
    let blocked_ty = Type { sort: s0, term: tt };
    let u = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let v = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    // Two *distinct* neutral terms at a blocked type: the comparison cannot
    // be decided until `?t` is known.
    let before = tc.st.sleeping_constraints().count();
    let r = super::equal_term(&mut tc, blocked_ty, u, v);
    let after = tc.st.sleeping_constraints().count();
    let _ = (a, b, info);
    // It must not have errored: the answer is "not yet".
    assert!(r.is_ok(), "a blocked comparison must postpone, not fail");
    assert!(
        after > before,
        "a constraint must have been parked ({before} -> {after})"
    );
    // The parked constraint is indexed on `?t`.
    let c = tc.st.sleeping_constraints().last().unwrap();
    let mut ms = Vec::new();
    tc.st.constraint(c).unblocker.blocking_metas(&mut ms);
    assert_eq!(ms, vec![tm], "the constraint blocks on the type meta");
}

#[test]
fn waking_a_constraint_reruns_it_and_reports_the_real_error() {
    let mut fx = fix();
    let _a = fx.postulate_type(1);
    let _b = fx.postulate_type(2);
    let mut tc = fx.tc();
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
    let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let set0_tm = tc.st.terms.sort_term(Tier::Persistent, s0);
    let ty_set0 = Type {
        sort: s1,
        term: set0_tm,
    };
    let (tm, tt) = new_meta(&mut tc, ty_set0);
    let blocked_ty = Type { sort: s0, term: tt };
    let u = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let v = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    super::equal_term(&mut tc, blocked_ty, u, v).unwrap();
    assert_eq!(tc.st.sleeping_constraints().count(), 1);

    // Solve `?t := A` *directly*.  That wakes the constraint, which re-runs
    // `A =?= B` and now can decide it — and they differ, so it errors.
    //
    // Solving it through `equal_term` instead would not surface the error:
    // `compareAs`' meta shortcut wraps the assignment in `orelse`, which
    // upstream documents as catching *every* error and falling back.  That is
    // deliberate upstream behaviour, not a gap here.
    let a_term = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let r = crate::meta_vars::assign_term(&mut tc, tm, &[], a_term);
    assert!(
        r.is_err(),
        "waking the parked A =?= B must surface the conversion error"
    );
    assert!(
        !tc.st.is_open_meta(tm),
        "the type meta was solved on the way"
    );
    let _ = u;
    let _ = v;
}

#[test]
fn no_constraints_rejects_a_computation_that_postpones() {
    let mut fx = fix();
    let _a = fx.postulate_type(1);
    let _b = fx.postulate_type(2);
    let mut tc = fx.tc();
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
    let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let set0_tm = tc.st.terms.sort_term(Tier::Persistent, s0);
    let (_, tt) = new_meta(
        &mut tc,
        Type {
            sort: s1,
            term: set0_tm,
        },
    );
    let blocked_ty = Type { sort: s0, term: tt };
    let u = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let v = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    assert!(
        !super::try_conversion(&mut tc, |tc| super::equal_term(tc, blocked_ty, u, v)).unwrap(),
        "tryConversion must fail when the comparison only postpones"
    );
}

#[test]
fn the_constraint_wakeup_index_is_keyed_on_the_blocking_meta() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let mut tc = fx.tc();
    let (m1, _) = new_meta(&mut tc, a);
    let (m2, _) = new_meta(&mut tc, a);
    crate::constraints::add_constraint(
        &mut tc,
        Blocker::UnblockOnMeta(m2),
        Constraint::CheckMetaInst(m2),
    )
    .unwrap();
    assert_eq!(tc.st.sleeping_constraints().count(), 1);
    // Waking on an unrelated meta must not touch it.
    assert!(tc.st.wake_constraints_on_meta(m1).is_empty());
    assert_eq!(tc.st.sleeping_constraints().count(), 1);
    // Waking on its own meta moves it to the awake queue.
    assert_eq!(tc.st.wake_constraints_on_meta(m2).len(), 1);
    assert_eq!(tc.st.sleeping_constraints().count(), 0);
}

/* -------------------------------------------------------------------------- */
/* Blocker discipline                                                         */
/* -------------------------------------------------------------------------- */

#[test]
fn never_is_absorbing_for_both_and_neutral_for_either() {
    let m = MetaId::new(1, ModuleNameHash::NONE);
    let b = Blocker::UnblockOnMeta(m);
    // `either`'s unit is `never`; combining with it must not lose the blocker.
    assert_eq!(Blocker::never().either(b.clone()), b);
    assert_eq!(b.clone().either(Blocker::never()), b);
    // `both`'s unit is `always`.
    assert_eq!(Blocker::always().both(b.clone()), b);
    // and `both never b` is *not* `b`: `unblockOnAll` does not absorb `never`.
    assert_ne!(Blocker::never().both(b.clone()), b);
}

#[test]
fn unblock_on_any_meta_in_finds_nested_metas_and_is_never_when_there_are_none() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let info = fx.info;
    let mut tc = fx.tc();
    let (m, mt) = new_meta(&mut tc, a);
    // `mt` is a scratch id (metas are applied to the context in scratch), so
    // the application has to be scratch too.
    let inner = tc
        .st
        .terms
        .def(Tier::Scratch, QNameId(2), &[Elim::Apply(info, mt)]);
    let b = crate::meta_vars::unblock_on_any_meta_in(&mut tc, inner).unwrap();
    assert_eq!(b, Blocker::UnblockOnMeta(m));
    let closed = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    assert!(
        crate::meta_vars::unblock_on_any_meta_in(&mut tc, closed)
            .unwrap()
            .is_never(),
        "no metas means nothing will ever unblock it"
    );
}

/* -------------------------------------------------------------------------- */
/* Iteration, not recursion                                                   */
/* -------------------------------------------------------------------------- */

/// The spine walk must not use the Rust stack: a Rust test thread gets 2 MiB,
/// and `TCState::depth_limit` is budgeted against 8 MiB, so a recursive
/// `compareElims` would SIGSEGV long before the guard fired (trap 5).
#[test]
fn compare_elims_is_iterative_far_past_the_rust_stack() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    // `g : A -> A -> ... -> A`, 20000 arguments, applied to 20000 variables.
    const N: usize = 20_000;
    let mut ty = a;
    for _ in 0..N {
        ty = fx.arrow(a, ty);
    }
    fx.add_def(QNameId(7), ty, Defn::Axiom { constr_transp: false });
    let info = fx.info;
    let mut es: Vec<Elim> = Vec::with_capacity(N);
    for _ in 0..N {
        let v = fx.st.terms.var(Tier::Persistent, 0, &[]);
        es.push(Elim::Apply(info, v));
    }
    let g1 = fx.st.terms.def(Tier::Persistent, QNameId(7), &es);
    let g2 = fx.st.terms.def(Tier::Persistent, QNameId(7), &es);
    assert_eq!(g1, g2, "hash-consing makes these the same node");
    // Compare with the *last* argument different, so the walk cannot stop early
    // on syntactic equality of the whole spine.
    let mut es2 = es.clone();
    let other_var = fx.st.terms.var(Tier::Persistent, 1, &[]);
    es2[N - 1] = Elim::Apply(info, other_var);
    let g3 = fx.st.terms.def(Tier::Persistent, QNameId(7), &es2);
    in_context(&mut fx, a, 2, |tc| {
        assert!(super::equal_term(tc, a, g1, g1).is_ok());
        assert!(super::equal_term(tc, a, g1, g3).is_err());
    });
}

/// The occurs check runs over terms that came out of reduction, so it must not
/// recurse either.
#[test]
fn the_occurs_check_is_iterative() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let info = fx.info;
    // `f (f (f ... x))`, 20000 deep.
    const N: usize = 20_000;
    let mut t = fx.var(0);
    for _ in 0..N {
        t = fx
            .st
            .terms
            .def(Tier::Persistent, QNameId(2), &[Elim::Apply(info, t)]);
    }
    let r = in_context(&mut fx, a, 1, |tc| {
        let (m, mt) = new_meta(tc, a);
        let sp = tc.st.terms.spine(mt).to_vec();
        let vars = crate::free::free_var_map(&mut tc.st.terms, &sp);
        crate::meta_vars::occurs::occurs_check(tc, m, &vars, t)
    });
    assert!(r.is_ok(), "a 20000-deep solution must pass, not overflow");
}

/// `allMetas` shares work across a dag.  Without the visited set this term has
/// `2^n` paths and the walk does not terminate.
#[test]
fn all_metas_in_shares_a_dag() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.postulate_fun(2, a);
    let info = fx.info;
    let mut tc = fx.tc();
    let (m, mt) = new_meta(&mut tc, a);
    // `h t t` nested 40 deep: 2^40 paths, 40 nodes.
    let mut t = mt;
    for _ in 0..40 {
        t = tc.st.terms.def(
            Tier::Scratch,
            QNameId(2),
            &[Elim::Apply(info, t), Elim::Apply(info, t)],
        );
    }
    let mut out = Vec::new();
    crate::meta_vars::all_metas_in(&mut tc, t, &mut out);
    assert_eq!(out, vec![m]);
}

/* -------------------------------------------------------------------------- */
/* Interval                                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn the_interval_lattice_decides_de_morgan_identities() {
    use crate::conversion::cubical::{self, BoolSet};
    let mut fx = fix();
    // Register `i0`, `i1`, `primIMin`, `primIMax`, `primINeg`.
    let ity = fx.ty_set0;
    fx.add_def(QNameId(20), ity, Defn::Axiom { constr_transp: false });
    let izero = fx.st.terms.intern_con_head(ConHead {
        name: QNameId(21),
        data_record: DataOrRecord::IsData,
        inductive: Induction::Inductive,
        fields: Box::new([]),
    });
    let ione = fx.st.terms.intern_con_head(ConHead {
        name: QNameId(22),
        data_record: DataOrRecord::IsData,
        inductive: Induction::Inductive,
        fields: Box::new([]),
    });
    fx.st
        .set_cubical_names(crate::monad::state::CubicalNames {
            izero: Some(QNameId(21)),
            ione: Some(QNameId(22)),
            imin: Some(QNameId(23)),
            imax: Some(QNameId(24)),
            ineg: Some(QNameId(25)),
            interval: Some(QNameId(20)),
            is_one: None,
        });
    let info = fx.info;
    let i0 = fx
        .st
        .terms
        .con(Tier::Persistent, izero, ConOrigin::ConOSystem, &[]);
    let i1 = fx
        .st
        .terms
        .con(Tier::Persistent, ione, ConOrigin::ConOSystem, &[]);
    let x = fx.var(0);
    let neg_x = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(25), &[Elim::Apply(info, x)]);
    let x_or_negx = fx.st.terms.def(
        Tier::Persistent,
        QNameId(24),
        &[Elim::Apply(info, x), Elim::Apply(info, neg_x)],
    );
    let x_and_negx = fx.st.terms.def(
        Tier::Persistent,
        QNameId(23),
        &[Elim::Apply(info, x), Elim::Apply(info, neg_x)],
    );

    let mut tc = fx.tc();
    // `x ∨ ¬x` decomposes into two disjuncts, `x = i1` and `x = i0`.
    let d = cubical::decompose_interval(&mut tc, x_or_negx).unwrap();
    assert_eq!(d.len(), 2);
    assert!(cubical::is_canonical(&d));
    assert_eq!(d[0].0.get(&0).copied(), Some(BoolSet::singleton(true)));
    assert_eq!(d[1].0.get(&0).copied(), Some(BoolSet::singleton(false)));
    // `x ∧ ¬x` is the single inconsistent conjunct `x ∈ {i0, i1}`.
    let c = cubical::decompose_interval(&mut tc, x_and_negx).unwrap();
    assert_eq!(c.len(), 1);
    assert_eq!(c[0].0.get(&0).unwrap().to_singleton(), None);
    // `i1` is the top of the lattice and `i0` the bottom.
    let top = cubical::decompose_interval(&mut tc, i1).unwrap();
    let bot = cubical::decompose_interval(&mut tc, i0).unwrap();
    assert!(cubical::leq_interval(&mut tc, &bot, &top).unwrap());
    assert!(!cubical::leq_interval(&mut tc, &top, &bot).unwrap());
    // and `x ∧ ¬x ≤ x ∨ ¬x`.
    assert!(cubical::leq_interval(&mut tc, &c, &d).unwrap());
}

#[test]
fn compare_interval_accepts_de_morgan_equals() {
    use crate::conversion::cubical;
    let mut fx = fix();
    let ity = fx.ty_set0;
    fx.add_def(QNameId(20), ity, Defn::Axiom { constr_transp: false });
    fx.st
        .set_cubical_names(crate::monad::state::CubicalNames {
            izero: None,
            ione: None,
            imin: Some(QNameId(23)),
            imax: Some(QNameId(24)),
            ineg: Some(QNameId(25)),
            interval: Some(QNameId(20)),
            is_one: None,
        });
    let info = fx.info;
    let x = fx.var(0);
    let y = fx.var(1);
    // `x ∨ y` and `y ∨ x` are the same element of the lattice.
    let xy = fx.st.terms.def(
        Tier::Persistent,
        QNameId(24),
        &[Elim::Apply(info, x), Elim::Apply(info, y)],
    );
    let yx = fx.st.terms.def(
        Tier::Persistent,
        QNameId(24),
        &[Elim::Apply(info, y), Elim::Apply(info, x)],
    );
    let ity_ty = Type {
        sort: fx.set0,
        term: fx.st.terms.def(Tier::Persistent, QNameId(20), &[]),
    };
    let mut tc = fx.tc();
    assert!(
        cubical::compare_interval(&mut tc, Comparison::CmpEq, ity_ty, xy, yx).is_ok(),
        "x ∨ y = y ∨ x in the interval lattice"
    );
    // but `x` alone is not `x ∨ y`.
    assert!(cubical::compare_interval(&mut tc, Comparison::CmpEq, ity_ty, x, xy).is_err());
}

/// The dispatch, not the lattice: `equal_term` at type `I` must *reach*
/// [`cubical::compare_interval`].
///
/// This test exists because it did not.  `compare_interval` had no caller
/// outside the test above from the day it was written, so every comparison at
/// the interval went to `compare_atom` and was decided syntactically —
/// `x ∨ y` against `y ∨ x` was a `[UnequalTerms]`.  The whole lattice was dead
/// code, and dead code that is *also* a soundness-relevant gate (it is the
/// comparison `rules::def::system`'s coverage check makes) is this project's
/// signature defect.  `Conversion.hs:549`'s
/// `Def q [] | Just q == mI -> compareInterval cmp a' m n` is now in
/// `compare_term_at`; this is what keeps it there.
#[test]
fn equal_term_at_the_interval_reaches_the_lattice() {
    let mut fx = fix();
    let ity = fx.ty_set0;
    fx.add_def(QNameId(20), ity, Defn::Axiom { constr_transp: false });
    fx.st
        .set_cubical_names(crate::monad::state::CubicalNames {
            izero: None,
            ione: None,
            imin: Some(QNameId(23)),
            imax: Some(QNameId(24)),
            ineg: Some(QNameId(25)),
            interval: Some(QNameId(20)),
            is_one: None,
        });
    let info = fx.info;
    let x = fx.var(0);
    let y = fx.var(1);
    let xy = fx.st.terms.def(
        Tier::Persistent,
        QNameId(24),
        &[Elim::Apply(info, x), Elim::Apply(info, y)],
    );
    let yx = fx.st.terms.def(
        Tier::Persistent,
        QNameId(24),
        &[Elim::Apply(info, y), Elim::Apply(info, x)],
    );
    let ity_ty = Type {
        sort: fx.set0,
        term: fx.st.terms.def(Tier::Persistent, QNameId(20), &[]),
    };
    let mut tc = fx.tc();
    // `try_conversion`, not a bare `equal_term`: `compare_atom` on two `Def`s
    // of an axiom *postpones* rather than deciding, and `equal_term` then
    // returns `Ok` with a constraint parked.  The first draft of this test
    // asserted `is_ok()` and passed with the dispatch commented out — it was
    // measuring the postponement, not the lattice.  `try_conversion` wraps
    // `no_constraints`, so a parked constraint is a `false`.
    assert!(
        crate::conversion::try_conversion(&mut tc, |tc| {
            crate::conversion::equal_term(tc, ity_ty, xy, yx)
        })
        .unwrap(),
        "equal_term at type I must go through compareInterval, not compareAtom"
    );
    // The dispatch must not make the interval *more* equal than it is.
    assert!(!crate::conversion::try_conversion(&mut tc, |tc| {
        crate::conversion::equal_term(tc, ity_ty, x, xy)
    })
    .unwrap());
}

/* -------------------------------------------------------------------------- */
/* Polarity                                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn a_nonvariant_argument_is_not_compared() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let aa = fx.arrow(a, a);
    fx.add_def(QNameId(9), aa, Defn::Axiom { constr_transp: false });
    let info = fx.info;
    let x = fx.var(0);
    let y = fx.var(1);
    let f1 = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(9), &[Elim::Apply(info, x)]);
    let f2 = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(9), &[Elim::Apply(info, y)]);
    let head = fx.st.terms.def(Tier::Persistent, QNameId(9), &[]);
    in_context(&mut fx, a, 2, |tc| {
        let es1 = [Elim::Apply(info, x)];
        let es2 = [Elim::Apply(info, y)];
        assert!(
            super::compare_elims(tc, &[Polarity::Invariant], &[], aa, head, &es1, &es2)
                .is_err(),
            "invariant arguments are compared"
        );
        assert!(
            super::compare_elims(tc, &[Polarity::Nonvariant], &[], aa, head, &es1, &es2)
                .is_ok(),
            "nonvariant arguments are not"
        );
        let _ = (f1, f2);
    });
}

/* -------------------------------------------------------------------------- */
/* Deep inputs                                                                */
/* -------------------------------------------------------------------------- */

#[test]
fn deep_conversion_grows_the_stack_rather_than_overflowing() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    // 20,000 nested `Pi`s: `compareType` recurses once per binder, far more
    // than a 2 MiB test thread holds; `deeper` grows the stack on demand
    // (`agda_utils::stack`), so this is an answer, not an overflow.
    let mut ty = a;
    for _ in 0..20_000 {
        ty = fx.arrow(a, ty);
    }
    let mut tc = fx.tc();
    let r = super::equal_type(&mut tc, ty, ty);
    // Syntactic equality short-circuits, so force the walk with two distinct
    // but structurally similar types.
    assert!(r.is_ok());
    let b = fx.postulate_type(2);
    let mut ty2 = b;
    for _ in 0..20_000 {
        ty2 = fx.arrow(a, ty2);
    }
    let mut tc = fx.tc();
    let r = super::equal_type(&mut tc, ty, ty2);
    assert!(
        matches!(r, Err(TCErr::TypeError(_))),
        "deep comparison must fail at the bottom, never overflow the stack: {r:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* Canonical identity across the tier boundary                                */
/* -------------------------------------------------------------------------- */
//
// The persistent tier is hash-consed, so structural equality *is* handle
// equality there, and most of the checker's cheap tests rely on it.  The
// scratch tier deliberately is not, so a handle crossing the boundary only
// regains canonical identity if something re-canonicalises it.  The tests
// below pin down the two places that have to.

/// `promote_level` must re-canonicalise, not just rewrite the atoms.
///
/// A scratch level is canonical *with respect to scratch ids*.  Promotion
/// rewrites each atom to its interned counterpart, and that changes which
/// atoms compare equal: two structurally identical scratch atoms are two ids,
/// so `a ⊔ a` reaches the persistent tier as a two-summand level.  The
/// canonical form of that level is `a`, and the interner will only give the
/// two the same `LevelId` if the summand list is merged after the rewrite.
///
/// Without the canonicalisation in `Terms::max_level` this fails with two
/// distinct `LevelId`s for one level, which is the same silent over-rejection
/// as the one `levels::normalise_level` fixes: ids differ, so every downstream
/// id-equality test answers "not equal".
#[test]
fn promoting_a_level_merges_summands_that_only_the_interner_knows_are_equal() {
    let mut fx = fix();
    let a1 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let a2 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    assert_ne!(a1, a2, "the scratch tier is not interned; see the doc comment");
    let dup = fx.st.terms.max_level(
        Tier::Scratch,
        0,
        &[PlusLevel { n: 0, atom: a1 }, PlusLevel { n: 0, atom: a2 }],
    );
    let one = fx.st.terms.max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: a1 }]);
    assert_ne!(dup, one, "two summands before promotion, as the scratch tier sees it");

    let pd = fx.st.terms.promote_level(dup);
    let po = fx.st.terms.promote_level(one);
    assert_eq!(pd, po, "`a ⊔ a` and `a` are one level and must be one LevelId");
    assert_eq!(
        fx.st.terms.level_plus(pd).len(),
        1,
        "the promoted level must have exactly one summand"
    );
}

/// The same defect without any duplicate: **ordering**.
///
/// Canonical form is sorted by atom, and scratch ids do not order the same way
/// as the persistent ids they promote to — here `b` is allocated first, so it
/// sorts before `a` in the scratch tier and after it in the persistent one.
/// So `b ⊔ a` and `a ⊔ b` promoted to two different `LevelId`s, and hence
/// `Set (b ⊔ a)` and `Set (a ⊔ b)` to two different `SortId`s, for one sort.
#[test]
fn promoting_a_level_reorders_summands_into_persistent_atom_order() {
    let mut fx = fix();
    let b = fx.st.terms.var(Tier::Scratch, 3, &[]);
    let a = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let l1 = fx.st.terms.max_level(
        Tier::Scratch,
        0,
        &[PlusLevel { n: 0, atom: b }, PlusLevel { n: 0, atom: a }],
    );
    let l2 = fx.st.terms.max_level(
        Tier::Scratch,
        0,
        &[PlusLevel { n: 0, atom: a }, PlusLevel { n: 0, atom: b }],
    );
    let (p1, p2) = (fx.st.terms.promote_level(l1), fx.st.terms.promote_level(l2));
    assert_eq!(p1, p2, "`b ⊔ a` and `a ⊔ b` are one level and must be one LevelId");
}

/// One layer up: the sort, which is what a `Definition`'s type actually
/// stores.  `Set (a ⊔ a)` and `Set a` must be one `SortId` once promoted.
#[test]
fn promoting_a_universe_polymorphic_sort_gives_one_sort_id() {
    let mut fx = fix();
    let a1 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let a2 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let dup = fx.st.terms.max_level(
        Tier::Scratch,
        0,
        &[PlusLevel { n: 0, atom: a1 }, PlusLevel { n: 0, atom: a2 }],
    );
    let one = fx.st.terms.max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: a1 }]);
    let sd = fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, dup);
    let so = fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, one);
    assert_eq!(
        fx.st.terms.promote_sort(sd),
        fx.st.terms.promote_sort(so),
        "`Set (a ⊔ a)` and `Set a` must promote to one SortId"
    );
}

/* -------------------------------------------------------------------------- */
/* The level comparison layer, on scratch-allocated input                     */
/* -------------------------------------------------------------------------- */
//
// `leq_level_is_reflexive_on_a_scratch_allocated_level_variable` above covers
// the atoms themselves.  These cover the three ways the *sort* machinery
// builds a level out of them, each of which reaches `level_max_view`'s
// sort-and-merge with atoms it did not normalise.

/// `levelLub` of two scratch copies of one atom: scratch ids are allocation
/// identities, but `levelMax` merges by `Ord Term` (`syntax_internal::ord`), so
/// the lub is `a`, as upstream's `fromListWith max` makes it.  The
/// comparison layer must still decide it against `a`, because
/// `normalise_level` promotes the atoms before any of the syntactic tests run.
#[test]
fn leq_level_decides_a_lub_built_from_duplicate_scratch_atoms() {
    let mut fx = fix();
    let a1 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let a2 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let (va, vb) = (levels::atomic(a1), levels::atomic(a2));
    let lub = levels::level_lub(&mut fx.st.terms, Tier::Scratch, &va, &vb);
    assert_eq!(lub.plus.len(), 1, "merged by Ord Term although the handles differ");

    let mut tc = fx.tc();
    assert!(levels::equal_level(&mut tc, &lub, &va).is_ok(), "a ⊔ a == a");
    assert!(levels::leq_level(&mut tc, &lub, &va).is_ok(), "a ⊔ a =< a");
    assert!(levels::leq_level(&mut tc, &va, &lub).is_ok(), "a =< a ⊔ a");
    // And a genuinely bigger level is still refused.
    let c = tc.st.terms.var(Tier::Scratch, 3, &[]);
    let vc = levels::atomic(c);
    let lub2 = levels::level_lub(&mut tc.st.terms, Tier::Scratch, &va, &vc);
    assert!(
        levels::leq_level(&mut tc, &lub2, &va).is_err(),
        "a ⊔ b =< a must still be refused"
    );
}

/// `funSort (Set a) (Set a)` is `Set (a ⊔ a)`, built by the same lub from
/// two scratch atoms.  `leqSort`/`equalSort` against `Set a` must both decide it.
#[test]
fn compare_sort_decides_a_fun_sort_built_from_duplicate_scratch_sorts() {
    let mut fx = fix();
    let mk = |fx: &mut Fix, i: u32| -> SortId {
        let a = fx.st.terms.var(Tier::Scratch, i, &[]);
        let l = fx
            .st
            .terms
            .max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: a }]);
        fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, l)
    };
    let s1 = mk(&mut fx, 2);
    let s2 = mk(&mut fx, 2);
    let mut tc = fx.tc();
    let fs = sorts::fun_sort_of(&mut tc, Tier::Scratch, s1, s2).expect("funSort computes");
    assert!(sorts::leq_sort(&mut tc, fs, s1).is_ok(), "funSort (Set a) (Set a) =< Set a");
    assert!(sorts::equal_sort(&mut tc, fs, s1).is_ok(), "funSort (Set a) (Set a) == Set a");
    assert!(sorts::leq_sort(&mut tc, s1, fs).is_ok(), "Set a =< funSort (Set a) (Set a)");
}

/// `univSort (Set a) = Set (a + 1)`, with the two sides built from separate
/// scratch atoms.  This is `sortFitsIn`'s comparison for a universe-polymorphic
/// datatype declaration.
#[test]
fn equal_sort_decides_univ_sort_of_a_scratch_allocated_sort() {
    let mut fx = fix();
    let a = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let l = fx.st.terms.max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: a }]);
    let s = fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, l);
    let a2 = fx.st.terms.var(Tier::Scratch, 2, &[]);
    let l2 = fx.st.terms.max_level(Tier::Scratch, 0, &[PlusLevel { n: 1, atom: a2 }]);
    let s2 = fx.st.terms.univ_sort(Tier::Scratch, Univ::UType, l2);
    let mut tc = fx.tc();
    let us = sorts::univ_sort_of(&mut tc, Tier::Scratch, s).expect("univSort computes");
    assert!(sorts::equal_sort(&mut tc, us, s2).is_ok(), "univSort (Set a) == Set (a+1)");
    assert!(sorts::leq_sort(&mut tc, us, s2).is_ok(), "univSort (Set a) =< Set (a+1)");
    // `univSort (Set a) == Set a` must still be refused.
    assert!(sorts::equal_sort(&mut tc, us, s).is_err(), "Set (a+1) == Set a is false");
}

/// `compareTerm` on two separately scratch-allocated copies of one `Pi` type.
/// `syntactically_equal` cannot fire (it excludes scratch ids by design), so
/// this exercises the structural path all the way down.
#[test]
fn compare_term_decides_two_scratch_copies_of_one_pi() {
    let mut fx = fix();
    let ty = fx.ty_set0;
    let info = fx.info;
    let mk = |fx: &mut Fix| -> TermId {
        let d = fx.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                sort: Some(ty.sort),
                tactic: None,
                value: ty.term,
            },
        );
        let body = fx.st.terms.var(Tier::Scratch, 0, &[]);
        fx.st.terms.pi(
            Tier::Scratch,
            d,
            Abs {
                kind: AbsKind::Abs,
                name: intern("x"),
                body: Type {
                    sort: ty.sort,
                    term: body,
                },
            },
        )
    };
    let p1 = mk(&mut fx);
    let p2 = mk(&mut fx);
    assert_ne!(p1, p2, "the scratch tier is not interned");
    let tset = fx.ty_set0;
    let mut tc = fx.tc();
    assert!(
        crate::conversion::compare_term(&mut tc, Comparison::CmpEq, tset, p1, p2).is_ok(),
        "two scratch copies of one Pi type must compare equal"
    );
}
