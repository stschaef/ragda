//! End-to-end tests for the positivity checker, over hand-built signatures.
//!
//! `Rules/Data` does not exist yet, so there is no way to get a `Definition`
//! out of a source file.  These build one directly, which is enough to run the
//! real pipeline: `plan_block` reduces, `run_plans` walks, the graph closes,
//! and `decide_positivity` answers.

use super::*;
use crate::monad::state::{
    ConstructorData, DatatypeData, Definition, FunctionData, FunctionFlags, IsAbstract, IsOpaque,
    Language, MutualId,
};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Blocker, ClauseRecursive, ConHead, Dom, DomId, NamedNameId, SortId,
    Tele, TeleEntry, Univ,
};
use agda_syntax::common::{default_arg_info, default_modality, DataOrRecord, Induction, Modality};
use crate::syntax_internal::{Clause, Type};
use agda_utils::intern;

/// A signature built by hand.
struct Fix {
    st: TCState,
    info: ArgInfoId,
    set0: SortId,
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
        ty_set0: Type { sort: set1, term },
    }
}

impl Fix {
    /// `modality` is the declaration's modality, as `check_axiom` records it.
    /// Every fixture below declares an unannotated `data`/constructor, whose
    /// modality is `default_modality()` — it is passed explicitly rather than
    /// defaulted so that `a_declaration_modality_does_not_change_positivity`
    /// can vary it and show the checker is indifferent.
    fn add_def(&mut self, name: QNameId, ty: Type, the_def: Defn, modality: Modality) {
        let ty = self.st.terms.promote_ty(ty);
        self.st.add_definition(Definition {
            name,
            ty,
            modality,
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: MutualId(0),
            compiled_rep: None,
            instance: None,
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

    fn dom_of(&mut self, a: Type) -> DomId {
        let info = self.info;
        self.st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        )
    }

    /// `a -> b`, non-dependent.
    fn arrow(&mut self, a: Type, b: Type) -> Type {
        let dom = self.dom_of(a);
        let term = self.st.terms.pi(
            Tier::Persistent,
            dom,
            Abs {
                name: intern("_"),
                kind: AbsKind::NoAbs,
                body: b,
            },
        );
        Type {
            sort: self.set0,
            term,
        }
    }

    /// A datatype `D : Set0` with the given constructors, and the type `D`.
    fn declare_data(&mut self, d: QNameId, cons: &[QNameId]) -> Type {
        let ty = self.ty_set0;
        let sort = self.st.terms.promote_ty(ty);
        self.add_def(
            d,
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: cons.to_vec().into_boxed_slice(),
                sort,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
            })),
            default_modality(),
        );
        let term = self.st.terms.def(Tier::Persistent, d, &[]);
        Type {
            sort: self.set0,
            term,
        }
    }

    fn declare_con(&mut self, c: QNameId, d: QNameId, ty: Type, arity: u32) {
        let src_con = self.st.terms.intern_con_head(ConHead {
            name: c,
            data_record: DataOrRecord::IsData,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        });
        self.add_def(
            c,
            ty,
            Defn::Constructor(Box::new(ConstructorData {
inline: false,
                n_pars: 0,
                arity,
                src_con,
                data_name: d,
                abstr: IsAbstract::ConcreteDef,
                inductive: Induction::Inductive,
                comp: None,
                proj: None,
                forced: Box::new([]),
                erased: None,
                erasure: false,
            })),
            default_modality(),
        );
    }

    fn check(&mut self, qs: &[QNameId]) -> Vec<(QNameId, Positivity)> {
        let mut tc = Tc::new(&mut self.st);
        check_strictly_positive(&mut tc, PositivityPolicy::default(), None, qs)
            .expect("the checker does not fail")
    }
}

const D: QNameId = QNameId(1);
const C: QNameId = QNameId(2);

/// `data N : Set where s : N -> N`.
///
/// `N` occurs to the *right* of the arrow, i.e. strictly positively.
#[test]
fn a_strictly_positive_datatype_is_accepted() {
    let mut f = fix();
    let d_ty = f.declare_data(D, &[C]);
    let con_ty = f.arrow(d_ty, d_ty);
    f.declare_con(C, D, con_ty, 1);

    let v = f.check(&[D]);
    assert!(
        v[0].1.is_strictly_positive(),
        "data N : Set where s : N -> N  got {:?}",
        v[0].1
    );
}

/// `data D : Set where c : (D -> D) -> D`.
///
/// The whole point of the module.  `D` occurs to the left of an arrow inside
/// the constructor's argument, so `D` occurs negatively in itself.  Accepting
/// this admits a proof of `False`.
#[test]
fn a_negative_datatype_is_rejected() {
    let mut f = fix();
    let d_ty = f.declare_data(D, &[C]);
    let d_to_d = f.arrow(d_ty, d_ty);
    let con_ty = f.arrow(d_to_d, d_ty);
    f.declare_con(C, D, con_ty, 1);

    let v = f.check(&[D]);
    assert!(
        !v[0].1.is_strictly_positive(),
        "data D : Set where c : (D -> D) -> D was accepted: {:?}",
        v[0].1
    );
    assert!(v[0].1.is_rejected());
    match &v[0].1 {
        Positivity::NotStrictlyPositive {
            loop_occurrence, ..
        } => assert!(
            *loop_occurrence <= Occurrence::JustPos,
            "the loop occurrence must be at most JustPos, got {loop_occurrence:?}"
        ),
        other => panic!("expected a positivity rejection, got {other:?}"),
    }
}

/// A datatype with no constructors mentions itself nowhere.
#[test]
fn an_empty_datatype_is_accepted() {
    let mut f = fix();
    let _ = f.declare_data(D, &[]);
    let v = f.check(&[D]);
    assert_eq!(
        v[0].1,
        Positivity::StrictlyPositive {
            loop_occurrence: Occurrence::Unused
        }
    );
}

/// `data D : Set where c : ((D -> D) -> D) -> D` — two arrows to the left, so
/// `D`'s occurrence is `otimes JustNeg JustNeg == JustPos`.  Positive, but not
/// *strictly* positive, and still rejected.
///
/// This is the double-sign-flip subtlety of the `Occurrence` semiring reached
/// through the real pipeline.  Concluding "two flips, so it is fine" would be
/// a soundness hole.
#[test]
fn two_negations_are_positive_but_still_not_strictly_positive() {
    let mut f = fix();
    let d_ty = f.declare_data(D, &[C]);
    let d_to_d = f.arrow(d_ty, d_ty);
    let dd_to_d = f.arrow(d_to_d, d_ty);
    let con_ty = f.arrow(dd_to_d, d_ty);
    f.declare_con(C, D, con_ty, 1);

    let v = f.check(&[D]);
    assert!(!v[0].1.is_strictly_positive(), "got {:?}", v[0].1);
}

/// A definition the traversal cannot look up must not be reported as positive.
#[test]
fn a_missing_definition_cannot_be_decided() {
    let mut f = fix();
    let v = f.check(&[QNameId(99)]);
    assert!(
        matches!(v[0].1, Positivity::CannotDecide { .. }),
        "{:?}",
        v[0].1
    );
}

/// A datatype *copy* needs `etaExpandClause`, which is not ported.  Not
/// eta-expanding makes the parameters look `Unused`, which reads as a pass, so
/// this must be `CannotDecide`.
#[test]
fn a_datatype_copy_cannot_be_decided() {
    let mut f = fix();
    let ty = f.ty_set0;
    let sort = f.st.terms.promote_ty(ty);
    let body = f.st.terms.def(Tier::Persistent, QNameId(50), &[]);
    f.add_def(
        D,
        ty,
        Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
            n_pars: 0,
            n_ixs: 0,
            clause: Some(Clause {
                lhs_range: Default::default(),
                full_range: Default::default(),
                tel: Tele {
                    entries: Vec::new(),
                },
                named_pats: Box::new([]),
                body: Some(body),
                ty: None,
                catchall: Default::default(),
                recursive: ClauseRecursive::MaybeRecursive,
                unreachable: None,
                ellipsis: Default::default(),
                where_module: None,
            }),
            cons: Box::new([]),
            sort,
            mutual: None,
            abstr: IsAbstract::ConcreteDef,
            path_cons: Box::new([]),
            transp: None,
        })),
        default_modality(),
    );
    let v = f.check(&[D]);
    assert!(
        matches!(v[0].1, Positivity::CannotDecide { .. }),
        "{:?}",
        v[0].1
    );
}

/// A higher (path) constructor needs `telViewPathBoundary`, which is not
/// ported.  Its endpoints can mention the datatype, so skipping them would
/// hide an occurrence.
#[test]
fn a_higher_constructor_cannot_be_decided() {
    let mut f = fix();
    let ty = f.ty_set0;
    let sort = f.st.terms.promote_ty(ty);
    f.add_def(
        D,
        ty,
        Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
            n_pars: 0,
            n_ixs: 0,
            clause: None,
            cons: Box::new([]),
            sort,
            mutual: None,
            abstr: IsAbstract::ConcreteDef,
            path_cons: Box::new([C]),
            transp: None,
        })),
        default_modality(),
    );
    let v = f.check(&[D]);
    assert!(
        matches!(v[0].1, Positivity::CannotDecide { .. }),
        "{:?}",
        v[0].1
    );
}

/// `--no-positivity-check` silences the verdict without turning it into a
/// pass.
#[test]
fn the_pragma_switches_the_check_off_without_passing_it() {
    let mut f = fix();
    let d_ty = f.declare_data(D, &[C]);
    let d_to_d = f.arrow(d_ty, d_ty);
    let con_ty = f.arrow(d_to_d, d_ty);
    f.declare_con(C, D, con_ty, 1);

    let policy = PositivityPolicy::default().with_check(false);
    let mut tc = Tc::new(&mut f.st);
    let v = check_strictly_positive(&mut tc, policy, None, &[D]).expect("no failure");
    assert_eq!(v[0].1, Positivity::NotChecked { name: D });
    assert!(!v[0].1.is_strictly_positive());
}

/// Two mutually negative datatypes: `D`'s constructor takes `E -> D` and
/// `E`'s takes `D -> E`.  Neither is strictly positive, and the rejection has
/// to come from the *cycle* rather than from either definition alone.
#[test]
fn a_mutual_block_rejects_both_halves_of_a_negative_cycle() {
    let mut f = fix();
    let e_name = QNameId(3);
    let c_e = QNameId(4);
    let d_ty = f.declare_data(D, &[C]);
    let e_ty = f.declare_data(e_name, &[c_e]);

    // c : (E -> D) -> D
    let e_to_d = f.arrow(e_ty, d_ty);
    let c_ty = f.arrow(e_to_d, d_ty);
    f.declare_con(C, D, c_ty, 1);

    // cE : (D -> E) -> E
    let d_to_e = f.arrow(d_ty, e_ty);
    let ce_ty = f.arrow(d_to_e, e_ty);
    f.declare_con(c_e, e_name, ce_ty, 1);

    let v = f.check(&[D, e_name]);
    assert!(!v[0].1.is_strictly_positive(), "D: {:?}", v[0].1);
    assert!(!v[1].1.is_strictly_positive(), "E: {:?}", v[1].1);
}

/// The mutual-block counterpart that must still pass: `D`'s constructor takes
/// an `E`, `E`'s takes a `D`, both strictly positively.
#[test]
fn a_mutual_block_accepts_a_strictly_positive_cycle() {
    let mut f = fix();
    let e_name = QNameId(3);
    let c_e = QNameId(4);
    let d_ty = f.declare_data(D, &[C]);
    let e_ty = f.declare_data(e_name, &[c_e]);

    let c_ty = f.arrow(e_ty, d_ty);
    f.declare_con(C, D, c_ty, 1);
    let ce_ty = f.arrow(d_ty, e_ty);
    f.declare_con(c_e, e_name, ce_ty, 1);

    let v = f.check(&[D, e_name]);
    assert!(v[0].1.is_strictly_positive(), "D: {:?}", v[0].1);
    assert!(v[1].1.is_strictly_positive(), "E: {:?}", v[1].1);
}

/* ---- the helpers ---- */

#[test]
fn merge_occurrences_lets_the_user_win_except_at_mixed() {
    use Occurrence::{JustNeg, JustPos, Mixed, StrictPos, Unused};
    // A given `Mixed` means "not annotated" and defers to the analysis.
    assert_eq!(merge_occurrences(&[StrictPos], &[Mixed]), vec![StrictPos]);
    // Anything else overrides.
    assert_eq!(merge_occurrences(&[StrictPos], &[JustNeg]), vec![JustNeg]);
    // Ragged lists are aligned, not truncated.
    assert_eq!(
        merge_occurrences(&[StrictPos, JustPos], &[JustNeg]),
        vec![JustNeg, JustPos]
    );
    assert_eq!(
        merge_occurrences(&[StrictPos], &[JustNeg, Unused]),
        vec![JustNeg, Unused]
    );
}

#[test]
fn a_function_gets_its_formal_arity_from_its_shortest_clause() {
    let mut f = fix();
    let ty = f.ty_set0;
    f.add_def(
        QNameId(7),
        ty,
        Defn::Function(Box::new(FunctionData {
            clauses: Box::new([]),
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
            opaque: IsOpaque::TransparentDef,
        })),
        default_modality(),
    );
    let m = preprocess_mutuals(&f.st, &[QNameId(7)]);
    assert_eq!(m.get(&QNameId(7)), Some(&0));
}

/// A postulate is *outside* the mutual block, so it never gets a `DefNode`.
#[test]
fn a_postulate_is_not_in_the_mutual_block() {
    let mut f = fix();
    let ty = f.ty_set0;
    f.add_def(
        QNameId(8),
        ty,
        Defn::Axiom {
            constr_transp: false,
        },
        default_modality(),
    );
    let m = preprocess_mutuals(&f.st, &[QNameId(8)]);
    assert!(m.is_empty());
}

#[test]
fn an_empty_telescope_has_no_entries() {
    let e: Vec<TeleEntry> = Vec::new();
    assert_eq!(Tele { entries: e }.entries.len(), 0);
}

/// `Definition::modality` is the declaration's modality, recorded by
/// `check_axiom`/`check_data_def` for `check_definition_modality` to read on a
/// definition *use*.  The positivity checker never consults it — upstream's
/// `ComputeOccurrences` reads `defArgOccurrences` and `defType`, not
/// `defArgInfo` — so a non-default modality must not move the verdict.
///
/// This test exists because `Definition` gained the field mid-task and the
/// fixtures had to choose a value.  They pass `default_modality()` because the
/// declarations they build are unannotated; this checks that the choice is
/// inert rather than merely convenient.
#[test]
fn a_declaration_modality_does_not_change_positivity() {
    let mut irrelevant = agda_syntax::common::default_modality();
    irrelevant.relevance = agda_syntax::common::Relevance::Irrelevant(Default::default());

    let verdict = |md: Modality| {
        let mut f = fix();
        let ty = f.ty_set0;
        let sort = f.st.terms.promote_ty(ty);
        f.add_def(
            D,
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: Box::new([C]),
                sort,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
            })),
            md.clone(),
        );
        let d_ty = Type {
            sort: f.set0,
            term: f.st.terms.def(Tier::Persistent, D, &[]),
        };
        let d_to_d = f.arrow(d_ty, d_ty);
        let con_ty = f.arrow(d_to_d, d_ty);
        let src_con = f.st.terms.intern_con_head(ConHead {
            name: C,
            data_record: DataOrRecord::IsData,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        });
        f.add_def(
            C,
            con_ty,
            Defn::Constructor(Box::new(ConstructorData {
inline: false,
                n_pars: 0,
                arity: 1,
                src_con,
                data_name: D,
                abstr: IsAbstract::ConcreteDef,
                inductive: Induction::Inductive,
                comp: None,
                proj: None,
                forced: Box::new([]),
                erased: None,
                erasure: false,
            })),
            md,
        );
        f.check(&[D])[0].1.clone()
    };

    let with_default = verdict(default_modality());
    let with_irrelevant = verdict(irrelevant);
    assert_eq!(with_default, with_irrelevant);
    // And it is still the rejection, not some third thing.
    assert!(!with_default.is_strictly_positive());
}

/// `paramsToDefArgs` is indexed by **de Bruijn index**, not by parameter
/// number: entry `i` is the `i`-th innermost parameter, i.e. parameter
/// `n - 1 - i`.  Upstream gets the reversal from consing onto an accumulator.
///
/// Mapping entry `i` to parameter `i` swaps the parameters of every
/// multi-parameter type, silently — `test/Fail/Issue690.agda` passed the
/// positivity check that way, and it proves `⊥`.
#[test]
fn params_to_def_args_is_indexed_by_de_bruijn_index() {
    let one = params_to_def_args(1);
    assert_eq!(one.len(), 1);
    assert_eq!(one[0].arg_index, 0);

    // `data Eq2 {B : Set} (A : Set) : Set -> Set`: inside a constructor, de
    // Bruijn index 0 is `A`, which is parameter 1.
    let two = params_to_def_args(2);
    assert_eq!(two.len(), 2);
    assert_eq!(two[0].arg_index, 1);
    assert_eq!(two[1].arg_index, 0);

    let three = params_to_def_args(3);
    assert_eq!(
        three.iter().map(|d| d.arg_index).collect::<Vec<_>>(),
        vec![2, 1, 0]
    );
}
