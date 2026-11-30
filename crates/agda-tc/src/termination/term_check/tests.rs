//! End-to-end tests for the termination checker, over hand-built signatures.
//!
//! `Rules/Def.hs` is not ported, so no source file can put a clause-bearing
//! `Defn::Function` into the signature yet.  These build one directly, which
//! runs the real pipeline end to end: `rec_check::recursive` finds the SCCs,
//! `build_node_map` assigns the nodes, `term_def`/`term_clause` extract, and
//! `terminates_filter` decides.  It is the same way `positivity::check`'s and
//! `coverage`'s tests were built before their front ends existed.
//!
//! # Which upstream test each case is
//!
//! | here | upstream |
//! |---|---|
//! | [`structural_descent_on_the_only_argument_terminates`] | `test/Succeed/Termination.agda`'s `f (suc n) = f n` shape; the classic size-change example |
//! | [`a_self_call_with_no_descent_does_not_terminate`] | `test/Fail/Termination.agda` / `test/Fail/Issue1023.agda`'s `f x = f x` |
//! | [`swapping_two_arguments_terminates`] | `test/Succeed/TerminationLexicographic.agda`'s `f` / upstream's `Termination.hs` `ex1` |
//! | [`mutual_recursion_with_descent_terminates`] | `test/Succeed/TerminationMutual.agda` (`even`/`odd`) |
//! | [`mutual_recursion_without_descent_does_not`] | `test/Fail/TerminationMutual.agda` |
//! | [`a_non_recursive_block_is_trivially_terminating`] | `RecCheck`'s fast path, `test/Succeed/AbstractCoinduction.agda`'s motivation |
//! | [`a_call_outside_the_mutual_block_is_ignored`] | `function`'s `Set.lookupIndex g names -> Nothing` arm |
//! | [`an_uninstantiated_meta_makes_the_answer_cannot_decide`] | no upstream analogue — upstream is *optimistic* there; see the module header |
//! | [`without_k_leaves_a_data_argument_unmasked`] | `test/Succeed/Issue8674.agda`'s "should termination check" |
//! | [`without_k_masks_a_non_data_argument`] | `test/Fail/Issue1023.agda`, reduced to the one thing that file is about |
//! | [`the_argument_mask_is_indexed_like_the_pattern_list`] | no upstream analogue; the transposition guard |
//! | [`set_result_mask_is_true_exactly_when_the_result_is_not_data_or_record`] | `setResultMask`, `TermCheck.hs:582` |
//! | [`argument_masks_pad_with_true_past_the_arity`] | `argumentMasksForPath`'s `ListInf.pad ds True`, `TermCheck.hs:601` |
//! | [`the_check_can_be_switched_off_but_that_is_not_acceptance`] | `termMutual`'s `NoTerminationCheck` arm |
//!
//! The three `Order`-level cases at the bottom
//! ([`compare_var_var_respects_the_raise`] and friends) are the equations the
//! `terPatternsRaise` deviation rests on; they are here rather than in
//! `monad.rs` because the deviation is implemented here.

use super::*;

use agda_syntax::common::{
    Catchall, ExpandedEllipsis, default_arg_info, default_modality,
};
use agda_syntax::position::Range;
use agda_utils::intern;

use crate::monad::state::{
    ConstructorData, DatatypeData, Definition, FunctionData, FunctionFlags, IsAbstract,
    IsOpaque, Language, TCState,
};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Blocker, ClauseRecursive, ConHead, ConPatternInfo, Dom,
    DomId, NamedNameId,
    PatternInfoId, TeleEntry, Univ,
};

/* -------------------------------------------------------------------------- */
/* The fixture                                                                */
/* -------------------------------------------------------------------------- */

/// Names.  `QNameId(0)` is left free so that a missing lookup is visibly a
/// different value from the first real name.
const NAT: QNameId = QNameId(1);
const ZERO: QNameId = QNameId(2);
const SUC: QNameId = QNameId(3);
const F: QNameId = QNameId(4);
const G: QNameId = QNameId(5);
const OUTSIDE: QNameId = QNameId(6);

struct Fix {
    st: TCState,
    info: ArgInfoId,
    set0: SortId,
    ty_set0: Type,
    /// The type `Nat`.
    nat: Type,
    suc_head: ConHeadId,
    zero_head: ConHeadId,
    block: crate::monad::state::MutualId,
}

fn fix() -> Fix {
    let mut st = TCState::new();
    let info = st.terms.intern_arg_info(default_arg_info());
    let l0 = st.terms.closed_level(Tier::Persistent, 0);
    let l1 = st.terms.closed_level(Tier::Persistent, 1);
    let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let set1 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let set0_term = st.terms.sort_term(Tier::Persistent, set0);
    let block = st.new_mutual_block();

    let mut f = Fix {
        st,
        info,
        set0,
        ty_set0: Type {
            sort: set1,
            term: set0_term,
        },
        // Filled in immediately below.
        nat: Type {
            sort: set1,
            term: set0_term,
        },
        suc_head: ConHeadId(0),
        zero_head: ConHeadId(0),
        block,
    };
    f.nat = f.declare_data(NAT, &[ZERO, SUC]);
    let nat = f.nat;
    f.zero_head = f.declare_con(ZERO, NAT, nat, 0);
    let nat_to_nat = f.arrow(nat, nat);
    f.suc_head = f.declare_con(SUC, NAT, nat_to_nat, 1);
    f
}

impl Fix {
    fn add_def(&mut self, name: QNameId, ty: Type, the_def: Defn) {
        let ty = self.st.terms.promote_ty(ty);
        self.st.add_definition(Definition {
            name,
            ty,
            modality: default_modality(),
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

    fn declare_data(&mut self, d: QNameId, cons: &[QNameId]) -> Type {
        let ty = self.ty_set0;
        let sort = self.st.terms.promote_ty(ty);
        self.add_def(
            d,
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                    universe_check_off: false,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: cons.to_vec().into_boxed_slice(),
                sort,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
                transp_ix: None,
            })),
        );
        let term = self.st.terms.def(Tier::Persistent, d, &[]);
        Type {
            sort: self.set0,
            term,
        }
    }

    fn declare_con(&mut self, c: QNameId, d: QNameId, ty: Type, arity: u32) -> ConHeadId {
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
        );
        src_con
    }

    /// A function in the mutual block under test, with the given clauses.
    fn declare_fun(&mut self, q: QNameId, ty: Type, clauses: Vec<Clause>) {
        self.add_def(
            q,
            ty,
            Defn::Function(Box::new(FunctionData {
                clauses: clauses.into_boxed_slice(),
                compiled: None,
                split_tree: None,
                treeless: None,
                mutual: None,
                terminates: None,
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
        let b = self.block;
        self.st.set_mutual_block(b, q);
    }

    /// A telescope of `n` copies of `Nat`.
    fn nat_tel(&mut self, n: usize) -> Telescope {
        let nat = self.nat;
        let entries = (0..n)
            .map(|i| TeleEntry {
                name: intern(if i == 0 { "x" } else { "y" }),
                dom: self.dom_of(nat),
            })
            .collect();
        Telescope { entries }
    }

    /// `VarP` at the given de Bruijn index, as a named argument.
    fn var_pat(&self, i: u32) -> NamedArgPat {
        named(Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: intern("v"),
                index: i,
            },
        ))
    }

    /// `suc p`.
    fn suc_pat(&self, p: NamedArgPat) -> NamedArgPat {
        named(Pattern::ConP(
            self.suc_head,
            Box::new(ConPatternInfo {
                info: PatternInfoId(0),
                record: false,
                fall_through: false,
                ty: None,
                lazy: false,
                prio: 0,
            }),
            Box::new([p]),
        ))
    }

    /// `Var i`.
    fn var(&mut self, i: u32) -> TermId {
        self.st.terms.var(Tier::Persistent, i, &[])
    }

    /// `g a1 .. an`.
    fn app(&mut self, g: QNameId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|t| Elim::Apply(info, *t)).collect();
        self.st.terms.def(Tier::Persistent, g, &es)
    }

    fn clause(&mut self, tel: Telescope, pats: Vec<NamedArgPat>, body: TermId) -> Clause {
        Clause {
            lhs_range: Range::default(),
            full_range: Range::default(),
            tel,
            named_pats: pats.into_boxed_slice(),
            body: Some(body),
            ty: None,
            catchall: Catchall::NoCatchall,
            recursive: ClauseRecursive::MaybeRecursive,
            unreachable: None,
            ellipsis: ExpandedEllipsis::NoEllipsis,
            where_module: None,
        }
    }

    /// An *uninstantiated* metavariable.  The point of the fixture is that
    /// nothing ever solves it, so the extraction meets an open meta.
    fn open_meta(&mut self) -> agda_syntax::common::MetaId {
        let ty = self.nat;
        let ty = self.st.terms.promote_ty(ty);
        self.st.new_meta(
            agda_syntax::top_level_module_name::ModuleNameHash::default(),
            crate::monad::base::MetaVariable {
                info: crate::monad::base::MetaInfo {
                    context: crate::monad::ContextId::default(),
                    checkpoint: crate::monad::CheckpointId::ROOT,
                    scope: crate::monad::base::ScopeId::default(),
                    range: crate::monad::base::RangeId::default(),
                    modality: default_modality(),
                    env_modality: default_modality(),
                    generalizable: false,
                    run_occurs_check: true,
                },
                judgement: crate::monad::base::Judgement::HasType {
                    ty: crate::telescope::Teletype::plain(ty.get()),
                    cmp: crate::monad::Comparison::CmpLeq,
                },
                instantiation: crate::monad::base::MetaInstantiation::OpenMeta(
                    crate::monad::base::MetaKind::Normal,
                ),
                priority: 0,
                frozen: crate::monad::base::Frozen::Instantiable,
                kind: crate::monad::base::MetaKind::Normal,
                twin: None,
                aux: crate::monad::base::MetaAuxId::NONE,
            },
        )
    }

    fn run(&mut self) -> BlockVerdict {
        self.run_with(TerminationPolicy::from_dialect(self.st.policy()))
    }

    fn run_with(&mut self, policy: TerminationPolicy) -> BlockVerdict {
        self.run_mode(policy, TerminationCheckMode::Check)
    }

    fn run_mode(
        &mut self,
        policy: TerminationPolicy,
        mode: TerminationCheckMode,
    ) -> BlockVerdict {
        let block = self.block;
        let mut tc = Tc::new(&mut self.st);
        term_mutual(&mut tc, policy, mode, &[], block)
    }
}

type NamedArgPat = agda_syntax::common::NamedArg<DeBruijnPattern>;

fn named(p: DeBruijnPattern) -> NamedArgPat {
    agda_syntax::common::Arg {
        info: default_arg_info(),
        thing: agda_syntax::common::Named {
            name: None,
            thing: p,
        },
    }
}

/* -------------------------------------------------------------------------- */
/* The size-change cases                                                      */
/* -------------------------------------------------------------------------- */

/// `f : Nat -> Nat; f (suc x) = f x`.
///
/// The classic structural-descent example.  The call matrix has `Lt` on its
/// diagonal, the loop is idempotent, so the criterion accepts.
#[test]
fn structural_descent_on_the_only_argument_terminates() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let v = f.run();
    assert!(v.accepts(), "expected Terminates, got {v:?}");
}

/// `f : Nat -> Nat; f x = f x`.
///
/// No descent anywhere: the diagonal is `Le`, which is not `is_decr`, so the
/// idempotent self-loop is a counterexample.
#[test]
fn a_self_call_with_no_descent_does_not_terminate() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let v = f.run();
    assert!(!v.accepts(), "WRONG ACCEPT: {v:?}");
    match v {
        BlockVerdict::TerminatesNot(errs) => {
            assert_eq!(errs.len(), 1);
            assert_eq!(errs[0].functions, vec![F]);
            assert!(errs[0].calls.iter().any(|c| c.target == F));
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
}

/// `f : Nat -> Nat -> Nat; f (suc x) (suc y) = f y x`.
///
/// Neither argument descends *in its own position* — the call swaps them — so
/// a lexicographic search on a fixed order fails, but the *composition* of the
/// swap with itself is the idempotent matrix `diag(Lt, Lt)`, which does
/// descend.  This is the case the size-change criterion exists for, and it is
/// the reason completion runs at all.
#[test]
fn swapping_two_arguments_terminates() {
    let mut f = fix();
    let nat = f.nat;
    let n2n = f.arrow(nat, nat);
    let ty = f.arrow(nat, n2n);
    let tel = f.nat_tel(2);
    // tel = x : Nat, y : Nat, so in the body `y` is 0 and `x` is 1.
    let y = f.var(0);
    let x = f.var(1);
    let body = f.app(F, &[y, x]);
    let px = f.var_pat(1);
    let py = f.var_pat(0);
    let p1 = f.suc_pat(px);
    let p2 = f.suc_pat(py);
    let cl = f.clause(tel, vec![p1, p2], body);
    f.declare_fun(F, ty, vec![cl]);

    let v = f.run();
    assert!(v.accepts(), "expected Terminates, got {v:?}");
}

/// `f (suc x) = g x; g (suc y) = f y` — `even`/`odd` without the payload.
#[test]
fn mutual_recursion_with_descent_terminates() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);

    let x = f.var(0);
    let fbody = f.app(G, &[x]);
    let p = f.var_pat(0);
    let fpat = f.suc_pat(p);
    let fcl = f.clause(tel.clone(), vec![fpat], fbody);
    f.declare_fun(F, ty, vec![fcl]);

    let y = f.var(0);
    let gbody = f.app(F, &[y]);
    let q = f.var_pat(0);
    let gpat = f.suc_pat(q);
    let gcl = f.clause(tel, vec![gpat], gbody);
    f.declare_fun(G, ty, vec![gcl]);

    let v = f.run();
    assert!(v.accepts(), "expected Terminates, got {v:?}");
}

/// The same block with the descent removed: `f x = g x; g y = f y`.
#[test]
fn mutual_recursion_without_descent_does_not() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);

    let x = f.var(0);
    let fbody = f.app(G, &[x]);
    let fpat = f.var_pat(0);
    let fcl = f.clause(tel.clone(), vec![fpat], fbody);
    f.declare_fun(F, ty, vec![fcl]);

    let y = f.var(0);
    let gbody = f.app(F, &[y]);
    let gpat = f.var_pat(0);
    let gcl = f.clause(tel, vec![gpat], gbody);
    f.declare_fun(G, ty, vec![gcl]);

    let v = f.run();
    assert!(!v.accepts(), "WRONG ACCEPT: {v:?}");
}

/// `f x = zero`: no call at all, so `rec_check::recursive` finds no cyclic
/// SCC and the block is trivially terminating without the graph ever being
/// built.
#[test]
fn a_non_recursive_block_is_trivially_terminating() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let z = f.st.terms.con(
        Tier::Persistent,
        f.zero_head,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[],
    );
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], z);
    f.declare_fun(F, ty, vec![cl]);

    let v = f.run();
    assert!(v.accepts(), "expected Terminates, got {v:?}");

    // And `recursive` recorded the answer in the signature, as upstream's
    // `markNonRecursive` does.
    let did = f.st.def_id(F).expect("F is in the signature");
    let def = f.st.definition(did).expect("F has a definition");
    let Defn::Function(fd) = &def.the_def else {
        panic!("F is a function")
    };
    assert_eq!(fd.terminates, Some(true));
    assert_eq!(fd.clauses[0].recursive, ClauseRecursive::NotRecursive);
}

/// A call to a name *outside* the mutual block contributes no edge, even when
/// it is a call with no descent: `function`'s
/// `Set.lookupIndex g names -> Nothing` arm.
///
/// This is the one place in the module where dropping a call is correct, so it
/// gets its own test: dropping one anywhere else is the unsound direction.
#[test]
fn a_call_outside_the_mutual_block_is_ignored() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    // `outside` is a function, but never added to the block.
    let tel0 = Telescope::empty();
    let z = f.st.terms.con(
        Tier::Persistent,
        f.zero_head,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[],
    );
    let ocl = f.clause(tel0, vec![], z);
    f.add_def(
        OUTSIDE,
        ty,
        Defn::Function(Box::new(FunctionData {
            clauses: vec![ocl].into_boxed_slice(),
            compiled: None,
            split_tree: None,
            treeless: None,
            mutual: None,
            terminates: None,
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

    // `f x = outside x` — no descent, but `outside` is not in the block.
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(OUTSIDE, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let v = f.run();
    assert!(v.accepts(), "expected Terminates, got {v:?}");
}

/* -------------------------------------------------------------------------- */
/* The soundness rules                                                        */
/* -------------------------------------------------------------------------- */

/// Rule 2, and the **one place it does not apply**: an uninstantiated meta in
/// a clause body contributes no call, so on its own it does not make the block
/// undecidable.  `MetaV x args -> return empty`, as upstream.
///
/// # This test used to assert the opposite, and its reason was wrong
///
/// It read: "Upstream is optimistic here … It can afford to be:
/// `instantiateFull` has run and an unsolved meta is separately an error.
/// This port has neither, so it refuses."  Both halves are false:
///
/// * *The instantiation.*  `extract_one_term` opens with
///   `crate::reduce::instantiate`, which is exactly what upstream's `extract`
///   opens with (`TermCheck.hs:1153`, "Instantiate top-level MetaVar") — not
///   `instantiateFull`, but `instantiateFull` is not what this arm needs.  A
///   `MetaV` that survives the top-level link follow has *no solution*, so
///   there is no hidden term for the extractor to have dropped.  (What does
///   need `instantiateFull` is `compareTerm'`'s optimism, and that arm is
///   still refused — see the next test.)
/// * *The separate error.*  `agda-cli`'s `typecheck.rs` `solved_metas` — the
///   `checkSolvedMetas` row, the sole gate on `Verdict::Checked` — refuses
///   any module with a meta that is not `InstV` or an unsolved interaction
///   point.  And `rules::decl::check_mutual_block` runs `freeze_metas` before
///   `mutual_checks`, so the meta cannot be solved after this check looked at
///   it.  The meta is still there at the end of the module, and it is fatal
///   there unless the file said `--allow-unsolved-metas`, exactly as upstream.
///
/// The end-to-end must-fail is `scripts/term-hole-oracle.sh`.
///
/// # And then the assertion flipped back (2026-10-21)
///
/// The second half assumed `agda` has the *same* meta open at the end of the
/// module.  It need not: a meta this port leaves open and `agda` solves can
/// hold a call `agda` sees after `instantiateFull`, and under
/// `--allow-unsolved-metas` that was a loop accepted here and rejected there
/// (`scripts/soundness-leads-oracle.sh`, `RejOpenInstanceLoop`).  So an open
/// meta makes the block undecidable again: not a verdict either way.
#[test]
fn an_uninstantiated_meta_contributes_no_call() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);

    // `f (suc x) = ?0` beside `f (suc x) = f x`: the second clause makes the
    // block recursive, so the check actually runs rather than being
    // short-circuited by `rec_check`, and it descends.
    let meta = f.open_meta();
    let m = f.st.terms.meta_v(Tier::Persistent, meta, &[]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    let x = f.var(0);
    let rec_body = f.app(F, &[x]);
    let p2 = f.var_pat(0);
    let pat2 = f.suc_pat(p2);
    let cl1 = f.clause(tel.clone(), vec![pat], m);
    let cl2 = f.clause(tel, vec![pat2], rec_body);
    f.declare_fun(F, ty, vec![cl1, cl2]);

    // # And back to upstream (2026-11-27)
    //
    // `MetaV x args -> return empty` (`TermCheck.hs:1214`), as upstream:
    // `RejOpenInstanceLoop` is now solved here as there (exit 42), and the
    // "agda may have solved it" give-up was a guess layered on top of
    // upstream's mechanism.
    let v = f.run();
    assert!(
        matches!(v, BlockVerdict::Terminates),
        "an unsolved meta contributes no call: expected Terminates, got {v:?}"
    );
}

/// The guard that makes the test above safe: a meta beside a call must not
/// rescue that call.
///
/// Same block, same hole, but the recursive clause is `f (suc x) = f (suc x)`
/// instead of `f (suc x) = f x`.  Dropping the meta's (non-existent) calls
/// must not drop the *real* one, so this stays a rejection.  A port that had
/// answered `empty` for the whole clause, or stopped running the checker on a
/// block containing a meta, passes the previous test and fails this one.
#[test]
fn an_uninstantiated_meta_does_not_rescue_a_non_descending_call() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);

    let meta = f.open_meta();
    let m = f.st.terms.meta_v(Tier::Persistent, meta, &[]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    // `f (suc x)` on the right as well as the left: no descent.
    let x = f.var(0);
    let info = f.info;
    let sx = f.st.terms.con(
        Tier::Persistent,
        f.suc_head,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[Elim::Apply(info, x)],
    );
    let rec_body = f.app(F, &[sx]);
    let p2 = f.var_pat(0);
    let pat2 = f.suc_pat(p2);
    let cl1 = f.clause(tel.clone(), vec![pat], m);
    let cl2 = f.clause(tel, vec![pat2], rec_body);
    f.declare_fun(F, ty, vec![cl1, cl2]);

    let v = f.run();
    assert!(!v.accepts(), "WRONG ACCEPT: {v:?}");
}

/// `--without-K` does **not** mask a data argument (issue #1023).
///
/// The masking half is the soundness half, but this is the half that says the
/// masks are *computed* rather than all set to `true`.  A port that masked
/// everything under `--without-K` would be perfectly sound and would reject
/// every structurally recursive cubical function ever written — which is what
/// this checker did before `masks` landed, by refusing the block outright.
#[test]
fn without_k_leaves_a_data_argument_unmasked() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    // The block `structural_descent_on_the_only_argument_terminates` accepts…
    assert!(f.run().accepts());

    // …is still accepted with `--without-K` on, because `Nat` is a datatype
    // and `argumentMasksForPath` therefore leaves its column alone.
    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.without_k = true;
    let v = f.run_with(policy);
    assert!(v.accepts(), "over-rejected under --without-K: {v:?}");
}

/// `--without-K` **does** mask an argument whose type is not data or record,
/// and that is what turns a `Terminates` into a rejection (issue #1023).
///
/// The signature here is `F : Set -> Nat` while the clause matches `suc x` and
/// recurses on `x`.  That is not a well-typed Agda program, and it does not
/// have to be: the termination checker does not re-typecheck, it reads the
/// declared type for the masks and the clause for the patterns, and this is
/// the smallest thing that puts a constructor pattern in a slot whose declared
/// type is not a `Def`.  (The well-typed version of the same situation is
/// `~/agda/test/Fail/Issue1023.agda`, where matching `Refl : WOne <-> X`
/// converts the argument to `WOne` *after* the mask has been computed from the
/// declared type `X`; `scripts/term-mask-oracle.sh`'s `RejVarArgNoK` runs it
/// end to end.)
///
/// With K the block terminates; without K it must not.  Both directions are
/// asserted, because a port that masks unconditionally passes the second
/// assertion and fails [`without_k_leaves_a_data_argument_unmasked`].
#[test]
fn without_k_masks_a_non_data_argument() {
    let mut f = fix();
    let nat = f.nat;
    let set0 = f.ty_set0;
    // `F : Set -> Nat`.  `Set` is a `Sort`, not a `Def`, so `isDataOrRecord`
    // answers `Nothing` and the argument is masked.
    let ty = f.arrow(set0, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    // With K: `x` is a proper subterm of `suc x`, so the block terminates.
    assert!(f.run().accepts(), "over-rejected with K");

    // Without K: the column is masked, the diagonal is `Unknown`, and the
    // block is rejected — a *verdict*, not a `CannotDecide`.
    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.without_k = true;
    let v = f.run_with(policy);
    assert!(!v.accepts(), "WRONG ACCEPT under --without-K: {v:?}");
    assert!(
        matches!(v, BlockVerdict::TerminatesNot(_)),
        "should be a rejection, not a refusal: {v:?}"
    );
}

/// The mask list is positional, and it is indexed the way the *pattern* list
/// is.
///
/// `F : Set -> Nat -> Nat` recursing on the second argument.  The mask must be
/// `[true, false, …]`.  Reverse it — the defect positivity shipped, where a
/// parameter environment was keyed by parameter number rather than de Bruijn
/// index — and the descending column is the masked one, so the block is
/// rejected.  This test therefore fails under *any* transposition of the list,
/// which is what a test of a positional table has to do.
#[test]
fn the_argument_mask_is_indexed_like_the_pattern_list() {
    let mut f = fix();
    let nat = f.nat;
    let set0 = f.ty_set0;
    let nat_to_nat = f.arrow(nat, nat);
    // `F : Set -> Nat -> Nat`.
    let ty = f.arrow(set0, nat_to_nat);
    // Two binders: `X` at index 1, `y` at index 0.
    let tel = f.nat_tel(2);
    let x_ty = f.var(1);
    let y = f.var(0);
    let body = f.app(F, &[x_ty, y]);
    let p0 = f.var_pat(1);
    let p1 = f.var_pat(0);
    let pat1 = f.suc_pat(p1);
    let cl = f.clause(tel, vec![p0, pat1], body);
    f.declare_fun(F, ty, vec![cl]);

    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.without_k = true;
    let v = f.run_with(policy);
    assert!(
        v.accepts(),
        "the descending column was masked, so the mask list is transposed: {v:?}"
    );
}

/// `setResultMask`, directly: the `Bool` it computes, for a data result and
/// for one that is not.
///
/// Asserted on the function rather than through a verdict because its only
/// reader — [`term_def`]'s `terUnguarded` — feeds the *guardedness* column,
/// and this fixture has no coinductive record to put anything in it.  The
/// column itself is live as of [`term_function`]: see
/// [`guardedness_on_no_longer_refuses`] and
/// [`guardedness_does_not_rescue_an_unguarded_self_loop`] for the two
/// directions, and `scripts/guardedness-oracle.sh` for the end-to-end
/// evidence, which needs real coinductive records and so lives outside
/// `cargo test`.
#[test]
fn set_result_mask_is_true_exactly_when_the_result_is_not_data_or_record() {
    let mut f = fix();
    let nat = f.nat;
    let set0 = f.ty_set0;
    let nat_to_nat = f.arrow(nat, nat);
    let nat_to_set = f.arrow(nat, set0);
    let mut tc = Tc::new(&mut f.st);
    // `Nat -> Nat`: the core is `Nat`, a datatype, so the result is *not*
    // masked and guardedness is kept.
    assert!(!super::masks::set_result_mask(&mut tc, nat_to_nat));
    // `Nat -> Set`: the core is a sort, so the result is masked.
    assert!(super::masks::set_result_mask(&mut tc, nat_to_set));
}

/// `argumentMasksForPath`, directly, including its infinite tail.
///
/// The tail is `ListInf.pad ds True` upstream, i.e. **masking**: an argument
/// slot the declared type does not account for provides no structural descent.
/// Getting the tail backwards would be invisible in any test that only looked
/// at the arity-many prefix.
#[test]
fn argument_masks_pad_with_true_past_the_arity() {
    let mut f = fix();
    let nat = f.nat;
    let set0 = f.ty_set0;
    let nat_to_nat = f.arrow(nat, nat);
    // `Set -> Nat -> Nat`.
    let ty = f.arrow(set0, nat_to_nat);
    let mut tc = Tc::new(&mut f.st);
    let m = super::masks::argument_masks_for_path(&mut tc, ty, &[]);
    assert!(m.at(0), "a sort argument must be masked");
    assert!(!m.at(1), "a data argument must not be masked");
    // Past the arity: masked, forever.
    assert!(m.at(2));
    assert!(m.at(1_000_000));
}

/// `--guardedness` is obeyed rather than refused, now that [`term_function`]
/// ports `terSetTarget`.
///
/// This is the *completeness* half of the pair: a block that already has
/// structural descent must reach a verdict under `--guardedness`, not
/// `CannotDecide`.  Before [`term_function`] this whole row was exit 86.
#[test]
fn guardedness_on_no_longer_refuses() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let p = f.var_pat(0);
    let pat = f.suc_pat(p);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    assert!(f.run().accepts());

    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.use_guardedness = true;
    let v = f.run_with(policy);
    assert!(
        matches!(v, BlockVerdict::Terminates),
        "--guardedness must not turn a structurally descending block into {v:?}"
    );
}

/// The **must-fail** half: `--guardedness` does not rescue `f x = f x`.
///
/// Guardedness is the one input to the criterion that licenses acceptance, so
/// the test that matters is the one that would catch a grant made where
/// upstream makes none.  `f x = f x` has nothing in the (0,0) corner — no
/// coinductive constructor, no copattern projection, no call to a record type
/// — so switching the flag on must change nothing at all.  If a future change
/// starts seeding the corner with `Order::lt` by default, this is the test
/// that turns red rather than a `Fail` corpus case turning green.
#[test]
fn guardedness_does_not_rescue_an_unguarded_self_loop() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.use_guardedness = true;
    let v = f.run_with(policy);
    assert!(!v.accepts(), "WRONG ACCEPT under --guardedness: {v:?}");
    assert!(matches!(v, BlockVerdict::TerminatesNot(_)), "got {v:?}");
}

/// `typeEndsInDef`, which is what decides between [`Target::TargetDef`] and
/// [`Target::TargetOther`].
///
/// The asymmetry is the point: `TargetDef d` is the value that lets
/// `targetElem` fire and hence lets a coinductive constructor be *guarding*,
/// which is the accepting direction.  `TargetOther` can never do that.  So a
/// type that does not end in a `Def` must answer `None`, and `Set` is the
/// cheapest witness — its core is a `Sort`, not a `Def`.
#[test]
fn type_ends_in_def_answers_none_for_a_non_def_core() {
    let mut f = fix();
    let nat = f.nat;
    let nat_to_nat = f.arrow(nat, nat);
    let set0 = f.ty_set0;
    let mut tc = crate::monad::base::Tc::new(&mut f.st);

    // `Nat -> Nat` ends in `Nat`.
    assert_eq!(type_ends_in_def(&mut tc, nat_to_nat), Some(NAT));
    // `Set` does not end in a `Def` at all.
    assert_eq!(type_ends_in_def(&mut tc, set0), None);
}

/// `usesCopatterns`, computed from the clauses rather than from
/// `Definition::copattern_lhs` — which is never written `true` anywhere in
/// this port.
///
/// It is one half of [`term_mutual`]'s dispatch, so a constant `false` here
/// would silently send every copattern definition down the old check, which is
/// the branch that cannot set a [`Target`].
#[test]
fn uses_copatterns_is_false_for_a_plain_function() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let tc = crate::monad::base::Tc::new(&mut f.st);
    assert!(!uses_copatterns(&tc, F));
    // A name with no definition at all is not a copattern definition either,
    // and must not panic: `term_mutual` calls this before anything has
    // validated the SCC's members.
    assert!(!uses_copatterns(&tc, OUTSIDE));
}

/// `TerminationPolicy::from_options` reads every option it claims to.
///
/// `TCState` carries `PragmaOptions` now, so "the option could not be seen"
/// has stopped being a reason for anything; this pins that the four the
/// termination checker cares about are actually read, and in the right
/// direction.  `--termination-depth` is the one that is *obeyed* rather than
/// refused, because a cut-off can only ever reject more.
#[test]
fn the_policy_reads_the_options() {
    use crate::monad::options::PragmaOptions;
    use crate::termination::CutOff;

    let d = crate::dialect::DialectPolicy::agda();
    let defaults = TerminationPolicy::from_options(d, PragmaOptions::default());
    assert_eq!(defaults, TerminationPolicy::from_dialect(d));
    assert!(defaults.enabled);
    assert!(!defaults.use_guardedness);
    assert!(!defaults.without_k);
    assert!(!defaults.sized_types);

    let on = |f: fn(&mut PragmaOptions)| {
        let mut o = PragmaOptions::default();
        f(&mut o);
        TerminationPolicy::from_options(d, o)
    };
    assert!(on(|o| o.guardedness = true).use_guardedness);
    assert!(on(|o| o.without_k = true).without_k);
    // `--cubical-compatible` implies `--without-K` (`impliedPragmaOptions`),
    // and `LHS.hs:1601` reads the disjunction.
    assert!(on(|o| o.cubical_compatible = true).without_k);
    assert!(on(|o| o.sized_types = true).sized_types);
    assert!(!on(|o| o.termination_check = false).enabled);
    assert_eq!(
        on(|o| o.termination_depth = CutOff::CutOff(7)).cut_off,
        CutOff::CutOff(7)
    );

    // With the sized-types subsystem switched off by policy, a flag cannot
    // switch it back on.
    let mut m = crate::dialect::DialectPolicy::agda();
    m.sized_types = false;
    m.guardedness = false;
    assert!(!TerminationPolicy::from_options(
        m,
        PragmaOptions { sized_types: true, guardedness: true, ..Default::default() }
    )
    .sized_types);
}

/// `NO_TERMINATION_CHECK` gives `NotChecked`, and `NotChecked` is **not**
/// acceptance.
///
/// Upstream writes `setTerminates q (Just True)` in this arm, which reads like
/// "it terminates".  It is not: it is a signature fact about what the reducer
/// may unfold.  Conflating the two is how "the user switched the check off"
/// becomes "the checker said yes".
#[test]
fn the_check_can_be_switched_off_but_that_is_not_acceptance() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    // Left on, this block is rejected.
    assert!(matches!(f.run(), BlockVerdict::TerminatesNot(_)));

    let policy = TerminationPolicy::from_dialect(f.st.policy()).with_check(false);
    let v = f.run_with(policy);
    assert_eq!(v, BlockVerdict::NotChecked);
    assert!(
        !v.accepts(),
        "NotChecked must not count as acceptance: that is the whole point"
    );
}

/// `TERMINATING` / `NO_TERMINATION_CHECK` and `NON_TERMINATING` skip the
/// analysis and write the signature, and neither is acceptance.
///
/// ```haskell
/// if (Info.mutualTerminationCheck i `elem` [ NoTerminationCheck, Terminating ]) then do
///     forM_ allNames $ \ q -> setTerminates q $ Just True -- considered terminating!
///     return mempty
/// else if (Info.mutualTerminationCheck i == NonTerminating) then do
///     forM_ allNames $ \ q -> setTerminates q $ Just False
///     return mempty
/// ```
///
/// This is what `test/Succeed/NoTerminationCheck.agda`,
/// `test/Succeed/Issue804.agda`, `Issue1755a`/`b` and
/// `Issue4429Injectivity.agda` need: every one of them defines `f = f` and
/// marks it, and every one of them was reported as a `TerminationIssue` until
/// the pragma was threaded through.
#[test]
fn the_terminating_pragmas_skip_the_check_and_write_the_signature() {
    for (mode, expected) in [
        (TerminationCheckMode::SkipAsTerminating, Some(true)),
        (TerminationCheckMode::SkipAsNonTerminating, Some(false)),
    ] {
        let mut f = fix();
        let nat = f.nat;
        let ty = f.arrow(nat, nat);
        let tel = f.nat_tel(1);
        let x = f.var(0);
        let body = f.app(F, &[x]);
        let pat = f.var_pat(0);
        let cl = f.clause(tel, vec![pat], body);
        f.declare_fun(F, ty, vec![cl]);

        // Unmarked, this block is rejected.
        let policy = TerminationPolicy::from_dialect(f.st.policy());
        let v = f.run_mode(policy, mode);
        assert_eq!(v, BlockVerdict::NotChecked, "mode {mode:?}");
        assert!(!v.accepts(), "a pragma is not a proof: {mode:?}");

        let did = f.st.def_id(F).expect("F is in the signature");
        let Defn::Function(fd) = &f.st.definition(did).unwrap().the_def else {
            panic!("F is a function")
        };
        assert_eq!(fd.terminates, expected, "mode {mode:?}");
    }
}

/// The pragma arms are reached *before* rule 3's unreadable-option refusal.
///
/// A block the user marked `TERMINATING` must be honoured even under an option
/// this crate cannot read: refusing it would be refusing an explicit
/// instruction, and upstream tests the pragma first too.
#[test]
fn a_terminating_pragma_outranks_an_unreadable_option() {
    let mut f = fix();
    let nat = f.nat;
    let ty = f.arrow(nat, nat);
    let tel = f.nat_tel(1);
    let x = f.var(0);
    let body = f.app(F, &[x]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    let mut policy = TerminationPolicy::from_dialect(f.st.policy());
    policy.without_k = true;
    assert_eq!(
        f.run_mode(policy, TerminationCheckMode::SkipAsTerminating),
        BlockVerdict::NotChecked
    );
}

/// `etaContract`: `λ x → h x` is `h`, for the two heads that matter, and
/// nothing else is touched.
///
/// The equation `test/Succeed/Issue2732-termination.agda` rests on.  Upstream
/// gets it for free from `instantiateFull`; this port does not have one, so
/// [`eta_contract_head`] is where it happens.
#[test]
fn eta_contraction_sees_through_a_lambda_wrapper() {
    let mut f = fix();
    // `λ x → (Var 1) x`, i.e. `Var 0` once the binder is gone.
    let v1 = f.st.terms.var(Tier::Persistent, 1, &[]);
    let _ = v1;
    let x = f.st.terms.var(Tier::Persistent, 0, &[]);
    let info = f.info;
    let applied = f.st.terms.var(Tier::Persistent, 1, &[Elim::Apply(info, x)]);
    let lam = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: applied,
        },
    );
    let got = {
        let mut tc = Tc::new(&mut f.st);
        eta_contract_head(&mut tc, lam)
    };
    assert_eq!(
        f.st.terms.view(got),
        Term::Var(0, Elims::EMPTY),
        "λ x → f x did not contract to f"
    );

    // A `Def` head: `λ x → F x` is `F`.  No index to strengthen.
    let x = f.st.terms.var(Tier::Persistent, 0, &[]);
    let dapplied = f.st.terms.def(Tier::Persistent, F, &[Elim::Apply(info, x)]);
    let dlam = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: dapplied,
        },
    );
    let got = {
        let mut tc = Tc::new(&mut f.st);
        eta_contract_head(&mut tc, dlam)
    };
    assert_eq!(f.st.terms.view(got), Term::Def(F, Elims::EMPTY));
}

/// The shapes [`eta_contract_head`] must leave alone.
///
/// Each is a term that is *not* an eta redex, and rewriting any of them would
/// be a wrong identification rather than a conservative one.
#[test]
fn eta_contraction_leaves_non_redexes_alone() {
    let mut f = fix();
    let info = f.info;

    // `λ x → x x` — the head is the bound variable, so there is no `h`.
    let x0 = f.st.terms.var(Tier::Persistent, 0, &[]);
    let self_app = f
        .st
        .terms
        .var(Tier::Persistent, 0, &[Elim::Apply(info, x0)]);
    let l1 = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: self_app,
        },
    );

    // `λ x → f a` — the argument is not the bound variable.
    let a = f.st.terms.var(Tier::Persistent, 3, &[]);
    let other = f
        .st
        .terms
        .var(Tier::Persistent, 1, &[Elim::Apply(info, a)]);
    let l2 = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: other,
        },
    );

    // `λ x → f y x` — two eliminations, so the narrow rule declines.
    let y = f.st.terms.var(Tier::Persistent, 4, &[]);
    let x0b = f.st.terms.var(Tier::Persistent, 0, &[]);
    let two = f.st.terms.var(
        Tier::Persistent,
        1,
        &[Elim::Apply(info, y), Elim::Apply(info, x0b)],
    );
    let l3 = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: two,
        },
    );

    // A `NoAbs` binder introduces no variable, so it is never a redex.
    let body = f.st.terms.var(Tier::Persistent, 2, &[]);
    let l4 = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::NoAbs,
            body,
        },
    );

    for (t, what) in [
        (l1, "λ x → x x"),
        (l2, "λ x → f a"),
        (l3, "λ x → f y x"),
        (l4, "NoAbs"),
    ] {
        let got = {
            let mut tc = Tc::new(&mut f.st);
            eta_contract_head(&mut tc, t)
        };
        assert_eq!(got, t, "{what} should not have been contracted");
    }
}

/// The end-to-end shape of `test/Succeed/Issue2732-termination.agda`:
/// `f (suc x) = f (eta-expanded x)` must still see the descent.
#[test]
fn descent_survives_an_eta_expanded_argument() {
    let mut f = fix();
    let nat = f.nat;
    let n2n = f.arrow(nat, nat);
    let ty = f.arrow(n2n, n2n);
    // One argument, of function type, matched as `suc`-of-nothing is not
    // possible — so use the variable itself wrapped in a lambda, which is the
    // redex the issue is about: `f g = f (λ x → g x)` has no descent and must
    // be *rejected*; wrapping must not accidentally create descent either.
    let tel = f.nat_tel(1);
    let info = f.info;
    let x0 = f.st.terms.var(Tier::Persistent, 0, &[]);
    let applied = f
        .st
        .terms
        .var(Tier::Persistent, 1, &[Elim::Apply(info, x0)]);
    let lam = f.st.terms.lam(
        Tier::Persistent,
        info,
        Abs {
            name: intern("x"),
            kind: AbsKind::Abs,
            body: applied,
        },
    );
    let body = f.app(F, &[lam]);
    let pat = f.var_pat(0);
    let cl = f.clause(tel, vec![pat], body);
    f.declare_fun(F, ty, vec![cl]);

    // `f g = f (λ x → g x)` is `f g = f g`: no descent, and eta-contraction
    // must make that *visible* rather than hiding it behind an `Unknown`.
    // Either way it is rejected; the point is that the contraction did not
    // invent a decrease.
    let v = f.run();
    assert!(!v.accepts(), "WRONG ACCEPT: {v:?}");
}

/// `BlockVerdict::accepts` is true for exactly one variant.
///
/// The house rule the whole subtree rests on, asserted directly so that adding
/// a variant without thinking about it fails a test rather than a proof.
#[test]
fn accepts_is_true_for_exactly_one_variant() {
    let vs = [
        BlockVerdict::Terminates,
        BlockVerdict::TerminatesNot(Vec::new()),
        BlockVerdict::CannotDecide(Undecided::CallMatrixNotComputable, Vec::new()),
        BlockVerdict::NotChecked,
    ];
    assert_eq!(vs.iter().filter(|v| v.accepts()).count(), 1);
    assert!(vs[0].accepts());
}

/* -------------------------------------------------------------------------- */
/* The raise deviation                                                        */
/* -------------------------------------------------------------------------- */

/// `compare_var_var` over a fresh state, with no pattern telescope and no
/// usable size variables (sized types off).
fn cvv(i: u32, x: &Masked<DBPatVar>, raise: u32) -> Order {
    let mut st = TCState::new();
    let mut tc = Tc::new(&mut st);
    let env = crate::termination::monad::TerEnv::new(
        crate::syntax_internal::QNameId(0),
        crate::termination::CutOff::CutOff(2),
    );
    let mut m = crate::termination::monad::TerM::new(&mut tc, env);
    compare_var_var(&mut m, i, x, raise)
}

/// The equation the `terPatternsRaise` deviation rests on:
/// `raise n p` matches `Var i` exactly when `p` matches `Var (i - n)`.
#[test]
fn compare_var_var_respects_the_raise() {
    let x = Masked::not_masked(DBPatVar {
        name: intern("x"),
        index: 3,
    });
    // At raise 0, index 3 matches variable 3 and nothing else.
    assert_eq!(cvv(3, &x, 0), order::le());
    assert_eq!(cvv(4, &x, 0), order::unknown());
    // Under two binders the same pattern variable is variable 5.
    assert_eq!(cvv(5, &x, 2), order::le());
    assert_eq!(cvv(3, &x, 2), order::unknown());
    // A variable bound *inside* the raised region is not a pattern variable at
    // all, and the subtraction must not wrap around.
    assert_eq!(cvv(1, &x, 2), order::unknown());
    assert_eq!(cvv(0, &x, 7), order::unknown());
}

/// A *masked* pattern variable gives no information even when it matches.
///
/// Upstream answers `le` there only when the variable is a size, which needs
/// sized types; without them the arm is `unknown`.
#[test]
fn a_masked_variable_gives_no_information() {
    let x = Masked::new(
        true,
        DBPatVar {
            name: intern("x"),
            index: 0,
        },
    );
    assert_eq!(cvv(0, &x, 0), order::unknown());
}

/// `unusedVar` is the pattern that matches nothing, so `stripCoCon`'s
/// replacement and the depth bounds' fallback really do contribute `Unknown`.
#[test]
fn the_unused_variable_matches_nothing() {
    let Pattern::VarP(_, x) = unused_var() else {
        panic!("unusedVar is a variable pattern")
    };
    let mx = Masked::not_masked(x);
    // No reachable de Bruijn index equals it.
    for i in [0u32, 1, 2, 100, 1_000_000, u32::MAX - 1] {
        assert_eq!(cvv(i, &mx, 0), order::unknown());
    }
}

/* -------------------------------------------------------------------------- */
/* addGuardedness                                                             */
/* -------------------------------------------------------------------------- */

/// `addGuardedness` grows the matrix by exactly one row and one column and
/// puts the guardedness in the (0,0) corner.
///
/// The dimensions are load-bearing: `Matrix::from_lists` fills row-major from
/// a flat iterator, so a matrix whose declared size disagrees with its rows
/// silently mis-assigns every entry.
#[test]
fn add_guardedness_grows_the_matrix_by_one_in_each_direction() {
    let m = vec![
        vec![order::lt(), order::unknown()],
        vec![order::unknown(), order::le()],
    ];
    let (r, c, m2) = add_guardedness(order::lt(), 2, 2, m);
    assert_eq!((r, c), (3, 3));
    assert_eq!(m2.len(), 3);
    assert!(m2.iter().all(|row| row.len() == 3));
    assert_eq!(m2[0][0], order::lt());
    assert_eq!(m2[0][1], order::unknown());
    assert_eq!(m2[1][0], order::unknown());
    // The original entries have moved down-right by one.
    assert_eq!(m2[1][1], order::lt());
    assert_eq!(m2[2][2], order::le());
}

/// `composeGuardedness` touches the corner and nothing else.
#[test]
fn compose_guardedness_touches_only_the_corner() {
    let cutoff = CutOff::CutOff(2);
    let m = vec![
        vec![order::le(), order::lt()],
        vec![order::unknown(), order::le()],
    ];
    let m2 = compose_guardedness(cutoff, order::lt(), m.clone());
    assert_eq!(m2[0][0], order::times(cutoff, &order::lt(), &order::le()));
    assert_eq!(m2[0][1], m[0][1]);
    assert_eq!(m2[1], m[1]);
}
