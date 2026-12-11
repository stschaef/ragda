//! `Agda.TypeChecking.Rules.Data`: data type and constructor declarations.
//!
//! # What is here
//!
//! | upstream | here |
//! |---|---|
//! | `checkDataDef` | [`check_data_def`] |
//! | `bindParameters` / `bindParameter` | [`bind_parameters`] |
//! | `checkDataSort` | [`check_data_sort`] |
//! | `forceSort` | [`force_sort`] |
//! | `checkConstructor` | [`check_constructor`] |
//! | `constructs` | [`constructs`] |
//! | `fitsIn` | [`fits_in`] |
//! | `checkIndexSorts` | [`check_index_sorts`] |
//! | `isCoinductive` | [`is_coinductive`] |
//! | `Irrelevance.hs`'s `usableMod` | [`usable_at_modality`] (see below) |
//!
//! # What is parked, and why each park is an over-rejection
//!
//! Every one of these raises [`TCErr::NotImplemented`] rather than quietly
//! succeeding, so a definition that needs one is *not* counted as checked.
//!
//! * **Generalized parameters** (`getGeneralizedParameters`,
//!   `bindGeneralizedParameters`).  A data type whose *signature* generalises
//!   would be checked against the wrong telescope: the binders
//!   `generalizeTelescope` would have introduced are not there, and
//!   `generalizeTelescope` is the half of `TypeChecking/Generalize.hs` that is
//!   not ported.  Parked on `DataDefParams::generalized_params` being
//!   non-empty.
//!
//!   A data *constructor* whose type generalises is a different thing and is
//!   handled: `checkConstructorType`'s `A.Generalized` arm runs
//!   [`crate::generalize::generalize_type_`], so `data Vec (A : Set) : N -> Set`
//!   with `variable n : N` and `cons : A -> Vec A n -> Vec A (suc n)` checks.
//! * **The Kan structure of a higher inductive type.**  [`constructs`] returns
//!   [`IsPathCons::PathCons`] for a constructor whose target is reached through
//!   a `Path`, and the data type is registered with its path constructors in
//!   `path_cons` (upstream's `dataHIT`).  Upstream then builds `transp`/`hcomp`
//!   for the type (`defineTranspIx`, `defineTranspFun`, `defineCompData`).
//!   `transpX-D` (`defineTranspIx`) and, for non-indexed non-HIT types,
//!   `defineCompData`'s `hcomp-D` and projections are generated
//!   (`crate::rules::data_comp`); `trD` (`defineTranspFun`) is not generated
//!   but its clauses are run by the transport itself
//!   (`crate::primitive::cubical::kan`, `kan_ix`), which refuses where they
//!   are not ported.  Matching on a non-indexed HIT is ported; see
//!   `crate::coverage::split` for the missing `hcomp` clause.
//! * **`defineProjections`** is generated with `hcomp-D`; see
//!   `crate::rules::data_comp`.
//! * **Forcing** (`computeForcingAnnotations`).  `ConstructorData::forced` is
//!   all [`IsForced::NotForced`].  In [`fits_in`] a *forced* argument skips the
//!   sort check, so the conservative default checks strictly more.
//! * **The `--cubical-compatible` Kan definitions**: `defineTranspIx` and
//!   `defineTranspFun` (`Rules/Data.hs:192`) and `defineCompData`
//!   (`Rules/Data.hs:323`).  These are the two `cubicalCompatibleOption`
//!   readers in this module and **neither is a check** — both *generate*
//!   definitions.  The discharge is below, because "we did not build it" is
//!   only safe if nothing can look.
//!
//! # `--cubical-compatible`: what this module owes, and who is owed it
//!
//! `Rules/Data.hs` holds two of the eight `cubicalCompatibleOption` readers in
//! `agda` 2.9.0.  Neither rejects anything on its own; what they do is fill
//! three signature fields, and the question is whether leaving those fields
//! empty is observable.  `agda`'s *own* readers of them are the whole list:
//!
//! | field | filled by | read by |
//! |---|---|---|
//! | `conComp` | `defineCompData` (`Data.hs:323`), `Record/Cubical.hs:53` | `Primitive/Cubical.hs:671`, `:700` |
//! | `recComp` | `Record/Cubical.hs:62`, `:74` | `Primitive/Cubical.hs:556` |
//! | `dataTransp` | `defineTranspFun` (`Data.hs:192`) | `Primitive/Cubical.hs:574` |
//! | `dataTranspIx` | `defineTranspIx` (`Data.hs:192`) | `Coverage/Cubical.hs:69`, `Positivity/OccurrenceAnalysis.hs:734` |
//!
//! (`recComp` is `rules::record`'s field, not this module's; it is in the table
//! because the inherited version of this note listed three fields and the
//! record site fills a fourth, so a reader checking the enumeration against
//! `grep` would have found it short.)
//!
//! and each reader is accounted for:
//!
//! * every `Primitive/Cubical.hs` site is inside the reduction of `primTransp`,
//!   `primHComp` or `primComp`, which `crate::primitive::cubical::kan` now
//!   ports: `dataTransp` is read as `trD`'s clauses run in place, a
//!   constructor's `conComp` as the generated `hcomp-D`, `dataTranspIx` as the
//!   generated `transpX-D`; where one of those is absent here and upstream
//!   would have it, the reduction **refuses** (an indexed HIT, an index or
//!   field outside `Type _`, `conComp`'s `transp` half, which only the
//!   no-`trD` equation reads);
//! * `Coverage/Cubical.hs` is reached from `computeHCompSplit`, which
//!   [`crate::coverage::split`]'s `compute_neighbourhoods` now refuses for
//!   exactly the families that reach it;
//! * **`OccurrenceAnalysis.hs:734` is the one that is *ported*, not refused.**
//!   It adds `transpX-D` to an indexed family's constructor list for the
//!   positivity check, and dropping it drops edges, which accepts programs
//!   `agda` rejects.  [`crate::positivity::check`]'s `plan_transp_ix` rebuilds
//!   the occurrences that constructor carries.  The witness that this is not
//!   hypothetical is `scripts/cubical-oracle.sh`'s `RejTranspIxPos` /
//!   `AccWithKPos` pair.
//!
//! The third reader in this file's neighbourhood, `checkNoLocalRewrites`
//! (`Data.hs:194`), *is* a rejection: a data type whose parameter telescope
//! binds local rewrite variables cannot have a transport function, so it is a
//! `CannotGenerateTransportLocalRewrite` error.  It is vacuous here for a
//! reason that does not depend on this file — `theRewVars` is non-empty only
//! under `--local-rewriting`, which `agda-cli`'s option table gates at the
//! type-check stage, so no module that reaches [`check_data_def`] has one.
//!
//! # A data type inside a parameterised module
//!
//! `checkDataDef` opens with `addSection (qnameToMName name)` and
//! `instantiateDef`, and both are ported.  They are not optional:
//!
//! * the **section for the datatype module** is what `freeVarsToApply` finds
//!   for a *constructor*, whose `QName` lives in `D`'s module rather than in
//!   the enclosing one;
//! * **`instantiateDef`** is what makes `npars` count the data type's own
//!   parameters.  The signature stores the absolute count (`Rules/Decl.hs`'s
//!   `addConstant` does `abstract tel`, which adds `size Γ` to
//!   `DataOrRecSig`), so without it [`bind_parameters`] would demand a user
//!   binding for each of the enclosing module's parameters.
//!
//! At the end every count gains `size Γ` back — `dataPars` and `conPars` —
//! and Γ goes in front of both types, **visible** on the data type and
//! **hidden** on the constructor, which is `addConstant`'s `Constructor{} ->
//! fmap hideOrKeepInstance tel` arm.  So `P.Box Ty` is written with its module
//! parameter and `P.box t` without it; `agda` 2.9.0 rejects `P.box Ty t`, and
//! so does this.
//!
//! # Positivity and termination are deliberately **not** approximated
//!
//! Upstream runs the positivity checker over a mutual block from
//! `Rules/Decl.hs` and reports a failure as a *warning* that `errorWarnings`
//! promotes to fatal.  Neither the checker nor that promotion is in this
//! change, and approximating either would be worse than not having it: a
//! hand-rolled "looks positive to me" is exactly the kind of unsound accept the
//! porting rules forbid.
//!
//! So [`check_data_def`] emits one `TCWarning` per data type recording that the
//! check did not run, and `DatatypeData::mutual` stays `None` (upstream's "the
//! positivity checker has not run yet").  The fact is then observable rather
//! than invisible.
//!
//! # The `--without-K` gates read the option
//!
//! Two upstream checks are gated on `withoutKOption`:
//!
//! * `fitsIn`'s `usableAtModality'` call (`Rules/Data.hs:1755`);
//! * `checkIndexSorts` (`Rules/Data.hs:179`, also `unless (uc ==
//!   NoUniverseCheck)`).
//!
//! Both used to run **unconditionally**, behind a `const WITHOUT_K: bool =
//! true`.  That never over-accepted, but it rejected every with-K file whose
//! data type has an index in a larger universe than the type itself —
//! `data _≡_ {a} {A : Set a} (x : A) : A → Set`, the commonest declaration in
//! the corpus — under a `NotLeqSort` this build then refused to stand behind.
//! The 2026-10-20 census put 26 `test/Succeed` and 17 `test/Fail` cases on
//! that one raise.  [`without_k`] now reads the option, as
//! `rules::lhs::unify::KRule` already does; `--cubical-compatible` and
//! `--cubical` set it by default, as `cubicalCompatibleFlag` does upstream
//! (`Interaction/Options/Base.hs:1208`).  `scripts/index-sorts-oracle.sh` is
//! the standing check, both directions.

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{
    self, ArgInfo, DataOrRecord, Induction, Modality, PositivityCheck, UniverseCheck,
};
use agda_syntax::info::DefInfo;
use agda_utils::Symbol;

use crate::monad::base::{Call, Tc, TCErr, TCM, TypeError};
use crate::monad::context::CxEntry;
use crate::monad::state::{
    ConstructorData, DatatypeData, Definition, Defn, DefnPatch, IsAbstract, IsForced, Language,
    TCWarning,
};
use crate::rules::{add_context_var, generic_error, term, type_error};
use crate::syntax_internal::{
    Abs, AbsKind, Blocker, ConHead, DomId, Elim, Persistent, QNameId, Sort, SortId, Tele,
    TeleEntry, Telescope, Term, TermId, Tier, Type, Univ,
};

/// `withoutKOption = optWithoutK <$> pragmaOptions` (`Monad/Base.hs:6321`),
/// as `Rules/Data.hs:179` and `:1755` read it.  See the module header.
fn without_k(tc: &Tc<'_>) -> bool {
    tc.st.pragma_options().without_k_option()
}

/// `IsPathCons`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IsPathCons {
    PathCons,
    PointCons,
}

/* -------------------------------------------------------------------------- */
/* Small shared helpers                                                       */
/* -------------------------------------------------------------------------- */

/// `sortType s = El (univSort s) (Sort s)`: the type a sort inhabits.
///
/// The copy in [`crate::rules::term`] is private, so this is a second one.
pub(crate) fn sort_as_type(tc: &mut Tc<'_>, s: SortId) -> Type {
    let up = term::univ_sort(tc, s);
    let t = tc.st.terms.sort_term(Tier::Scratch, s);
    Type { sort: up, term: t }
}

/// The sort of a `Dom`.
pub(crate) fn dom_sort_of(tc: &mut Tc<'_>, d: DomId) -> SortId {
    term::dom_type(tc, d).sort
}

/// Store a `Sort` in a `DatatypeData::sort`.
///
/// # Deviation from the Haskell original, and a discrepancy worth fixing
///
/// Upstream's `_dataSort` is a `Sort`.  `monad/state.rs` types the field as
/// `Persistent<Type>`, so the sort is stored as the *type of the sort*, `El
/// (univSort s) (Sort s)`, and read back by [`data_sort_of`] matching the
/// `Term::Sort` node.  The round trip is lossless, but the field should be a
/// `SortId`; changing it is a `monad/state.rs` edit, outside this change.
fn store_data_sort(tc: &mut Tc<'_>, s: SortId) -> Persistent<Type> {
    let t = sort_as_type(tc, s);
    tc.st.terms.promote_ty(t)
}

/// The inverse of [`store_data_sort`].
#[must_use]
pub fn data_sort_of(tc: &Tc<'_>, d: &DatatypeData) -> Option<SortId> {
    match tc.st.terms.term(d.sort.get().term) {
        Term::Sort(s) => Some(s),
        _ => None,
    }
}

/// `telView`: [`crate::telescope::tele_view`] is `telView'`, which does not
/// reduce.  This is the monadic one.
///
/// # An explicit loop, not a recursion
///
/// The depth of this walk follows the *normal form* of the type, not the source
/// text, so it is a loop with an accumulator.
pub(crate) fn tele_view_m(tc: &mut Tc<'_>, mut t: Type) -> TCM<(Telescope, Type)> {
    let mut tel = Tele::empty();
    loop {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok((
                tel,
                Type {
                    sort: t.sort,
                    term: head,
                },
            ));
        };
        tel.extend(cod.name, dom);
        t = match cod.kind {
            AbsKind::Abs => cod.body,
            AbsKind::NoAbs => {
                let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
            }
        };
    }
}

/// `hideAndRelParams = hideOrKeepInstance . mapRelevance nonStrictToRelevant`.
fn hide_and_rel_params(info: &ArgInfo) -> ArgInfo {
    let mut out = info.clone();
    common::hide_or_keep_instance(&mut out);
    if matches!(out.modality.relevance, common::Relevance::ShapeIrrelevant(_)) {
        out.modality.relevance = common::relevant();
    }
    out
}

/// The `QName` of a constructor declaration, seeing through the `A.ScopedDecl`
/// the scope checker wraps it in.  `None` for anything [`check_constructor`]
/// would refuse anyway.
fn constructor_name(con: &a::Constructor) -> Option<&a::name::QName> {
    match con {
        a::Declaration::ScopedDecl(sd) if sd.decls.len() == 1 => {
            sd.decls.first().and_then(constructor_name)
        }
        a::Declaration::Axiom(ax) => Some(&ax.name),
        _ => None,
    }
}

/// `fmap hideOrKeepInstance` over a telescope: `addConstant`'s treatment of
/// the *context* telescope when what it is storing is a `Constructor`.
///
/// ```haskell
/// addConstant q d = do
///   tel <- getContextTelescope
///   let tel' = … case theDef d of
///         Constructor{} -> fmap hideOrKeepInstance tel
///         … -> tel
/// ```
///
/// This is why `P.box` from outside `module P (A : Set)` reads `{A : Set} → A
/// → Box A` and is written `P.box t`, while `P.Box` reads `(A : Set) → Set`
/// and is written `P.Box Ty`.  Checked against `agda` 2.9.0, which rejects
/// `P.box Ty t` with `[UnequalTypes]`.
pub(crate) fn hide_or_keep_instance_tele(tc: &mut Tc<'_>, tel: &Telescope) -> Telescope {
    let mut out = Tele::empty();
    for e in &tel.entries {
        let mut d = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        common::hide_or_keep_instance(&mut info);
        d.info = tc.st.terms.intern_arg_info(info);
        let dom = tc.st.terms.alloc_dom(Tier::Scratch, d);
        out.entries.push(TeleEntry { name: e.name, dom });
    }
    out
}

/// `fmap hideAndRelParams` over a telescope.
pub(crate) fn hide_and_rel_tele(tc: &mut Tc<'_>, tel: &Telescope) -> Telescope {
    let mut out = Tele::empty();
    for e in &tel.entries {
        let mut d = *tc.st.terms.dom(e.dom);
        let info = tc.st.terms.arg_info(d.info).clone();
        let info = hide_and_rel_params(&info);
        d.info = tc.st.terms.intern_arg_info(info);
        let dom = tc.st.terms.alloc_dom(Tier::Scratch, d);
        out.entries.push(TeleEntry { name: e.name, dom });
    }
    out
}

/// `addContext tel`, keeping [`crate::rules::VarStack`] in step.
///
/// `Tc::add_context_tele` pushes context entries without pushing the matching
/// `VarEntry::Bound`, which would desynchronise the de Bruijn accounting
/// `get_var_info` does.  These binders carry no source name, so nothing can
/// resolve to them; they still occupy a slot.
pub(crate) fn add_context_tele_anon<R>(
    tc: &mut Tc<'_>,
    tel: &[TeleEntry],
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let Some((e, rest)) = tel.split_first() else {
        return k(tc);
    };
    let entry = CxEntry {
        name: e.name,
        dom: e.dom,
    };
    let rest = rest.to_vec();
    add_context_var(tc, None, entry, move |tc| {
        add_context_tele_anon(tc, &rest, k)
    })
}

/// How many parameters a data/record *signature* telescope binds.
///
/// Upstream this is `size ptel` inside `checkAxiom`'s
/// `checkGeneralizeTelescope`; the port's `check_pi_telescope` fuses the
/// telescope into the `Pi` and never materialises it, so `Rules/Decl` needs
/// this to fill `Defn::DataOrRecSig { n_pars }`.
#[must_use]
pub fn sig_n_pars(tel: &[a::TypedBinding]) -> u32 {
    tel.iter()
        .map(|b| match b {
            a::TypedBinding::TBind(t) => t.names.len() as u32,
            a::TypedBinding::TLet(_) => 0,
        })
        .sum()
}

/// `Info.defAbstract i`.
pub(crate) fn is_abstract(i: &DefInfo) -> IsAbstract {
    match i.is_abstract {
        common::IsAbstract::AbstractDef => IsAbstract::AbstractDef,
        common::IsAbstract::ConcreteDef => IsAbstract::ConcreteDef,
    }
}

/// `addConstant'`, with every `Definition` field at upstream's default.
pub(crate) fn add_definition(
    tc: &mut Tc<'_>,
    qid: QNameId,
    ty: Persistent<Type>,
    md: common::Modality,
    the_def: Defn,
) {
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        modality: md,
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: Blocker::never(),
        language: Language::WithoutK,
        the_def,
    });
}

// `warn_checks_not_run` was here.  It emitted one warning per data and record
// type saying the termination checker had not run.  It has run since
// `rules::decl::check_termination` was wired, so the warning is gone: see that
// function for the verdict ladder that replaced it.

/// `propToType` (`Syntax/Internal.hs:1174`): a known `UProp` sort becomes the
/// `UType` sort at the same level, everything else is unchanged.
///
/// ```haskell
/// propToType = \case
///   Univ UProp l -> Univ UType l
///   Inf  UProp l -> Inf  UType l
///   s -> s
/// ```
///
/// The `Inf` case is `Propω`, and leaving it out was not harmless: it is the
/// half that lets a `data` constructor squash a `Propω`, and
/// `test/Succeed/Issue7761.agda` — "Allow propositional squashing also in
/// Propω" — is rejected with `[ConstructorDoesNotFitInData]` without it.  That
/// went unnoticed because `--prop` was gated in `agda-cli`'s option table, so
/// nothing with a `Propω` in it ever reached `fitsIn`.
pub(crate) fn prop_to_type(tc: &mut Tc<'_>, s: SortId) -> SortId {
    match tc.st.terms.view_sort(s) {
        Sort::Univ(Univ::UProp, l) => {
            tc.st
                .terms
                .univ_sort(Tier::Scratch, Univ::UType, l)
        }
        Sort::Inf(Univ::UProp, k) => tc.st.terms.inf_sort(Tier::Scratch, Univ::UType, k),
        _ => s,
    }
}

/* -------------------------------------------------------------------------- */
/* checkDataDef                                                               */
/* -------------------------------------------------------------------------- */

/// `checkDataDef i name pc uc (A.DataDefParams gpars ps) cs`.
///
/// Assumes the *signature* has already been checked and is in the signature
/// table as `Defn::DataOrRecSig { n_pars }` (upstream's `checkAxiom` with
/// `kind = DataName`).
pub fn check_data_def(
    tc: &mut Tc<'_>,
    i: &DefInfo,
    name: &a::name::QName,
    pc: PositivityCheck,
    uc: UniverseCheck,
    params: &a::DataDefParams,
    cs: &[a::Constructor],
) -> TCM<()> {
    let qid = tc.st.terms.intern_qname(name.clone());
    if let Some(rs) = tc.st.printing.def_name_ranges.as_mut() {
        rs.insert(qid, agda_syntax::position::HasRange::range(name));
    }
    if pc == PositivityCheck::NoPositivityCheck {
        tc.st.printing.no_positivity_check.insert(qid);
    }
    // `CheckDataDef (getRange name) …` (`Rules/Data.hs:72`).
    let nr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(name));
    crate::rules::term::hl_call_at(tc, || agda_syntax::position::HasRange::range(name), |tc| {
        tc.trace_call_ranged(Call::CheckDataDef(qid), nr, |tc| {
            check_data_def_go(tc, qid, i, name, pc, uc, params, cs)
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn check_data_def_go(
    tc: &mut Tc<'_>,
    qid: QNameId,
    i: &DefInfo,
    name: &a::name::QName,
    // `NO_POSITIVITY_CHECK` is read by `decl::mutual_checks`, which runs both
    // the positivity and the termination check for the whole block; nothing
    // per-definition consumes it any more (it used to gate the
    // `warn_checks_not_run` warning).  Kept in the signature because it is
    // part of `checkDataDef`s parameters upstream.
    _pc: PositivityCheck,
    uc: UniverseCheck,
    params: &a::DataDefParams,
    cs: &[a::Constructor],
) -> TCM<()> {
    // `addSection (qnameToMName name)`: the *datatype module*.
    //
    // Every constructor's `QName` lives in it, so without this
    // `freeVarsToApply` finds no section for a constructor and a use of one
    // inside the enclosing parameterised module gets none of its parameters.
    // Its telescope is the current context — Γ, the enclosing module's
    // parameters — because `addSection` stores `getContextTelescope` and the
    // data type's own parameters are not bound yet.
    //
    // # A front-end deviation this used to have to absorb — now **fixed**
    //
    // `qnameToMName x'` *is* the datatype module upstream: `ConcreteToAbstract`
    // writes `let m = qnameToMName x'; createModule (Just IsDataModule) m`, so
    // the module's last component is the very `Name` the data type has.  This
    // port's scope checker used to call `ScopeM::fresh_qmodule` instead, which
    // allocates a **fresh** `Name` — and `Name`'s `Eq` is `NameId` equality, so
    // `qnameToMName D` and the module the constructors actually lived in
    // printed the same and compared unequal.
    //
    // Registering only `qnameToMName name` therefore registered a module nobody
    // looked up, `freeVarsToApply` on a constructor answered `[]`, and the
    // constructor kept its module parameters in the spine — which typechecks
    // whenever the omitted parameter is inferable and is wrong when it is not
    // (`test/Succeed/Issue2018.agda`, where a named implicit `{A = B}` then
    // matches the *module's* binder instead of the data type's).
    //
    // `concrete_to_abstract::check_data_or_rec_sig` now uses `to_mname()`, and
    // `rules::decl`'s `a_constructors_module_is_qname_to_mname_of_its_data_type`
    // pins it.  The loop below is therefore redundant — every `q.module_name`
    // *is* `m` — and is kept as a cheap assertion: `add_section` is idempotent
    // on identical content, so a second spelling would cost one hash lookup and
    // a reappearance of the deviation would not go unnoticed.
    {
        let m = name
            .module_name
            .clone()
            .qualify_m(a::name::ModuleName::from_list(vec![name.name.clone()]));
        crate::rules::decl::add_section_for(tc, m)?;
        for c in cs {
            if let Some(q) = constructor_name(c) {
                crate::rules::decl::add_section_for(tc, q.module_name.clone())?;
            }
        }
    }

    // `def <- instantiateDef =<< getConstInfo name; t <- instantiateFull $ defType def`
    //
    // The signature stores the *absolute* type and parameter count (see
    // `Rules/Decl.hs`'s `add_constant`: `abstract tel` adds `size tel` to
    // `DataOrRecSig`'s count), so both have to be relativised to Γ before
    // `bindParameters` can split the user's parameters off the front.  Without
    // it, `npars` would count Γ's binders as parameters of *this* data type
    // and `bind_parameters` would demand a user binding for each of them.
    let Some(did) = tc.st.def_id(qid) else {
        return term::no_such_def(tc, name);
    };
    let (abs_t, abs_defn) = {
        let Some(def) = tc.st.definition(did) else {
            return term::no_such_def(tc, name);
        };
        (def.ty.get(), def.the_def.clone())
    };
    let gamma = tc.context_telescope();
    let vs = crate::rules::decl::free_vars_to_apply(tc, name)?;
    if vs.len() != gamma.len() {
        // The context holds binders that are not the enclosing module's
        // parameters, so `abstract Γ` at the end would quantify over
        // something no use site will re-apply.  See
        // `Rules/Decl.hs`'s `refuse_under_module_parameters`.
        return Err(TCErr::NotImplemented(
            "data definition under binders that are not module parameters \
             (Rules/Data.hs checkDataDef, upstream's escapeContext)",
        ));
    }
    let (t, npars) = {
        let (t, defn) = crate::rules::decl::instantiate_def(tc, abs_t, abs_defn, &vs)?;
        let npars = match &defn {
            Defn::DataOrRecSig { n_pars } => *n_pars,
            // Upstream `__IMPOSSIBLE__`: the signature is checked first.  Here
            // it is reachable when a driver registers the signature as a plain
            // axiom, so it is an error rather than a panic.
            _ => {
                return generic_error(
                    tc,
                    "the data type's signature was not registered as a DataOrRecSig",
                )
            }
        };
        (t, npars)
    };

    // `t <- unTelV <$> telView t`: force the `Pi` shape into view.
    let (sig_tel, sig_core) = tele_view_m(tc, t)?;
    let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &sig_tel, sig_core);
    // What goes back in the signature is the *absolute* type: `escapeContext
    // (size tel) $ addConstant' name … t`, and `addConstant`'s `abstract Γ`.
    let n_gamma = gamma.len() as u32;
    let t_persist = {
        let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &gamma, t);
        tc.st.terms.promote_ty(full)
    };

    let mut tel_acc = Tele::empty();
    // `parNames <- getGeneralizedParameters gpars name`, then
    // `bindGeneralizedParameters parNames t $ \ gtel t0 ->
    //  bindParameters (npars - length parNames) ps t0`.
    let par_names = get_generalized_parameters(tc, &params.generalized_params, qid)?;
    let (cons, path_cons) = bind_generalized_parameters(
        tc,
        &par_names,
        npars,
        &params.params,
        t,
        &mut tel_acc,
        &mut |tc, tel, t0| {
            // `TelV ixTel s0 = telView' t0` — the *pure* view, as upstream: the
            // indices must be syntactically present.
            let (ix_tel, s0) = crate::telescope::tele_view(&mut tc.st.terms, t0);
            let nof_ixs = ix_tel.len() as u32;

            let s = check_data_target_sort(tc, name, &ix_tel, nof_ixs, s0)?;

            let tel_prime = hide_and_rel_tele(tc, tel);
            // `let npars = size tel`, plus the `size Γ` that `addConstant`'s
            // `abstract tel` adds (`Substitute.hs`: `Datatype{ dataPars = np }
            // -> d { dataPars = np + size tel }`).  The parameters of a data
            // type inside `module P (A : Set)` are `A` and then the ones the
            // user wrote, because that is the shape of the type this stores.
            let npars = tel.len() as u32 + n_gamma;

            // Change the datatype from an axiom to a datatype with no
            // constructors, so that `constructs` can look it up.
            //
            // This REPLACES an existing `Definition`, so it must carry that
            // definition's modality forward.  Passing `default_modality()`
            // here discards what `check_axiom` computed and makes `@0 data D`
            // usable -- `test/Fail/Erased-data-4.agda` checks clean without
            // this lookup.  Upstream never re-registers, it patches `theDef`.
            let sort = store_data_sort(tc, s);
            let md = tc
                .st
                .def_id(qid)
                .and_then(|did| tc.st.definition(did).map(|d| d.modality.clone()))
                .unwrap_or_else(common::default_modality);
            add_definition(
                tc,
                qid,
                t_persist,
                md,
                Defn::Datatype(Box::new(DatatypeData {
// Set to `true` by `check_positivity` only when the policy says
                    // the check ran; see `DatatypeData::positivity_checked`.
                    positivity_checked: false,
                    n_pars: npars,
                    n_ixs: nof_ixs,
                    clause: None,
                    cons: Box::new([]),
                    sort,
                    mutual: None,
                    abstr: is_abstract(i),
                    path_cons: Box::new([]),
                    transp: None,
                    transp_ix: None,
                    // `uc == NoUniverseCheck`: the audit's footprint for the
                    // two `unless (uc == NoUniverseCheck)` sites below.
                    universe_check_off: uc == UniverseCheck::NoUniverseCheck,
                })),
            );

            // Check the types of the constructors.
            let mut cons: Vec<QNameId> = Vec::with_capacity(cs.len());
            let mut path_cons: Vec<QNameId> = Vec::new();
            for c in cs {
                let (cq, kind) = check_constructor(tc, qid, uc, &gamma, &tel_prime, s, c)?;
                if kind == IsPathCons::PathCons {
                    path_cons.push(cq);
                }
                cons.push(cq);
            }

            // The interval universe does not contain data types; nor do
            // `SizeUniv`, `LockUniv`, `LevelUniv`.
            check_data_sort(tc, qid, s)?;

            if without_k(tc) && uc != UniverseCheck::NoUniverseCheck {
                // `Prop l` is widened to `Type l` first, as upstream does.
                let s_pt = prop_to_type(tc, s);
                check_index_sorts(tc, s_pt, &ix_tel)?;
            }

            Ok((cons, path_cons))
        },
    )?;

    // A higher inductive type is registered.  What it does *not* get is its
    // Kan structure (`defineTranspIx`/`defineTranspFun`/`defineCompData`),
    // and that is safe for the reason the module header gives for every
    // `--cubical-compatible` data type: the only readers of `dataTransp` and
    // `conComp` are the reductions of `primTransp`/`primHComp`/`primComp`,
    // which refuse at every equation that reads them
    // (`primitive::cubical::kan::comp_data`).  What a HIT adds on top is that
    // its constructors are not free -- `consOfHIT` (`Datatypes.hs:71`) --
    // which `path_cons` records and the unifier and the termination checker
    // read.
    let Some(did) = tc.st.def_id(qid) else {
        return crate::monad::base::impossible();
    };
    tc.st
        .patch_defn(did, DefnPatch::DataCons(cons.into_boxed_slice()));
    if !path_cons.is_empty() {
        tc.st
            .patch_defn(did, DefnPatch::DataPathCons(path_cons.into_boxed_slice()));
    }

    // `defineProjections` and `defineCompData` (`Rules/Data.hs:404`, `:627`):
    // the constructors' generated Kan structure.  See `rules::data_comp`.
    crate::rules::data_comp::define_projections(tc, qid)?;
    crate::rules::data_comp::define_comp_data(tc, qid)?;
    // `defineTranspIx` (`Rules/Data.hs:195`): an indexed family's `transpX-D`.
    crate::rules::data_comp::define_transp_ix(tc, qid)?;

    Ok(())
}

/// The sort-of-the-data-type half of `checkDataDef`:
///
/// ```haskell
/// s <- newSortMetaBelowInf
/// catchError_ (addContext ixTel $ equalType s0 $ raise nofIxs $ sort s) $ \err ->
///   if any (`freeIn` s0) [0..nofIxs-1] then typeError $ SortCannotDependOnItsIndex name t0
///   else throwError err
/// reduce s
/// ```
///
/// The meta is created *outside* the index telescope on purpose: that is what
/// makes the equality fail when the sort depends on an index (Agda issue #2290).
fn check_data_target_sort(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
    ix_tel: &Telescope,
    nof_ixs: u32,
    s0: Type,
) -> TCM<SortId> {
    // `newSortMetaBelowInf`: the "below Inf" refinement is not ported, so this
    // is `newSortMeta`.  The difference can only let a sort solve *higher*, and
    // `check_data_sort` admits `Inf` anyway.
    let s = crate::meta_vars::new_sort_meta(tc)?;
    let r = add_context_tele_anon(tc, &ix_tel.entries, |tc| {
        let s_raised = if nof_ixs == 0 {
            s
        } else {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, nof_ixs);
            crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s)
        };
        let rhs = sort_as_type(tc, s_raised);
        crate::conversion::equal_type(tc, s0, rhs)
    });
    if let Err(e) = r {
        let depends = (0..nof_ixs).any(|k| crate::free::free_in(&mut tc.st.terms, k, &s0));
        if depends {
            let q = tc.st.terms.intern_qname(name.clone());
            return type_error(tc, TypeError::SortCannotDependOnItsIndex(q));
        }
        return Err(e);
    }
    Ok(crate::conversion::sorts::reduce_sort(tc, s)?.ignore())
}

/* -------------------------------------------------------------------------- */
/* bindParameters                                                             */
/* -------------------------------------------------------------------------- */

/// `bindParameters npars ps t ret`.
///
/// Hidden parameters may be omitted at the definition site, so the bindings the
/// user wrote are matched against the *signature's* domains rather than counted.
///
/// # Deviation from the Haskell original
///
/// The telescope is accumulated on the way *in* (`acc`) rather than rebuilt on
/// the way out.  `Tele` is a flat `Vec` whose entry `j` is valid under `j`
/// binders, which is exactly the context each domain is already in, so
/// upstream's `ExtendTel a (tel <$ b)` reconstruction is unnecessary.
pub(crate) fn bind_parameters<R>(
    tc: &mut Tc<'_>,
    npars: u32,
    ps: &[a::LamBinding],
    t: Type,
    acc: &mut Telescope,
    k: &mut dyn FnMut(&mut Tc<'_>, &Telescope, Type) -> TCM<R>,
) -> TCM<R> {
    if npars == 0 {
        if let Some(par) = ps.first() {
            // `setCurrentRange par $ typeError $ UnexpectedParameter par`.
            return at_par(tc, par, TypeError::UnexpectedParameter);
        }
        return k(tc, acc, t);
    }

    // The signature's next domain.  `bind_parameters` is only ever called on a
    // type whose leading `Pi`s have already been brought into view.
    let Term::Pi(dom, cod) = tc.st.terms.view(t.term) else {
        // Upstream `__IMPOSSIBLE__` for `npars > 0` with no `Pi` left.
        return generic_error(
            tc,
            "the data type's signature has fewer parameters than its definition",
        );
    };

    let Some((par, rest)) = ps.split_first() else {
        // No more user bindings: only hidden parameters may be omitted.
        let dh = {
            let info = tc.st.terms.dom(dom).info;
            tc.st.terms.arg_info(info).hiding
        };
        if common::visible(&dh) {
            return type_error(tc, TypeError::ExpectedBindingForParameter);
        }
        return bind_parameter(tc, npars, ps, cod.name, None, dom, cod, acc, k);
    };

    let arg = match par {
        a::LamBinding::DomainFull(tb) => match &**tb {
            a::TypedBinding::TBind(_) => {
                // The parameter types come from the data *signature*, so a
                // type signature at the definition site is never expected.
                return at_par(tc, par, TypeError::UnexpectedTypeSignatureForParameter);
            }
            // Upstream `__IMPOSSIBLE__`.
            a::TypedBinding::TLet(_) => return crate::monad::base::impossible(),
        },
        a::LamBinding::DomainFree(f) => &f.binder,
    };

    if !common::noinline_eq_modality(&arg.info.modality, &common::default_modality()) {
        return at_par(tc, par, TypeError::UnexpectedModalityAnnotationInParameter);
    }

    // `insertImplicit arg (telToList tel)`, specialised to the single domain we
    // are looking at.  `Agda.TypeChecking.Implicit` is not ported; the four
    // outcomes are spelled out.
    //
    // ```haskell
    // insertImplicit a doms = insertImplicit' a $
    //   for doms $ \ dom -> dom $> bareNameWithDefault "_" dom
    // insertImplicit' a ts
    //   | visible a = ImpInsert $! takeWhile' notVisible $ map' void ts
    //   | Just x <- bareNameOf a = maybe (NoSuchName x) ImpInsert $
    //       takeHiddenUntil (\ t -> x == unDom t && sameHiding a t) ts
    //   | otherwise = maybe BadImplicits ImpInsert $
    //       takeHiddenUntil (sameHiding a) ts
    // ```
    // (`TypeChecking/Implicit.hs:216-260`).  An `ImpInsert` with a non-empty
    // prefix skips this domain (`continue ps0 =<< freshName_`); with an empty
    // one (`NoInsertNeeded`) the binding takes it.  The domain's label is
    // `bareNameWithDefault "_" dom`, i.e. [`super::application::dom_label`]:
    // the written label, else the `Pi`'s own name (`forceName`), which is what
    // makes `data D {A B : Set}` then `data D {B = c}` legal
    // (Succeed/Issue1886).
    let dh = {
        let d = *tc.st.terms.dom(dom);
        tc.st.terms.arg_info(d.info).hiding
    };
    let ah = arg.info.hiding;
    let named = if common::visible(&ah) {
        // `visible a`: a name on a visible binding is not consulted.
        None
    } else {
        arg.thing.name.as_ref().map(|n| n.thing.thing)
    };
    let label = super::application::dom_label(tc, dom, cod.name);
    // Does `takeHiddenUntil p` succeed with an *empty* prefix (this domain)?
    let here = match named {
        _ if common::visible(&ah) => common::visible(&dh),
        Some(want) => label == want && common::same_hiding(&ah, &dh),
        None => common::same_hiding(&ah, &dh),
    };
    if here {
        let bn = arg.thing.thing.name.un_bind();
        let (x, xid) = (agda_utils::intern(&bn.to_arg_name()), bn.id);
        return bind_parameter(tc, npars, rest, x, Some(xid), dom, cod, acc, k);
    }
    // A non-empty prefix: only through hidden domains, and (for a hidden
    // binding) only if the predicate holds further along before the first
    // visible domain.  Looking *ahead* is the difference between
    // `NoSuchName`/`BadImplicits` and a skip: without it, `data D {A : Set}`
    // followed by `data D {B = B}` skipped `{A}`, ran out of parameters and
    // reported `UnexpectedParameter`, where `agda` reports `NoParameterOfName`
    // (`test/Fail/NoParameterOfName`).
    let skip = common::not_visible(&dh)
        && (common::visible(&ah)
            || take_hidden_until(tc, npars, t, |l, h| match named {
                Some(want) => l == want && common::same_hiding(&ah, h),
                None => common::same_hiding(&ah, h),
            }));
    if skip {
        return bind_parameter(tc, npars, ps, cod.name, None, dom, cod, acc, k);
    }
    match named {
        // `NoSuchName x`; `want` is already an `ArgName`, which is a `Symbol`.
        Some(want) => at_par(tc, par, TypeError::NoParameterOfName(want)),
        // `BadImplicits`: e.g. `{x}` against a visible domain.
        None => at_par(tc, par, TypeError::UnexpectedParameter),
    }
}

/// `setCurrentRange par $ typeError err`: `bindParameters` reports a bad
/// binding at the binding.
fn at_par<R>(tc: &mut Tc<'_>, par: &a::LamBinding, err: TypeError) -> TCM<R> {
    let r = agda_syntax::position::HasRange::range(par);
    tc.trace_range(crate::monad::base::CallRange::of(r), |tc| type_error(tc, err))
}

/// `takeHiddenUntil p`, as a predicate (`Implicit.hs:254-260`): does `p`
/// hold of one of the next `npars` domains of `t` before the first *visible*
/// one?  Upstream breaks the telescope at the first domain that satisfies
/// `p` or is visible, and fails when that break point is the end of the list
/// or a visible domain.  `p` sees the domain's label
/// (`bareNameWithDefault "_"`) and hiding.
///
/// The scan reads `Abs::body` directly rather than `term::body_of`, because it
/// looks only at hiding and at names, neither of which a substitution moves.
fn take_hidden_until(
    tc: &Tc<'_>,
    npars: u32,
    mut t: Type,
    p: impl Fn(agda_utils::Symbol, &common::Hiding) -> bool,
) -> bool {
    for _ in 0..npars {
        let Term::Pi(dom, cod) = tc.st.terms.term(t.term) else {
            return false;
        };
        let d = *tc.st.terms.dom(dom);
        let info = tc.st.terms.arg_info(d.info);
        let label = super::application::dom_label(tc, dom, cod.name);
        if common::visible(&info.hiding) {
            return false;
        }
        if p(label, &info.hiding) {
            return true;
        }
        t = cod.body;
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn bind_parameter<R>(
    tc: &mut Tc<'_>,
    npars: u32,
    ps: &[a::LamBinding],
    x: Symbol,
    // `None` for a parameter the user omitted at the definition site: upstream
    // invents the name with `freshName_`, so nothing can resolve to it, but it
    // still occupies a de Bruijn slot.
    xid: Option<a::name::NameId>,
    dom: DomId,
    cod: Abs<Type>,
    acc: &mut Telescope,
    k: &mut dyn FnMut(&mut Tc<'_>, &Telescope, Type) -> TCM<R>,
) -> TCM<R> {
    acc.extend(x, dom);
    let body = term::body_of(tc, cod);
    add_context_var(tc, xid, CxEntry { name: x, dom }, |tc| {
        bind_parameters(tc, npars - 1, ps, body, acc, k)
    })
}

/// `getGeneralizedParameters` (`Rules/Data.hs:1651`).
///
/// ```haskell
/// getGeneralizedParameters gpars name | Set.null gpars = return []
/// getGeneralizedParameters gpars name = do
///   let inscope x = x <$ guard (Set.member x gpars)
///   map' (>>= inscope) . defGeneralizedParams <$> (instantiateDef =<< getConstInfo name)
/// ```
///
/// `defGeneralizedParams` is [`crate::monad::state::SideTables::gen_param_names`]
/// here.  A definition that binds generalised names (`gpars` non-empty) for a
/// signature with no recorded generalised parameters is refused rather than
/// read as "none": binding names to the wrong parameter slots would check
/// constructors against the wrong variables.
pub(crate) fn get_generalized_parameters(
    tc: &mut Tc<'_>,
    gpars: &std::collections::BTreeSet<a::name::Name>,
    name: QNameId,
) -> TCM<Vec<Option<a::name::NameId>>> {
    if gpars.is_empty() {
        return Ok(Vec::new());
    }
    let ids: std::collections::BTreeSet<a::name::NameId> = gpars.iter().map(|n| n.id).collect();
    let Some(ps) = tc.st.side.gen_param_names.get(&name) else {
        return Err(TCErr::NotImplemented(
            "generalised parameters bound at a definition whose signature recorded \
             none (Rules/Data.hs getGeneralizedParameters)",
        ));
    };
    Ok(ps.iter().map(|n| n.filter(|id| ids.contains(id))).collect())
}

/// `bindGeneralizedParameters` (`Rules/Data.hs:1660`), fused with the
/// `bindParameters (npars - length parNames) ps t0` that always follows it.
///
/// ```haskell
/// bindGeneralizedParameters (name : names) t ret =
///   case unEl t of
///     Pi a b -> ext $ bindGeneralizedParameters names (unAbs b) $ \ tel t -> ret (ExtendTel a (tel <$ b)) t
///       where ext | Just x <- name = addContext (x, a)
///                 | otherwise      = addContext (absName b, a)
///     _      -> __IMPOSSIBLE__
/// ```
///
/// Each generalised parameter is bound under the local name the scope checker
/// gave it, so a constructor that mentions the `variable` refers to the
/// parameter (`bindGeneralizablesIfInserted`).
pub(crate) fn bind_generalized_parameters<R>(
    tc: &mut Tc<'_>,
    names: &[Option<a::name::NameId>],
    npars: u32,
    ps: &[a::LamBinding],
    t: Type,
    acc: &mut Telescope,
    k: &mut dyn FnMut(&mut Tc<'_>, &Telescope, Type) -> TCM<R>,
) -> TCM<R> {
    let Some((n, rest)) = names.split_first() else {
        return bind_parameters(tc, npars, ps, t, acc, k);
    };
    if npars == 0 {
        return crate::monad::base::impossible();
    }
    let Term::Pi(dom, cod) = tc.st.terms.view(t.term) else {
        return crate::monad::base::impossible();
    };
    let x = cod.name;
    acc.extend(x, dom);
    let body = term::body_of(tc, cod);
    add_context_var(tc, *n, CxEntry { name: x, dom }, |tc| {
        bind_generalized_parameters(tc, rest, npars - 1, ps, body, acc, k)
    })
}

/* -------------------------------------------------------------------------- */
/* checkDataSort, forceSort                                                   */
/* -------------------------------------------------------------------------- */

/// `checkDataSort`: does the target universe admit data type definitions?
///
/// ```haskell
/// checkDataSort name s = setCurrentRange name $ do
///   ifBlocked s postpone {-else-} $ \ _ (s :: Sort) -> do …
///   where
///     postpone b s = addConstraint b $ CheckDataSort name s
/// ```
///
/// (`Rules/Data.hs:211`.)  A blocked sort files a
/// [`CheckDataSort`](crate::monad::state::Constraint::CheckDataSort)
/// constraint, which re-runs this check when the blocker fires; it used to be
/// a bare pattern violation, which escaped the declaration (`Succeed/Issue2289`,
/// `record ⊤ : _` in a `mutual` block whose sort meta a later member solves).
/// An unsolved one stays a constraint, and the end-of-file check refuses it.
pub fn check_data_sort(tc: &mut Tc<'_>, name: QNameId, s: SortId) -> TCM<()> {
    let b = crate::conversion::sorts::reduce_sort(tc, s)?;
    let blocker = b.blocker();
    let s = b.ignore();
    // `ifBlocked s postpone`: `ifBlocked` treats an unsolved `MetaS` as
    // blocked on that meta, whatever `reduceB` reported.
    let blocker = match tc.st.terms.view_sort(s) {
        Sort::MetaS(m, _) if blocker.is_never() => Blocker::UnblockOnMeta(m),
        _ => blocker,
    };
    if !blocker.is_never() {
        return crate::constraints::add_check_data_sort(tc, blocker, name, s);
    }
    // `SortDoesNotAdmitDataDefinitions QName Sort`.  The offending sort is
    // dropped from the payload, not the check: see the note on [`TypeError`].
    let no = |tc: &mut Tc<'_>| -> TCM<()> {
        type_error(tc, TypeError::SortDoesNotAdmitDataDefinitions(name))
    };
    match tc.st.terms.view_sort(s) {
        Sort::Univ(..) | Sort::Inf(..) | Sort::DefS(..) => Ok(()),
        Sort::SizeUniv | Sort::LockUniv | Sort::LevelUniv | Sort::IntervalUniv => no(tc),
        // `MetaS _ _ -> __IMPOSSIBLE__`: a meta sort is blocked, handled above.
        Sort::MetaS(..) => crate::monad::base::impossible(),
        // `PiSort`/`FunSort`/`UnivSort`/`DummyS` are `__IMPOSSIBLE__` upstream
        // because the sort has been reduced; report rather than panic.
        _ => Err(TCErr::NotImplemented(
            "a data or record type whose sort does not reduce to a universe",
        )),
    }
}

/// `forceSort`: make a type into a sort, inventing one if necessary.
pub fn force_sort(tc: &mut Tc<'_>, t: Type) -> TCM<SortId> {
    let v = crate::reduce::reduce(tc, t.term)?;
    if let Term::Sort(s) = tc.st.terms.view(v) {
        return Ok(s);
    }
    let s = crate::meta_vars::new_sort_meta(tc)?;
    let rhs = sort_as_type(tc, s);
    crate::conversion::equal_type(
        tc,
        Type {
            sort: t.sort,
            term: v,
        },
        rhs,
    )?;
    Ok(s)
}

/* -------------------------------------------------------------------------- */
/* checkConstructor                                                           */
/* -------------------------------------------------------------------------- */

/// `checkConstructor d uc tel nofIxs s con`.
///
/// Returns the constructor's interned name and whether it is a path
/// constructor.
pub fn check_constructor(
    tc: &mut Tc<'_>,
    d: QNameId,
    uc: UniverseCheck,
    gamma: &Telescope,
    tel: &Telescope,
    s: SortId,
    con: &a::Constructor,
) -> TCM<(QNameId, IsPathCons)> {
    match con {
        // `checkConstructor … (A.ScopedDecl scope (con :| [])) = do setScope
        // scope; checkConstructor … con` (`Rules/Data.hs:260`).
        a::Declaration::ScopedDecl(sd) if sd.decls.len() == 1 => {
            crate::rules::term::set_scope(tc, &sd.scope);
            let inner = sd.decls.clone().into_vec();
            check_constructor(tc, d, uc, gamma, tel, s, &inner[0])
        }
        a::Declaration::Axiom(ax) => {
            let cq = tc.st.terms.intern_qname(ax.name.clone());
            // `getRange (CheckConstructor _ _ _ c) = getRange c` (`Monad/Base.hs:4116`).
            let cr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(con));
            if let Some(rs) = tc.st.printing.constructor_ranges.as_mut() {
                rs.insert(cq, agda_syntax::position::HasRange::range(con));
            }
            crate::rules::term::hl_call_at(tc, || agda_syntax::position::HasRange::range(con), |tc| {
                tc.trace_call_ranged(Call::CheckConstructor(cq), cr, |tc| {
                    check_constructor_go(tc, d, cq, uc, gamma, tel, s, ax)
                })
            })
        }
        // Upstream `__IMPOSSIBLE__`: constructors are axioms.
        _ => Err(TCErr::NotImplemented(
            "a data constructor that is not a plain type signature",
        )),
    }
}

/// `verbalize :: Relevance -> String` (`TypeChecking/Errors.hs:2259`).
///
/// ```haskell
/// verbalize = \case
///     Relevant        {} -> "relevant"
///     Irrelevant      {} -> "irrelevant"
///     ShapeIrrelevant {} -> "shape-irrelevant"
/// ```
fn verbalize_relevance(r: &agda_syntax::common::Relevance) -> &'static str {
    use agda_syntax::common::Relevance as R;
    match r {
        R::Relevant(_) => "relevant",
        R::Irrelevant(_) => "irrelevant",
        R::ShapeIrrelevant(_) => "shape-irrelevant",
    }
}

fn check_constructor_go(
    tc: &mut Tc<'_>,
    d: QNameId,
    cq: QNameId,
    uc: UniverseCheck,
    gamma: &Telescope,
    tel: &Telescope,
    s: SortId,
    ax: &a::decl::Axiom,
) -> TCM<(QNameId, IsPathCons)> {
    // `unless (isRelevant ai) __IMPOSSIBLE__`.
    //
    // Upstream can assert this because `ConcreteToAbstract` has already
    // *repaired* an irrelevant constructor, emitting the `FixingRelevance`
    // warning (`test/Succeed/IrrelevantConstructor.agda` is exactly that, and
    // `agda` 2.9.0 accepts it).  The port's `scope_check_*` does not repair,
    // so the repair happens here: warn, and carry on as if the annotation had
    // been `relevant`.  Only the *relevance* is ignored: `Definition::modality` now
    // carries the constructor's quantity and cohesion through, so an `@0`
    // constructor is still visible as erased downstream.
    if !common::usable_relevance(&ax.arg_info.modality.relevance) {
        let range = tc.env.cold.range;
        // `prettyWarning (FixingRelevance s r r')`
        // (`TypeChecking/Pretty/Warning.hs:248`):
        //
        //     fsep $ concat
        //       [ pwords "Replacing illegal relevance", [ p r ]
        //       , ["of", text s], [ "by", p r' ] ]
        //       where p r = text $ "`" ++ verbalize r ++ "'"
        //
        // `s` is the *kind* of thing, not its name — upstream passes
        // "constructor" here and never prints `cq`.  `verbalize` is
        // `Errors.hs:2259`.
        tc.st.warn(TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            context: None,
            name: "FixingRelevance",
            range,
            message: format!(
                "Replacing illegal relevance `{}' of constructor by `relevant'",
                verbalize_relevance(&ax.arg_info.modality.relevance)
            )
            .into(),
        });
    }

    // `checkConstructorType e d`.
    let (t, is_path_cons) = check_constructor_type(tc, d, &ax.ty)?;

    // "compute which constructor arguments are forced (only point
    // constructors)":
    //
    //     forcedArgs <- if isPathCons == PointCons
    //                   then computeForcingAnnotations c t
    //                   else return []
    let forced_args: Vec<IsForced> = if is_path_cons == IsPathCons::PointCons {
        crate::forcing::compute_forcing_annotations(tc, t)?
    } else {
        Vec::new()
    };

    // `arity <- applyQuantityToJudgement ai $ fitsIn IsData c uc forcedArgs t s`.
    let q = ax.arg_info.modality.quantity.clone();
    let arity = crate::rules::modality::apply_quantity_to_judgement(tc, &q, |tc| {
        fits_in(tc, DataOrRecord::IsData, cq, uc, &forced_args, t, s)
    })?;

    // `escapeContext (size tel) $ addConstant' c ai (telePi tel t) …`: put the
    // data type's parameters back on, and then the module's, which
    // `addConstant`'s `abstract (fmap hideOrKeepInstance tel)` adds *hidden*.
    // See [`hide_or_keep_instance_tele`] for why they are hidden here and
    // visible on the data type itself.
    let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, tel, t);
    let full = if gamma.is_empty() {
        full
    } else {
        let g = hide_or_keep_instance_tele(tc, gamma);
        crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &g, full)
    };
    let full = tc.st.terms.promote_ty(full);

    let src_con = tc.st.terms.intern_con_head(ConHead {
        name: cq,
        data_record: DataOrRecord::IsData,
        inductive: Induction::Inductive,
        fields: Box::new([]),
    });

    add_definition(
        tc,
        cq,
        full,
        // The repair described above: relevance is forced to `relevant`, but the
        // *quantity* is kept, so an `@0` constructor stays erased and
        // `usableMod` can see it.  `Definition` gained `modality` after this
        // file was written; before that the quantity was dropped here, which
        // is what made an erased constructor look usable to `usableMod`.
        // Whether that closes `Fail/Issue5920a` and `Issue5920b` is NOT
        // confirmed: both still exit 86 through the binary, because `decl`
        // does not route a `data` definition here yet.  Recheck then.
        common::Modality {
            relevance: common::Relevance::Relevant(Default::default()),
            ..ax.arg_info.modality.clone()
        },
        Defn::Constructor(Box::new(ConstructorData {
inline: false,
            // `conPars = size tel`, plus the `size Γ` that `addConstant`'s
            // `abstract tel` adds (`Substitute.hs`: `Constructor{ conPars = np
            // } -> d { conPars = np + size tel }`).  This is what
            // `inferHead`'s `applyE u . drop n` drops, so a count that missed
            // Γ would leave the module parameters in the constructor's spine.
            n_pars: tel.len() as u32 + gamma.len() as u32,
            arity,
            src_con,
            data_name: d,
            // `conAbstr = Info.defAbstract i` (`Rules/Data.hs:338`), the
            // constructor's own `DefInfo`: a constructor of an `abstract`
            // data type is abstract, and `isAccessibleDef` hides it outside
            // the data type's module (`Fail/Issue3744`).
            abstr: is_abstract(&ax.info),
            inductive: Induction::Inductive,
            comp: None,
            proj: None,
            // `conForced = forcedArgs`, padded to the arity so that every
            // reader that indexes by argument position sees `NotForced` past
            // the end, which is `nextIsForced`'s default.
            forced: {
                let mut f = forced_args.clone();
                f.resize(arity as usize, IsForced::NotForced);
                f.into_boxed_slice()
            },
            erased: None,
            erasure: false,
        })),
    );

    // ```haskell
    // -- Add the constructor to the instance table, if needed
    // case Info.defInstance i of
    //   InstanceDef kwr -> setCurrentRange c $ do
    //     addTypedInstance kwr c t
    //   NotInstanceDef -> pure ()
    // ```
    // (`Rules/Data.hs:348-358`).  `t` is the constructor type *without* the
    // parameters, in the parameter context we are still in, as upstream
    // passes it.  (The closed `full` happens to give the same head — its
    // parameters are hidden — but measured, not assumed: a mutant passing
    // `full` still passes `AccDataConInstParam`, so that row is not a guard
    // for this choice.)  A missing constructor candidate is not the safe
    // direction either: it can leave a competing instance unique where
    // upstream reports ambiguity (`scripts/instance-oracle.sh`'s
    // `RejConInstAmbig`).  The access is irrelevant here, as in
    // `rules::record`'s constructor arm.
    if ax.info.is_instance != common::IsInstance::NotInstanceDef {
        let Some(did) = tc.st.def_id(cq) else {
            return crate::monad::base::impossible();
        };
        // `setCurrentRange c`: the constructor name's range.
        let con_range = agda_syntax::position::HasRange::range(tc.st.terms.qname(cq));
        let range = tc.st.side.intern_range(con_range);
        crate::instance_arguments::add_typed_instance(
            tc,
            cq,
            did,
            t,
            &common::Access::PublicAccess,
            range,
        )?;
    }

    Ok((cq, is_path_cons))
}

/// `consOfHIT c` (`Datatypes.hs:71`): is `c` a constructor of a higher
/// inductive type?
///
/// ```haskell
/// consOfHIT c = do
///   d <- theDef <$> getConstInfo c
///   case d of
///     Constructor{ conPathCons = PathCons } -> return True
///     Constructor{ conPathCons = PointCons, conData = d } ->
///       theDef <$> getConstInfo d >>= \case
///         Datatype{ dataHIT = hit } -> return $ toBool hit
///         _ -> return False
///     _ -> __IMPOSSIBLE__
/// ```
///
/// Both arms read the data type here: `dataHIT` is "has a path
/// constructor", which is [`DatatypeData::path_cons`] being non-empty, and a
/// path constructor's data type is a HIT by definition.  A name this port has
/// no constructor definition for answers `false`, as upstream's `return
/// False` arms do.
pub fn cons_of_hit(tc: &Tc<'_>, c: QNameId) -> bool {
    let Some(Defn::Constructor(cd)) = tc
        .st
        .def_id(c)
        .and_then(|i| tc.st.definition(i))
        .map(|d| &d.the_def)
    else {
        return false;
    };
    matches!(
        tc.st.def_id(cd.data_name).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def),
        Some(Defn::Datatype(dd)) if !dd.path_cons.is_empty()
    )
}

/// `dataHIT`: does the data type `d` have a path constructor?
pub fn cons_of_hit_data(tc: &Tc<'_>, d: QNameId) -> bool {
    matches!(
        tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| &x.the_def),
        Some(Defn::Datatype(dd)) if !dd.path_cons.is_empty()
    )
}

/// `checkConstructorType e d`, from `checkConstructor`'s `where` clause.
///
/// ```haskell
/// checkConstructorType e d = do
///   let check k e = do
///         t <- workOnTypes $ isType_ e
///         n <- getContextSize
///         isPathCons <- constructs (n - k) k t d
///         return (t, isPathCons)
///   case e of
///     A.Generalized s e -> do
///       (_, t, isPathCons) <- generalizeType' (Set1.toSet s) (check 1 e)
///       return (t, isPathCons)
///     _ -> check 0 e
/// ```
///
/// The `k` is the whole reason this is not just `isType_`: inside
/// `generalizeType'` the context carries one extra binder — the `genTel` record
/// variable — so `constructs` has to be told that one of the context's
/// variables is *not* a parameter of the data type.  Getting that off by one
/// would make the last parameter look like an index.
fn check_constructor_type(tc: &mut Tc<'_>, d: QNameId, e: &a::Expr) -> TCM<(Type, IsPathCons)> {
    fn check(tc: &mut Tc<'_>, d: QNameId, k: u32, e: &a::Expr) -> TCM<(Type, IsPathCons)> {
        let t = crate::rules::modality::work_on_types(tc, |tc| term::is_type_(tc, e))?;
        let n = tc.env.context.len();
        if n < k {
            return crate::monad::base::impossible();
        }
        let is_path = constructs(tc, n - k, k, t, d)?;
        Ok((t, is_path))
    }
    match term::scoped_expr(e) {
        a::Expr::Generalized(g) => {
            let names = crate::rules::decl::generalizable_names(tc, g.names.iter());
            let body = g.body.clone();
            let (_, t, is_path) = crate::generalize::generalize_type_(tc, &names, move |tc| {
                check(tc, d, 1, &body)
            })?;
            Ok((t, is_path))
        }
        e => check(tc, d, 0, e),
    }
}

/* -------------------------------------------------------------------------- */
/* constructs                                                                 */
/* -------------------------------------------------------------------------- */

/// `constructs nofPars nofExtraVars t q`: does `t` end in an application of the
/// data type `q` to its parameters?
///
/// # Deviation from the Haskell original
///
/// The `MetaV` arm — where the target is still a meta and upstream builds
/// `q pars ?ixs` and unifies — is ported for a non-indexed data type only: an
/// indexed one needs `newArgsMeta`, and its constructor is refused.
pub fn constructs(
    tc: &mut Tc<'_>,
    nof_pars: u32,
    nof_extra_vars: u32,
    t: Type,
    q: QNameId,
) -> TCM<IsPathCons> {
    constr_t(tc, nof_pars, nof_extra_vars, t, q)
}

fn constr_t(tc: &mut Tc<'_>, nof_pars: u32, n: u32, t: Type, q: QNameId) -> TCM<IsPathCons> {
    crate::conversion::deeper(tc, "constructs", |tc| {
        let v = crate::reduce::reduce(tc, t.term)?;
        match tc.st.terms.view(v) {
            Term::Pi(dom, cod) => {
                // `Pi _ (NoAbs _ b) -> constrT n b`: a `NoAbs` body already
                // lives in the *outer* context, so it is neither raised (as
                // `term::body_of` would) nor counted as a proper argument.
                if cod.is_no_abs() {
                    return constr_t(tc, nof_pars, n, cod.body, q);
                }
                let body = cod.body;
                add_context_var(
                    tc,
                    None,
                    CxEntry {
                        name: cod.name,
                        dom,
                    },
                    |tc| constr_t(tc, nof_pars, n + 1, body, q),
                )
            }
            // ```haskell
            // _ | Left ((a,b),_) <- pathV t -> do
            //       _ <- case b of
            //              NoAbs _ b -> constrT n b
            //              b         -> underAbstraction a b $ constrT (n + 1)
            //       return PathCons
            // ```
            //
            // (`Rules/Data.hs:1857`).  A path constructor's type ends in a
            // path whose line is the data type: `loop : base ≡ base` reads as
            // `(i : I) → S¹`.  `pathViewAsPi'whnf` always builds an `Abs`, so
            // the `NoAbs` arm does not arise here.  The `Def` arm below must
            // come after this one: `PathP` *is* a `Def`.
            Term::Def(..)
                if crate::monad::builtin::path_view(
                    tc,
                    Type {
                        sort: t.sort,
                        term: v,
                    },
                )
                .is_path_type() =>
            {
                let crate::monad::builtin::PathView::PathType {
                    sort, ty: (_, line), ..
                } = crate::monad::builtin::path_view(
                    tc,
                    Type {
                        sort: t.sort,
                        term: v,
                    },
                )
                else {
                    return crate::monad::base::impossible();
                };
                let name = match tc.st.terms.view(line) {
                    Term::Lam(_, b) => b.name,
                    _ => agda_utils::intern("i"),
                };
                let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
                let dom = term::mk_dom(tc, &common::default_arg_info(), interval);
                let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                let line1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, line);
                let sort1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
                let info = tc.st.terms.intern_arg_info(common::default_arg_info());
                let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                let body = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    line1,
                    &[Elim::Apply(info, v0)],
                );
                let b = Type {
                    sort: sort1,
                    term: body,
                };
                add_context_var(tc, None, CxEntry { name, dom }, |tc| {
                    constr_t(tc, nof_pars, n + 1, b, q)
                })?;
                Ok(IsPathCons::PathCons)
            }
            Term::Def(f, _) if f == q => {
                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let Some(vs) = crate::conversion::all_apply_elims(&es) else {
                    return generic_error(
                        tc,
                        "the constructor's target is the data type eliminated by a projection",
                    );
                };
                let npars = (nof_pars as usize).min(vs.len());
                check_params(tc, n, &vs[..npars])?;
                Ok(IsPathCons::PointCons)
            }
            // ```haskell
            // MetaV{} -> do
            //   def <- getConstInfo q
            //   let td = defType def
            //   TelV tel core <- telView td
            //   let us = zipWith' (\ arg x -> var x <$ arg ) (telToArgs tel) $
            //              take' nofPars $ downFrom (nofPars + n)
            //   xs <- newArgsMeta =<< piApplyM td us
            //   let t' = El (raise n $ dataSort $ theDef def) $ Def q $ map' Apply $ us ++! xs
            //   ifM (tryConversion $ equalType t t')
            //       (constrT n t')
            //       (typeError $ ShouldEndInApplicationOfTheDatatype t)
            // ```
            //
            // (`Rules/Data.hs:1868`).  Only the **non-indexed** case: `xs`
            // is then empty and `newArgsMeta` is not needed.  It is what
            // `squash : ∀ a b → a ≡ b` reaches, whose `_≡_ {A = _}` leaves
            // the line's body a meta for the data type to solve.  An indexed
            // family still refuses.
            Term::MetaV(..) => {
                let Some((dsort, n_ixs)) = tc
                    .st
                    .def_id(q)
                    .and_then(|i| tc.st.definition(i))
                    .and_then(|d| match &d.the_def {
                        Defn::Datatype(dd) => Some((dd.sort.get(), dd.n_ixs)),
                        _ => None,
                    })
                else {
                    return crate::monad::base::impossible();
                };
                if n_ixs != 0 {
                    return Err(TCErr::NotImplemented(
                        "a constructor of an indexed family whose target type is an unsolved \
                         metavariable (Rules/Data.hs constructs' newArgsMeta)",
                    ));
                }
                let Some(dty) = tc.st.def_id(q).and_then(|i| tc.st.definition(i)).map(|d| d.ty.get())
                else {
                    return crate::monad::base::impossible();
                };
                let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, dty);
                if (tel.entries.len() as u32) < nof_pars {
                    return Err(TCErr::NotImplemented(
                        "a constructor target meta at a data type whose telescope is shorter \
                         than its parameters",
                    ));
                }
                let mut us: Vec<Elim> = Vec::with_capacity(nof_pars as usize);
                for k in 0..nof_pars {
                    let info = tc.st.terms.dom(tel.entries[k as usize].dom).info;
                    let x = nof_pars + n - 1 - k;
                    let v = tc.st.terms.var(Tier::Scratch, x, &[]);
                    us.push(Elim::Apply(info, v));
                }
                let Term::Sort(s) = tc.st.terms.view(dsort.term) else {
                    return crate::monad::base::impossible();
                };
                let rho = crate::substitute::raise_s(&mut tc.st.terms, n);
                let s_n = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s);
                let t2 = Type {
                    sort: s_n,
                    term: tc.st.terms.def(Tier::Scratch, q, &us),
                };
                let ok = crate::conversion::try_conversion(tc, |tc| {
                    crate::conversion::equal_type(tc, t, t2)
                })?;
                if ok {
                    constr_t(tc, nof_pars, n, t2, q)
                } else {
                    // `(typeError $ ShouldEndInApplicationOfTheDatatype t)`
                    // (`Rules/Data.hs:1885`).
                    type_error(tc, TypeError::ShouldEndInApplicationOfTheDatatype)
                }
            }
            // `_ -> typeError $ ShouldEndInApplicationOfTheDatatype t`
            // (`Rules/Data.hs:1886`).
            _ => type_error(tc, TypeError::ShouldEndInApplicationOfTheDatatype),
        }
    })
}

/// `checkParams n vs`: the constructor's parameter arguments must be exactly
/// the parameter variables, in order.
fn check_params(
    tc: &mut Tc<'_>,
    n: u32,
    vs: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let nvs = vs.len() as u32;
    // `ps = reverse $ take nvs [n..]`
    for (k, (info, v)) in vs.iter().enumerate() {
        if common::is_irrelevant(&tc.st.terms.arg_info(*info).modality) {
            continue;
        }
        let i = n + nvs - 1 - k as u32;
        let Some(ty) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
            return generic_error(
                tc,
                "the constructor applies its data type to more arguments than it has parameters",
            );
        };
        let var = tc.st.terms.var(Tier::Scratch, i, &[]);
        crate::conversion::equal_term(tc, ty, *v, var)?;
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* fitsIn                                                                     */
/* -------------------------------------------------------------------------- */

/// `fitsIn dataOrRecord con uc forceds conT s`: do the constructor's arguments
/// fit inside the sort of the data/record type?  Returns the arity.
///
/// # Deviation from the Haskell original
///
/// * The `--polarity` `checkInternal` re-check of every argument type is
///   omitted: `CheckInternal.hs` is not ported and the option is off by
///   default.
/// * `pathViewAsPi` is ported only as far as `fits_in_go` needs it: a path
///   layer is peeled as an interval argument whose sort is not checked.
/// * `fitSort` upstream catches the failure and turns it into a
///   `ConstructorDoesNotFitInData` warning that `errorWarnings` promotes.  Here
///   it is an error directly, which is the same verdict by a shorter route —
///   and, since [`fit_sort`] does the renaming, under the same name.
pub fn fits_in(
    tc: &mut Tc<'_>,
    data_or_record: DataOrRecord<()>,
    con: QNameId,
    uc: UniverseCheck,
    forceds: &[IsForced],
    con_t: Type,
    s: SortId,
) -> TCM<u32> {
    if without_k(tc) {
        // `q <- viewTC eQuantityZeroHardCompile
        //  applyPolarityToContext (withStandardLock UnusedPolarity) $
        //    usableAtModality' (Just s) ConstructorType (setQuantity q unitModality) (unEl conT)`
        //
        // `eQuantityZeroHardCompile` is `zeroQuantity` in hard compile-time
        // mode and `eQuantity` otherwise.  Hard compile-time mode is entered
        // exactly when the constructor is erased, and the caller has already
        // run `applyQuantityToJudgement` with the constructor's own quantity,
        // so `eQuantity` here already holds the value upstream would compute.
        let mut m = common::unit_modality();
        m.quantity = tc.env.cold.modality.quantity.clone();
        usable_at_modality(tc, con, Some(s), &m, con_t.term)?;
    }
    // To allow propositional squash in *data* constructors, `Prop ℓ` becomes
    // `Set ℓ` for the purpose of the sort check.  This would be invalid for a
    // record constructor, which can unsquash by projecting.
    let s_target = if data_or_record == DataOrRecord::IsData {
        prop_to_type(tc, s)
    } else {
        s
    };
    let is_record = data_or_record != DataOrRecord::IsData;
    fits_in_go(tc, con, uc, forceds, con_t, s, s_target, is_record)
}

/// `fitsIn' li forceds t s0 s`: `s0` the data or record type's own sort,
/// `s` the one the arguments are checked against (`propToType`d for data).
#[allow(clippy::too_many_arguments)]
fn fits_in_go(
    tc: &mut Tc<'_>,
    con: QNameId,
    uc: UniverseCheck,
    forceds: &[IsForced],
    t: Type,
    s0: SortId,
    s: SortId,
    is_record: bool,
) -> TCM<u32> {
    crate::conversion::deeper(tc, "fitsIn", |tc| {
        let v = crate::reduce::reduce(tc, t.term)?;
        // `vt <- pathViewAsPi t`: a path layer is a `(i : I) →` whose domain
        // is *not* sort-checked (`unless (isPath || …)`), and still counts
        // towards the arity (`Rules/Data.hs:1777`).
        if !matches!(tc.st.terms.view(v), Term::Pi(..)) {
            if let crate::monad::builtin::PathView::PathType {
                sort: psort,
                ty: (_, line),
                ..
            } = crate::monad::builtin::path_view(
                tc,
                Type {
                    sort: t.sort,
                    term: v,
                },
            ) {
                let forceds2 = forceds.split_first().map_or(&[] as &[IsForced], |(_, r)| r);
                let name = match tc.st.terms.view(line) {
                    Term::Lam(_, b) => b.name,
                    _ => agda_utils::intern("i"),
                };
                let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
                let dom = term::mk_dom(tc, &common::default_arg_info(), interval);
                let n = add_context_var(tc, None, CxEntry { name, dom }, |tc| {
                    let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                    let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s);
                    let s01 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s0);
                    let line1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, line);
                    let ps1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, psort);
                    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
                    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                    let body = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        line1,
                        &[Elim::Apply(info, v0)],
                    );
                    fits_in_go(tc, con, uc, forceds2, Type { sort: ps1, term: body }, s01, s1, is_record)
                })?;
                return Ok(n + 1);
            }
        }
        let Term::Pi(dom, cod) = tc.st.terms.view(v) else {
            // No `CheckConArgFitsIn` frame here: the warning's body is not
            // rendered (`None`).
            fit_sort(tc, con, t.sort, s, None)?;
            return Ok(0);
        };
        let (forced, forceds2) = match forceds.split_first() {
            Some((f, r)) => (*f, r),
            None => (IsForced::NotForced, &[] as &[IsForced]),
        };
        // `unless (isf && li) $ … fitSort sa s0 s` (`Rules/Data.hs:1811`):
        // a forced argument skips the sort check only when large indices are
        // allowed (`li <- optLargeIndices`).  `--large-indices` does not
        // reach this crate — it is off by default and the driver refuses it
        // when set — so `li` is `False` here and every argument is checked,
        // forced or not.  Skipping on `forced` alone (as this did while
        // `forced` was always `NotForced`) would accept
        // `data D : Set → Set where c : (A : Set) → D A`, whose forced `A`
        // lives in `Set₁`; `scripts/forcing-oracle.sh`'s `RejForcedTooBig`.
        let large_indices = false;
        if !(forced == IsForced::Forced && large_indices) && uc != UniverseCheck::NoUniverseCheck {
            let ds = dom_sort_of(tc, dom);
            let sa = crate::conversion::sorts::reduce_sort(tc, ds)?.ignore();
            if !matches!(tc.st.terms.view_sort(sa), Sort::SizeUniv) {
                // `traceCall (CheckConArgFitsIn con isf (unDom dom) s) $
                // fitSort sa s0 s`, whose range is `getRange con`
                // (`Monad/Base.hs:4117`): a comparison it postpones has the
                // constructor name's range (`Fail/Issue2285`'s unsolved
                // `Setω =< _4` is highlighted on `big`).  Only the range is
                // kept: `fit_sort` renders no call context.
                let r = agda_syntax::position::HasRange::range(tc.st.terms.qname(con));
                let frame = FitFrame { s0, arg: term::dom_type(tc, dom).term, forced: forced == IsForced::Forced, is_record };
                tc.trace_range(crate::monad::base::CallRange::of(r), |tc| fit_sort(tc, con, sa, s, Some(frame)))?;
            }
        }
        let body = term::body_of(tc, cod);
        let n = add_context_var(
            tc,
            None,
            CxEntry {
                name: cod.name,
                dom,
            },
            |tc| {
                let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                let s = crate::substitute::apply_subst_sort(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    rho,
                    s,
                );
                let s0 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s0);
                fits_in_go(tc, con, uc, forceds2, body, s0, s, is_record)
            },
        )?;
        Ok(n + 1)
    })
}

/// `fitSort sa s0 s = leqSort sa s `catchError` \ err -> warning $
/// ConstructorDoesNotFitInData dataOrRecord con sa s0 err`
/// (`Rules/Data.hs:1823`).
///
/// # Why the failure is renamed rather than propagated
///
/// The sort comparison itself reports `UnequalSorts`/`UnequalTerms`, which is
/// true but is not the error `agda` prints: upstream catches it and re-raises
/// it as the `ConstructorDoesNotFitInData` *warning*, and that warning is in
/// `errorWarnings`, so the verdict is still a rejection and the goldens carry
/// `error: [ConstructorDoesNotFitInData]` (`Fail/NotLeqSort`, `Fail/Issue203`,
/// `Fail/Issue689`, `Fail/LargeIndices` and three more).  Before this, those
/// seven were rejected for the right reason under the wrong name.
///
/// # Deviation: only a `TypeError` is caught
///
/// Upstream's `catchError` catches every `TCErr`, including `PatternErr`.
/// Here a blocked comparison, an unported construct
/// ([`TCErr::NotImplemented`]) and budget exhaustion are re-thrown unchanged.
/// Swallowing those would turn "we have not been taught this" into a
/// confident verdict about the user's program, which is the one trade this
/// port does not make.
///
/// # The warning is recorded and checking goes on
///
/// As upstream: `catchError` resets the state the failed comparison left,
/// the warning goes into the sink (`monad::state::NON_FATAL_ERROR_WARNINGS`),
/// and `fitsIn'` moves on to the next argument, so one constructor can
/// record several (`Fail/UnsolvableLevelConstraintsInDataDef` has two).  The
/// range is the constructor's (`checkConstructor`'s `setCurrentRange c`).
fn fit_sort(tc: &mut Tc<'_>, con: QNameId, sa: SortId, s: SortId, frame: Option<FitFrame>) -> TCM<()> {
    let mark = tc.st.undo_mark();
    match crate::conversion::sorts::leq_sort(tc, sa, s) {
        Err(TCErr::TypeError(e)) => {
            // `withTCState (const s) $ enterClosure e`: the reason is printed
            // in the state the error was thrown in, before the rollback.
            let reason = frame.as_ref().and_then(|_| fit_sort_reason(tc, &e.kind));
            tc.st.rollback(mark);
            let rendered = match (frame, reason) {
                (Some(f), Some(reason)) => fit_sort_rendering(tc, con, sa, s, &f, reason),
                _ => None,
            };
            if rendered.is_none() && std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
                eprintln!("ConstructorDoesNotFitInData: body not rendered");
            }
            // `traceCall (CheckConArgFitsIn con …)` sets the range only when
            // `getRange con` is not null; a record's generated constructor
            // (`simpleName "constructor"`) has none, and the warning is at
            // the enclosing `CheckRecDef`'s range.
            let r = agda_syntax::position::HasRange::range(tc.st.terms.qname(con));
            let r = match r {
                agda_syntax::position::Range::None => {
                    tc.env_range().unwrap_or(agda_syntax::position::Range::None)
                }
                r => r,
            };
            let range = tc.st.side.intern_range(r.clone());
            let (message, context) = match rendered {
                Some((m, c)) => (m.into(), Some(c.into())),
                None => ("".into(), None),
            };
            let printed = context.is_some();
            tc.st.warn(crate::monad::state::TCWarning {
                context,
                name: "ConstructorDoesNotFitInData",
                deferred: !printed,
                range,
                message,
                terms: if printed {
                    crate::monad::state::PrintedTerms::Body
                } else {
                    crate::monad::state::PrintedTerms::No
                },
            });
            // `ConstructorDoesNotFitInData … -> errorWarningHighlighting $
            // getRange c `catchNull` getRange w` (`Generate.hs:436`).
            let hl = agda_syntax::position::HasRange::range(tc.st.terms.qname(con));
            let hl = match hl {
                agda_syntax::position::Range::None => r,
                hl => hl,
            };
            let builder = crate::interaction::highlighting::other_aspect(
                hl.continuous_per_line(),
                agda_syntax::common::aspect::OtherAspect::ErrorWarning,
            )
            .into_iter()
            .collect();
            crate::interaction::highlighting::log_warning(tc, "ConstructorDoesNotFitInData", builder);
            Ok(())
        }
        other => {
            tc.st.commit(mark);
            other
        }
    }
}

/// What `traceCall (CheckConArgFitsIn con isf (unDom dom) s)` and the
/// warning's body print, beyond the constructor and the two sorts compared.
struct FitFrame {
    /// `s0`, the data or record type's own sort.
    s0: SortId,
    /// `unDom dom`, the argument's type.
    arg: TermId,
    /// `isf`, the argument is forced.
    forced: bool,
    is_record: bool,
}

/// `prettyTCM e` of the error `leqSort` raised, for `(Reason: …)`, in the
/// current context and state: only `NotLeqSort s1 s2` (`Errors.hs:567`),
/// `fsep $ [prettyTCM s1] ++ pwords "is not less or equal than" ++
/// [prettyTCM s2]`.
fn fit_sort_reason(tc: &mut Tc<'_>, e: &crate::monad::base::TypeError) -> Option<agda_syntax::common::pretty::Doc> {
    use agda_syntax::common::pretty::{fsep, pwords};
    let crate::monad::base::TypeError::NotLeqSort(a, b) = e else {
        return None;
    };
    let opts = tc.st.printing.print_opts?;
    let top = tc.st.printing.top_module;
    let site = crate::error_pretty::current_site(tc);
    let mut ds = crate::error_pretty::terms_at_docs(tc.st, top, &site, 0, &[a.get(), b.get()], opts).ok()?;
    let d2 = ds.pop()?;
    let d1 = ds.pop()?;
    let mut ws = vec![d1];
    ws.extend(pwords("is not less or equal than"));
    ws.push(d2);
    Some(fsep(ws))
}

/// The body of `ConstructorDoesNotFitInData dataOrRecord c s1 s2 err`
/// (`Pretty/Warning.hs:188-198`) and its frame, `prettyTCM
/// (CheckConArgFitsIn c f t s)` (`Pretty/Call.hs:137-150`):
///
/// ```haskell
/// msg $$ parens ("Reason:" <+> prettyTCM e)
///   where msg = sep [ "Constructor" <+> prettyTCM c
///                   , "of inferred sort" <+> prettyTCM s1
///                   , ("does not fit into" <+> prettyTCM dataOrRecord
///                        <+> "type of sort" <+> prettyTCM s2) <> "." ]
///
/// addh $ fsep $ pwords "when checking that the type" ++ [prettyTCM t] ++
///   pwords "of an argument to the constructor" ++ [prettyTCM c] ++
///   pwords "fits in the sort" ++ [prettyTCM s] ++ pwords "of the datatype."
///   -- addh d | f && not woK = d $$ empty $$ hint
/// ```
///
/// `None` when the warning is off or a name or term does not print.
fn fit_sort_rendering(
    tc: &mut Tc<'_>,
    con: QNameId,
    sa: SortId,
    s: SortId,
    f: &FitFrame,
    reason: agda_syntax::common::pretty::Doc,
) -> Option<(String, String)> {
    use agda_syntax::common::pretty::{fsep, pwords, render_noted, sep, text, vcat};
    const NAME: &str = "ConstructorDoesNotFitInData";
    if tc.st.printing.enabled.as_ref().is_some_and(|on| !on(NAME)) {
        return None;
    }
    let opts = tc.st.printing.print_opts?;
    let top = tc.st.printing.top_module;
    let scope = crate::warning_pretty::printing_scope(tc, NAME)?;
    let c = crate::warning_pretty::qname_doc_in_scope(tc, &scope, con)?;
    let ts: Vec<TermId> = [sa, f.s0, s]
        .into_iter()
        .map(|x| tc.st.terms.sort_term(Tier::Scratch, x))
        .chain(std::iter::once(f.arg))
        .collect();
    let site = crate::error_pretty::current_site(tc);
    let mut ds = crate::error_pretty::terms_at_docs(tc.st, top, &site, 0, &ts, opts).ok()?;
    let dt = ds.pop()?;
    let ds_ = ds.pop()?;
    let ds0 = ds.pop()?;
    let dsa = ds.pop()?;
    let dr = if f.is_record { "record" } else { "data" };
    let msg = sep([
        text("Constructor").beside_sp(c.clone()),
        text("of inferred sort").beside_sp(dsa),
        text("does not fit into")
            .beside_sp(text(dr))
            .beside_sp(text("type of sort"))
            .beside_sp(ds0)
            .beside(text(".")),
    ]);
    let body = msg.above(agda_syntax::common::pretty::parens(text("Reason:").beside_sp(reason)));
    let mut ws = pwords("when checking that the type");
    ws.push(dt);
    ws.extend(pwords("of an argument to the constructor"));
    ws.push(c.clone());
    ws.extend(pwords("fits in the sort"));
    ws.push(ds_);
    ws.extend(pwords("of the datatype."));
    let mut frame = fsep(ws);
    if f.forced && !without_k(tc) {
        let mut hs = pwords("Note: this argument is forced by the indices of");
        hs.push(c.beside(agda_syntax::common::pretty::comma()));
        hs.extend(pwords("so this definition would be allowed under --large-indices."));
        frame = vcat([frame, fsep(hs)]);
    }
    Some((render_noted(&body), render_noted(&frame)))
}

/// `checkIndexSorts`: with `--without-K`, the index sorts must fit in the data
/// type's sort.
pub fn check_index_sorts(tc: &mut Tc<'_>, s: SortId, tel: &Telescope) -> TCM<()> {
    let Some((e, rest)) = tel.entries.split_first() else {
        return Ok(());
    };
    let sa = dom_sort_of(tc, e.dom);
    // Upstream's `sa == SizeUniv` sees an instantiated sort (the data type
    // went through `instantiateFull` after generalisation); a solved sort
    // meta here is followed, or a generalised `Size` index was refused
    // (stdlib `Data.W.Sized`).
    let sa_view = crate::conversion::sorts::reduce_sort(tc, sa)?.ignore();
    if !matches!(tc.st.terms.view_sort(sa_view), Sort::SizeUniv) {
        crate::conversion::sorts::leq_sort(tc, sa, s)?;
    }
    // `underAbstraction a tel' $ checkIndexSorts (raise 1 s)`: the *context*
    // has to grow too, or entry `j + 1`'s free variables index nothing.
    let rest = Tele {
        entries: rest.to_vec(),
    };
    let (name, dom) = (e.name, e.dom);
    add_context_var(tc, None, CxEntry { name, dom }, |tc| {
        let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
        let s = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s);
        check_index_sorts(tc, s, &rest)
    })
}

/* -------------------------------------------------------------------------- */
/* isCoinductive                                                              */
/* -------------------------------------------------------------------------- */

/// `isCoinductive t`: `None` when the answer cannot be determined.
pub fn is_coinductive(tc: &mut Tc<'_>, t: Type) -> TCM<Option<bool>> {
    let v = crate::reduce::reduce(tc, t.term)?;
    match tc.st.terms.view(v) {
        Term::Def(q, _) => {
            let Some(did) = tc.st.def_id(q) else {
                return Ok(None);
            };
            let Some(def) = tc.st.definition(did) else {
                return Ok(None);
            };
            Ok(match &def.the_def {
                Defn::Axiom { .. } | Defn::Datatype(_) => Some(false),
                Defn::Record(r) => Some(r.induction == Some(Induction::CoInductive)),
                _ => None,
            })
        }
        Term::Pi(..) | Term::Sort(_) => Ok(Some(false)),
        _ => Ok(None),
    }
}

/* -------------------------------------------------------------------------- */
/* usableAtModality — this is `TypeChecking/Irrelevance.hs`                   */
/* -------------------------------------------------------------------------- */

/// `usableAtModality' (Just s) why mod t`, specialised to what [`fits_in`] needs.
///
/// # This belongs in `TypeChecking/Irrelevance.hs`, not here
///
/// `usableMod` is a whole-module concern with a dozen instances upstream.  It
/// lives in `rules/data.rs` because [`fits_in`] is its only ported caller and
/// because `rules/modality.rs` and `monad/` are outside this change's blast
/// radius.  **Move it to `crates/agda-tc/src/irrelevance.rs`** the moment
/// `Rules/LHS.hs` or a second caller needs it.
///
/// # The `Def`/`Con`/`Proj` gap is closed
///
/// This file used to record an interface request: `modalityOfConst f =
/// getModality <$> getConstInfo f` reads `defArgInfo`, and `monad/state.rs`'s
/// `Definition` had no such field, so a `Def`/`Con`/`Proj` head was treated as
/// `defaultModality` — always usable, an over-acceptance.  The field landed as
/// [`Definition::modality`](crate::monad::state::Definition::modality) (the
/// same field that closed `inferDef`'s modality hole), so
/// [`modality_of_const`] now reads it and the three cases follow upstream.
///
/// That was **measured, not assumed**: with the heads assumed default,
/// `Fail/Issue5920a.agda` and `Fail/Issue5920b.agda` — whose whole content is
/// an `@0` constructor used in a relevant position — were *accepted* by
/// `Rules/Decl.hs`'s `checkDecls`.  See
/// `an_erased_constructor_may_not_be_used_relevantly_in_a_data_index`.
///
/// The `Var` case — the one `Fail/Issue5434-3.agda` turns on — was already
/// exact and is unchanged.
///
/// # `usableAtModality'`, with its `catchConstraint`
///
/// ```haskell
/// usableAtModality' ms why mod t =
///   catchConstraint (UsableAtModality why ms mod t) $ do
///     whenM (maybe (pure True) isFibrant ms) $ do
///       res <- runExceptT $ usableMod mod t
///       case res of
///         Right b -> unless b $ typeError $ UnusableAtModality why mod t
///         Left blocker -> patternViolation blocker
/// ```
///
/// (`Irrelevance.hs:314`.)  A blocked check is filed as a
/// [`UsableAtModality`](crate::monad::state::Constraint::UsableAtModality)
/// constraint and re-run when the blocker fires; it used to escape the
/// declaration as a bare pattern violation (`Succeed/Issue3659`, a
/// constructor type `PathP _ _ _` whose metas stay open).
pub fn usable_at_modality(
    tc: &mut Tc<'_>,
    what: QNameId,
    ms: Option<SortId>,
    m: &Modality,
    t: TermId,
) -> TCM<()> {
    if !tc.st.policy().modalities {
        return Ok(());
    }
    let m2 = m.clone();
    crate::monad::base::catch_pattern_err(
        tc,
        |tc| usable_at_modality_(tc, what, ms, m, t),
        move |tc, b| {
            let sort = ms.map(|s| {
                let st = tc.st.terms.sort_term(Tier::Scratch, s);
                tc.st.terms.promote(st)
            });
            let term = tc.st.terms.promote(t);
            crate::constraints::add_constraint(
                tc,
                b,
                crate::monad::state::Constraint::UsableAtModality {
                    what,
                    sort,
                    modality: m2,
                    term,
                },
            )
        },
    )
}

/// The body of [`usable_at_modality`] under its `catchConstraint`.
fn usable_at_modality_(
    tc: &mut Tc<'_>,
    what: QNameId,
    ms: Option<SortId>,
    m: &Modality,
    t: TermId,
) -> TCM<()> {
    // `whenM (maybe (pure True) isFibrant ms)`
    if let Some(s) = ms {
        if !is_fibrant(tc, s)? {
            return Ok(());
        }
    }
    if usable_mod(tc, m, t)? {
        return Ok(());
    }
    // Upstream's own constructor, not `GenericError`: this is the tag the
    // `test/Fail` goldens carry (`[UnusableAtModality]`), and `agda-cli`
    // declines to print a tag for `GenericError` — so raising one here made
    // a correct rejection indistinguishable from an unported construct.
    type_error(tc, TypeError::UnusableAtModality(what))
}

/// `isFibrant = fromRightM patternViolation . isFibrant'` (`Irrelevance.hs:418`):
///
/// ```haskell
/// isFibrant' s = ifBlocked (getSort s) (\ blocker _ -> return $ Left blocker) \ _ ->
///   return . Right . \case
///     Univ u _ -> univFibrancy u == IsFibrant ; Inf u _ -> univFibrancy u == IsFibrant
///     SizeUniv{} -> False ; LockUniv{} -> False ; LevelUniv{} -> False
///     IntervalUniv{} -> False ; DefS{} -> False ; DummyS{} -> False
///     PiSort{} / FunSort{} / UnivSort{} / MetaS{} -> __IMPOSSIBLE__
/// ```
fn is_fibrant(tc: &mut Tc<'_>, s: SortId) -> TCM<bool> {
    let b = crate::conversion::sorts::reduce_sort(tc, s)?;
    let blocker = b.blocker();
    let s = b.ignore();
    let blocker = match tc.st.terms.view_sort(s) {
        Sort::MetaS(m, _) if blocker.is_never() => Blocker::UnblockOnMeta(m),
        _ => blocker,
    };
    if !blocker.is_never() {
        return crate::monad::base::pattern_violation(blocker);
    }
    use crate::syntax_internal::IsFibrant;
    match tc.st.terms.view_sort(s) {
        Sort::Univ(u, _) | Sort::Inf(u, _) => {
            Ok(crate::conversion::sorts::univ_fibrancy(u) == IsFibrant::IsFibrant)
        }
        Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DefS(..)
        | Sort::DummyS(..) => Ok(false),
        _ => crate::monad::base::impossible(),
    }
}

/// `modalityOfConst f = getModality <$> getConstInfo f`.
///
/// A name the signature does not know gets `defaultModality`, which is
/// upstream's behaviour for a `Def` head whose `Definition` has no `defArgInfo`
/// override — and is the only thing available when the definition has not been
/// added yet (the constructors of the type being defined are checked before
/// they are in the signature, and their *own* modality is applied by
/// `check_constructor_go` rather than read back from here).
fn modality_of_const(tc: &Tc<'_>, f: QNameId) -> Modality {
    tc.st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .map_or_else(common::default_modality, |d| d.modality.clone())
}

/// `usableMod`.  Also used by the LHS unifier's `Solution` step
/// (`rules/lhs/unify.rs`), which must not solve a flexible variable with a term
/// that is not usable at the variable's modality.
pub(crate) fn usable_mod(tc: &mut Tc<'_>, m: &Modality, u: TermId) -> TCM<bool> {
    crate::conversion::deeper(tc, "usableMod", |tc| {
        let node = tc.st.terms.view(u);
        let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
        match node {
            Term::Var(i, _) => {
                let Some(d) = crate::conversion::elims::dom_of_bv(tc, i) else {
                    return Ok(true);
                };
                let imod = {
                    let info = tc.st.terms.dom(d).info;
                    tc.st.terms.arg_info(info).modality.clone()
                };
                if !common::more_usable_modality(&imod, m) {
                    return Ok(false);
                }
                usable_mod_elims(tc, m, &es)
            }
            // ```haskell
            // Def f vs -> do
            //   fmod <- modalityOfConst f
            //   -- Pure modalities don't matter here, only positional ones.
            //   let ok = setModalPolarity (withStandardLock MixedPolarity)
            //              (setCohesion Flat fmod) `moreUsableModality` mod
            //   return ok `and2M` usableMod mod vs
            // ```
            Term::Def(f, _) => {
                let mut fmod = modality_of_const(tc, f);
                fmod.cohesion = common::Cohesion::Flat;
                fmod.polarity =
                    common::with_standard_lock(common::ModalPolarity::MixedPolarity);
                if !common::more_usable_modality(&fmod, m) {
                    return Ok(false);
                }
                usable_mod_elims(tc, m, &es)
            }
            // ```haskell
            // Con c o vs -> do
            //   cmod <- modalityOfConst (conName c)
            //   return (cmod `moreUsableModality` mod) `and2M` usableMod mod vs
            // ```
            Term::Con(c, ..) => {
                let q = tc.st.terms.con_head(c).name;
                let cmod = modality_of_const(tc, q);
                if !common::more_usable_modality(&cmod, m) {
                    return Ok(false);
                }
                usable_mod_elims(tc, m, &es)
            }
            Term::Lit(_) | Term::Level(_) | Term::Dummy(..) | Term::Sort(_) => Ok(true),
            Term::Lam(info, b) => {
                let ai = tc.st.terms.arg_info(info).clone();
                let ds = tc
                    .st
                    .terms
                    .dummy_s(Tier::Scratch, agda_utils::intern("usableMod"));
                let dv = tc
                    .st
                    .terms
                    .dummy(Tier::Scratch, agda_utils::intern("usableMod"), &[]);
                let d = term::mk_dom(tc, &ai, Type { sort: ds, term: dv });
                add_context_var(
                    tc,
                    None,
                    CxEntry {
                        name: b.name,
                        dom: d,
                    },
                    |tc| usable_mod(tc, m, b.body),
                )
            }
            Term::Pi(dom, cod) => {
                let dmod = {
                    let info = tc.st.terms.dom(dom).info;
                    tc.st.terms.arg_info(info).modality.clone()
                };
                // `domMod = mapQuantity (composeQuantity (getQuantity a)) .
                //           mapCohesion (composeCohesion (getCohesion a)) .
                //           mapModalPolarity (composePolarity (getModalPolarity a)) $ mod`
                let dom_mod = Modality {
                    relevance: m.relevance.clone(),
                    quantity: common::compose_quantity(&dmod.quantity, &m.quantity),
                    cohesion: common::compose_cohesion(dmod.cohesion, m.cohesion),
                    polarity: common::compose_polarity(dmod.polarity, m.polarity),
                };
                let dt = term::dom_type(tc, dom);
                if !usable_mod(tc, &dom_mod, dt.term)? {
                    return Ok(false);
                }
                let body = term::body_of(tc, cod);
                add_context_var(
                    tc,
                    None,
                    CxEntry {
                        name: cod.name,
                        dom,
                    },
                    |tc| usable_mod(tc, m, body.term),
                )
            }
            // ```haskell
            // MetaV m vs -> do
            //   mmod <- lookupMetaModality m
            //   let ok = mmod `moreUsableModality` mod
            //   (return ok `and2M` usableMod mod vs) `or2M` do
            //     u <- instantiate u
            //     caseMaybe (isMeta u) (usableMod mod u) $ \ m -> throwError (UnblockOnMeta m)
            // ```
            // (`Irrelevance.hs:258`.)  The meta's own modality bounds what it
            // can be solved with, so a usable meta applied to usable
            // arguments is usable *now*; only otherwise does upstream look
            // through an instantiation, and block if there is none.
            Term::MetaV(mv, _) => {
                let mmod = tc.st.meta(mv).info.modality.clone();                if common::more_usable_modality(&mmod, m) && usable_mod_elims(tc, m, &es)? {
                    return Ok(true);
                }
                // `\ m -> throwError (UnblockOnMeta m)` names the meta
                // `instantiate u` ends at, which `m` shadows.  Blocking on
                // `mv` instead, when `mv` is instantiated to another open
                // meta, files a constraint that is awake at once: the
                // solver then re-ran it forever and grew without bound
                // (`Fail/Issue921`: a constructor's `Xtc {!!}` solved to
                // `Xtc (Γ · A)`'s meta by a later clause, out of memory).
                let v = crate::reduce::instantiate(tc, u)?;
                if let Term::MetaV(m2, _) = tc.st.terms.view(v) {
                    return crate::monad::base::pattern_violation(Blocker::UnblockOnMeta(m2));
                }
                usable_mod(tc, m, v)
            }
            Term::DontCare(v) => usable_mod(tc, m, v),
        }
    })
}

fn usable_mod_elims(tc: &mut Tc<'_>, m: &Modality, es: &[Elim]) -> TCM<bool> {
    for e in es {
        match *e {
            Elim::Apply(info, v) => {
                let amod = tc.st.terms.arg_info(info).modality.clone();
                let m2 = common::compose_modality(m, &amod);
                if !usable_mod(tc, &m2, v)? {
                    return Ok(false);
                }
            }
            // ```haskell
            // usableMod mod (Proj _ p) = do
            //   pmod <- modalityOfConst p
            //   return $ pmod `moreUsableModality` mod
            // ```
            Elim::Proj(_, p) => {
                let pmod = modality_of_const(tc, p);
                if !common::more_usable_modality(&pmod, m) {
                    return Ok(false);
                }
            }
            Elim::IApply(_, _, v) => {
                if !usable_mod(tc, m, v)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/* -------------------------------------------------------------------------- */
/* Tests, and the measuring driver for data and record definitions            */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests;
