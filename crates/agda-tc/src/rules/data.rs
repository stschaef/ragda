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
//! * **Higher inductive types.**  [`constructs`] returns
//!   [`IsPathCons::PathCons`] for a constructor whose target is reached through
//!   a `Path`; upstream then builds `transp`/`hcomp` for the type
//!   (`defineTranspIx`, `defineTranspFun`, `defineCompData`).  None of that Kan
//!   machinery is ported, and a HIT without it is a data type whose equations
//!   do not hold, so a path constructor is parked.
//! * **`defineProjections`.**  Upstream gives every data constructor `c` a set
//!   of projections `c-0 … c-(n-1)` used *only* by the Kan operations.  With
//!   the Kan operations parked these have no consumers, so they are not built,
//!   and `ConstructorData::proj` is `None` — which is exactly what upstream
//!   stores when `--cubical` is off.
//! * **Forcing** (`computeForcingAnnotations`).  `ConstructorData::forced` is
//!   all [`IsForced::NotForced`].  In [`fits_in`] a *forced* argument skips the
//!   sort check, so the conservative default checks strictly more.
//! * **The `--cubical-compatible` Kan definitions**: `defineTranspIx` and
//!   `defineTranspFun` (`Rules/Data.hs:192`) and `defineCompData`
//!   (`Rules/Data.hs:323`).  These are the two `cubicalCompatibleOption`
//!   readers in this module and **neither is a check** — both *generate*
//!   definitions.  The discharge is below, because "we did not build it" is
//!   only safe if nothing can look.
//! * **The instance table.**  A constructor declared `instance` is not
//!   registered, so instance search cannot find it.  Over-rejection.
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
//!   `primHComp` or `primComp`, which `reduce/kan.rs` now ports: an empty
//!   `conComp` is read there exactly as upstream reads a `Nothing` kit, by
//!   going stuck, and a stuck Kan operation is a neutral that is convertible
//!   only with itself — so an empty kit can make `agda`'s equations fail to
//!   hold here (over-rejection) but never make a new one hold;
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
//! # Where a deviation would be an over-*acceptance*, it is named and closed
//!
//! Two upstream checks are gated on pragma options that this wave does not
//! thread into `TCState` at all:
//!
//! * `fitsIn`'s `usableAtModality'` call is `whenM withoutKOption`;
//! * `checkIndexSorts` is `whenM withoutKOption` (and `unless (uc ==
//!   NoUniverseCheck)`).
//!
//! Both are run **unconditionally** here.  That over-rejects a file compiled
//! *without* `--without-K` and never over-accepts, which is the direction the
//! porting rules require.  [`WITHOUT_K`] is the single constant to replace with
//! `optWithoutK <$> pragmaOptions` when pragma options land, and the cost of
//! the choice is measured by this file's tests.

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

/// Stand-in for `optWithoutK <$> pragmaOptions`.
///
/// `true` is the sound setting: it runs every check upstream gates on
/// `--without-K`.  See the module header.
pub const WITHOUT_K: bool = true;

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
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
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
    match tc.st.terms.sort(s) {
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
    tc.trace_call(Call::CheckDataDef(qid), |tc| {
        check_data_def_go(tc, qid, i, name, pc, uc, params, cs)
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
    // `parNames <- getGeneralizedParameters gpars name`.
    let gen_ids = get_generalized_parameters(tc, &params.generalized_params, name);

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
    // `bindGeneralizedParameters parNames t $ \ gtel t0 ->
    //  bindParameters (npars - length parNames) ps t0 $ \ ptel t0 -> …`, with
    // `abstract gtel ptel` the accumulated telescope.
    let (cons, has_path_cons) = bind_generalized_parameters(
        tc,
        &gen_ids,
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
                })),
            );

            // Check the types of the constructors.
            let mut cons: Vec<QNameId> = Vec::with_capacity(cs.len());
            let mut has_path = false;
            for c in cs {
                let (cq, kind) = check_constructor(tc, qid, uc, &gamma, &tel_prime, s, c)?;
                has_path |= kind == IsPathCons::PathCons;
                cons.push(cq);
            }

            // The interval universe does not contain data types; nor do
            // `SizeUniv`, `LockUniv`, `LevelUniv`.
            check_data_sort(tc, name, s)?;

            if WITHOUT_K && uc != UniverseCheck::NoUniverseCheck {
                // `Prop l` is widened to `Type l` first, as upstream does.
                let s_pt = prop_to_type(tc, s);
                check_index_sorts(tc, s_pt, &ix_tel)?;
            }

            Ok((cons, has_path))
        },
    )?;

    if has_path_cons {
        return Err(TCErr::NotImplemented(
            "higher inductive type (the Kan operations defineTranspIx/defineTranspFun are \
             not ported, so the path constructor's equations would not hold)",
        ));
    }

    // Add the constructors.  Journaled, so a rollback restores the empty list.
    let Some(did) = tc.st.def_id(qid) else {
        return crate::monad::base::impossible();
    };
    tc.st
        .patch_defn(did, DefnPatch::DataCons(cons.into_boxed_slice()));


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
        let depends = (0..nof_ixs).any(|k| crate::free::free_in(&tc.st.terms, k, &s0));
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
        if !ps.is_empty() {
            return type_error(tc, TypeError::UnexpectedParameter);
        }
        return k(tc, acc, t);
    }

    // The signature's next domain.  `bind_parameters` is only ever called on a
    // type whose leading `Pi`s have already been brought into view.
    let Term::Pi(dom, cod) = tc.st.terms.term(t.term) else {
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
                return type_error(tc, TypeError::UnexpectedTypeSignatureForParameter);
            }
            // Upstream `__IMPOSSIBLE__`.
            a::TypedBinding::TLet(_) => return crate::monad::base::impossible(),
        },
        a::LamBinding::DomainFree(f) => &f.binder,
    };

    if !common::noinline_eq_modality(&arg.info.modality, &common::default_modality()) {
        return type_error(tc, TypeError::UnexpectedModalityAnnotationInParameter);
    }

    // `insertImplicit arg (telToList tel)`, specialised to the single domain we
    // are looking at.  `Agda.TypeChecking.Implicit` is not ported; the four
    // outcomes are spelled out.
    let (dh, dname) = {
        let d = *tc.st.terms.dom(dom);
        let info = tc.st.terms.arg_info(d.info);
        (info.hiding, d.name)
    };
    let ah = arg.info.hiding;
    match arg.thing.name.as_ref() {
        // `{x = y}`: the name must match this domain's, or hidden domains are
        // skipped until it does.
        Some(n) => {
            let want = n.thing.thing;
            let have = tc.st.terms.named_name(dname).map(|nn| nn.thing.thing);
            if have == Some(want) {
                let bn = arg.thing.thing.name.un_bind();
                let (x, xid) = (agda_utils::intern(&bn.to_arg_name()), bn.id);
                return bind_parameter(tc, npars, rest, x, Some(xid), dom, cod, acc, k);
            }
            // `takeHiddenUntil`: hidden domains are skipped, but only if the
            // name turns up further along.  Looking *ahead* is the whole
            // difference between `NoSuchName` and `BadImplicits`, and a
            // one-domain-at-a-time reading of `insertImplicit` cannot make it:
            // without this, `data D {A : Set}` followed by `data D {B = B}`
            // skipped `{A}`, ran out of parameters and reported
            // `UnexpectedParameter`, where `agda` reports `NoParameterOfName`
            // (`test/Fail/NoParameterOfName`).
            if common::not_visible(&dh) && has_parameter_named(tc, npars, t, want) {
                return bind_parameter(tc, npars, ps, cod.name, None, dom, cod, acc, k);
            }
            // `want` is already an `ArgName`, which is a `Symbol`.
            type_error(tc, TypeError::NoParameterOfName(want))
        }
        None => {
            if common::same_hiding(&dh, &ah) {
                let bn = arg.thing.thing.name.un_bind();
                let (x, xid) = (agda_utils::intern(&bn.to_arg_name()), bn.id);
                return bind_parameter(tc, npars, rest, x, Some(xid), dom, cod, acc, k);
            }
            if common::not_visible(&dh) && common::visible(&ah) {
                // `ImpInsert`: skip the hidden domain, keep the binding.
                return bind_parameter(tc, npars, ps, cod.name, None, dom, cod, acc, k);
            }
            // `BadImplicits`: e.g. `{x}` against a visible domain.
            type_error(tc, TypeError::UnexpectedParameter)
        }
    }
}

/// `takeHiddenUntil (\t -> x == unDom t && sameHiding a t)`, as a predicate.
///
/// Is there a domain named `want` among the next `npars` domains of `t`,
/// before the first *visible* one?  Upstream (`Implicit.hs:252`) breaks the
/// telescope at the first domain that matches or is visible, and calls the
/// whole thing `NoSuchName` when that break point is the end of the list or a
/// visible domain.
///
/// # Deviation
///
/// The `sameHiding a t` conjunct is not tested, matching the accept branch at
/// the call site, which compares the name only.  Testing it would reject
/// strictly more, so the two agreeing is what matters: a name that is found
/// here is a name the caller will bind.
///
/// The scan reads `Abs::body` directly rather than `term::body_of`, because it
/// looks only at hiding and at names, neither of which a substitution moves.
fn has_parameter_named(
    tc: &Tc<'_>,
    npars: u32,
    mut t: Type,
    want: agda_utils::Symbol,
) -> bool {
    for _ in 0..npars {
        let Term::Pi(dom, cod) = tc.st.terms.term(t.term) else {
            return false;
        };
        let d = *tc.st.terms.dom(dom);
        let info = tc.st.terms.arg_info(d.info);
        if tc.st.terms.named_name(d.name).map(|nn| nn.thing.thing) == Some(want) {
            return true;
        }
        if common::visible(&info.hiding) {
            return false;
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


/// `getGeneralizedParameters gpars name`: the definition's generalised
/// parameters, as name ids, with those the definition does not bring into
/// scope (a split `data` whose definition half is user-written) as `None`.
///
/// ```haskell
/// getGeneralizedParameters gpars name | Set.null gpars = return []
/// getGeneralizedParameters gpars name = do
///   let inscope x = x <$ guard (Set.member x gpars)
///   map' (>>= inscope) . defGeneralizedParams <$> (instantiateDef =<< getConstInfo name)
/// ```
pub(crate) fn get_generalized_parameters(
    tc: &mut Tc<'_>,
    gpars: &std::collections::BTreeSet<a::name::Name>,
    name: &a::name::QName,
) -> Vec<Option<a::name::NameId>> {
    if gpars.is_empty() {
        return Vec::new();
    }
    let qid = tc.st.terms.intern_qname(name.clone());
    let ids = tc.st.generalized_param_ids.get(&qid).cloned().unwrap_or_default();
    ids.into_iter()
        .map(|x| x.filter(|i| gpars.iter().any(|n| n.id == *i)))
        .collect()
}

/// `bindGeneralizedParameters names t ret` followed by
/// [`bind_parameters`]: the first `|names|` `Pi`s of the signature are the
/// generalised parameters, bound under the names the scope checker gave them
/// (upstream's `addContext (x, a)`), or under the `Pi`'s own name when the
/// definition does not bring one into scope.  Recursion depth is the number
/// of generalised parameters, which the source bounds.
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_generalized_parameters<R>(
    tc: &mut Tc<'_>,
    names: &[Option<a::name::NameId>],
    npars: u32,
    ps: &[a::LamBinding],
    t: Type,
    acc: &mut Telescope,
    k: &mut dyn FnMut(&mut Tc<'_>, &Telescope, Type) -> TCM<R>,
) -> TCM<R> {
    let Some((x, rest)) = names.split_first() else {
        return bind_parameters(tc, npars, ps, t, acc, k);
    };
    let Term::Pi(dom, cod) = tc.st.terms.term(t.term) else {
        return crate::monad::base::impossible();
    };
    if npars == 0 {
        return crate::monad::base::impossible();
    }
    acc.extend(cod.name, dom);
    let body = term::body_of(tc, cod);
    add_context_var(tc, *x, CxEntry { name: cod.name, dom }, |tc| {
        bind_generalized_parameters(tc, rest, npars - 1, ps, body, acc, k)
    })
}

/* -------------------------------------------------------------------------- */
/* checkDataSort, forceSort                                                   */
/* -------------------------------------------------------------------------- */

/// `checkDataSort`: does the target universe admit data type definitions?
pub fn check_data_sort(tc: &mut Tc<'_>, name: &a::name::QName, s: SortId) -> TCM<()> {
    let b = crate::conversion::sorts::reduce_sort(tc, s)?;
    let blocker = b.blocker();
    let s = b.ignore();
    // `SortDoesNotAdmitDataDefinitions QName Sort`.  The offending sort is
    // dropped from the payload, not the check: see the note on [`TypeError`].
    let no = |tc: &mut Tc<'_>| -> TCM<()> {
        let q = tc.st.terms.intern_qname(name.clone());
        type_error(tc, TypeError::SortDoesNotAdmitDataDefinitions(q))
    };
    match tc.st.terms.sort(s) {
        Sort::Univ(..) | Sort::Inf(..) | Sort::DefS(..) => Ok(()),
        Sort::SizeUniv | Sort::LockUniv | Sort::LevelUniv | Sort::IntervalUniv => no(tc),
        // Upstream postpones with a `CheckDataSort` constraint.  There is no
        // such constraint here, so a blocked sort is a pattern violation: the
        // caller retries or reports, never accepts.
        Sort::MetaS(m, _) => {
            let b = if blocker.is_never() {
                Blocker::UnblockOnMeta(m)
            } else {
                blocker
            };
            crate::monad::base::pattern_violation(b)
        }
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
    if let Term::Sort(s) = tc.st.terms.term(v) {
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
        a::Declaration::ScopedDecl(sd) if sd.decls.len() == 1 => {
            let inner = sd.decls.clone().into_vec();
            check_constructor(tc, d, uc, gamma, tel, s, &inner[0])
        }
        a::Declaration::Axiom(ax) => {
            let cq = tc.st.terms.intern_qname(ax.name.clone());
            tc.trace_call(Call::CheckConstructor(cq), |tc| {
                check_constructor_go(tc, d, cq, uc, gamma, tel, s, ax)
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

    // `arity <- applyQuantityToJudgement ai $ fitsIn IsData c uc forcedArgs t s`.
    let q = ax.arg_info.modality.quantity.clone();
    let arity = crate::rules::modality::apply_quantity_to_judgement(tc, &q, |tc| {
        fits_in(tc, DataOrRecord::IsData, cq, uc, &[], t, s)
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

    // `conFields` is for record constructors; `defineProjections` is parked, so
    // `conProj` is `None`.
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
            abstr: IsAbstract::ConcreteDef,
            inductive: Induction::Inductive,
            comp: None,
            proj: None,
            forced: vec![IsForced::NotForced; arity as usize].into_boxed_slice(),
            erased: None,
            erasure: false,
        })),
    );

    Ok((cq, is_path_cons))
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
/// `q pars ?ixs` and unifies — is not ported: it needs `newArgsMeta`, which is
/// not in this wave.  A constructor whose target type is a bare meta is
/// reported, never accepted.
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
        match tc.st.terms.term(v) {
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
            Term::MetaV(..) => Err(TCErr::NotImplemented(
                "a data constructor whose target type is an unsolved metavariable",
            )),
            _ => generic_error(
                tc,
                "The target of a constructor must be an application of its data type",
            ),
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
/// * `pathViewAsPi` is not ported, so a `Path`-shaped argument is not peeled;
///   it falls through to the base case, which is the stricter branch.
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
    if WITHOUT_K {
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
        usable_at_modality(tc, con, &m, con_t.term)?;
    }
    // To allow propositional squash in *data* constructors, `Prop ℓ` becomes
    // `Set ℓ` for the purpose of the sort check.  This would be invalid for a
    // record constructor, which can unsquash by projecting.
    let s_target = if data_or_record == DataOrRecord::IsData {
        prop_to_type(tc, s)
    } else {
        s
    };
    fits_in_go(tc, con, uc, forceds, con_t, s_target)
}

fn fits_in_go(
    tc: &mut Tc<'_>,
    con: QNameId,
    uc: UniverseCheck,
    forceds: &[IsForced],
    t: Type,
    s: SortId,
) -> TCM<u32> {
    crate::conversion::deeper(tc, "fitsIn", |tc| {
        let v = crate::reduce::reduce(tc, t.term)?;
        let Term::Pi(dom, cod) = tc.st.terms.term(v) else {
            fit_sort(tc, con, t.sort, s)?;
            return Ok(0);
        };
        let (forced, forceds2) = match forceds.split_first() {
            Some((f, r)) => (*f, r),
            None => (IsForced::NotForced, &[] as &[IsForced]),
        };
        if forced == IsForced::NotForced && uc != UniverseCheck::NoUniverseCheck {
            let ds = dom_sort_of(tc, dom);
            let sa = crate::conversion::sorts::reduce_sort(tc, ds)?.ignore();
            if !matches!(tc.st.terms.sort(sa), Sort::SizeUniv) {
                fit_sort(tc, con, sa, s)?;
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
                fits_in_go(tc, con, uc, forceds2, body, s)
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
fn fit_sort(tc: &mut Tc<'_>, con: QNameId, sa: SortId, s: SortId) -> TCM<()> {
    match crate::conversion::sorts::leq_sort(tc, sa, s) {
        Err(TCErr::TypeError(_)) => {
            type_error(tc, TypeError::ConstructorDoesNotFitInData(con))
        }
        other => other,
    }
}

/// `checkIndexSorts`: with `--without-K`, the index sorts must fit in the data
/// type's sort.
pub fn check_index_sorts(tc: &mut Tc<'_>, s: SortId, tel: &Telescope) -> TCM<()> {
    let Some((e, rest)) = tel.entries.split_first() else {
        return Ok(());
    };
    let sa = dom_sort_of(tc, e.dom);
    if !matches!(tc.st.terms.sort(sa), Sort::SizeUniv) {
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
    match tc.st.terms.term(v) {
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
pub fn usable_at_modality(
    tc: &mut Tc<'_>,
    what: QNameId,
    m: &Modality,
    t: TermId,
) -> TCM<()> {
    if !tc.st.policy().modalities {
        return Ok(());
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
        let node = tc.st.terms.term(u);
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
            Term::MetaV(mv, _) => {
                // Upstream blocks on the meta if the head is still a meta after
                // instantiation.  Blocking is the sound answer: never accept.
                let v = crate::reduce::instantiate(tc, u)?;
                if matches!(tc.st.terms.term(v), Term::MetaV(..)) {
                    return crate::monad::base::pattern_violation(Blocker::UnblockOnMeta(mv));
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
