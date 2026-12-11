//! The splitting half of `Agda.TypeChecking.Coverage`: `split'`,
//! `computeNeighbourhood`, `isDatatype`, `fixTargetType` and
//! `insertTrailingArgs`.
//!
//! # What a split may and may not do
//!
//! A [`Covering`] is a claim: *these* are all the shapes a value of the split
//! variable's type can have.  Losing one constructor here makes the coverage
//! check accept an incomplete match, so every way of losing one is closed
//! explicitly:
//!
//! * The constructor list comes from `DatatypeData::cons` — or, at a record,
//!   from `RecordData::con_head` — and nowhere else, and [`is_datatype`]
//!   refuses a `DataOrRecSig` (a signature whose constructors have not been
//!   checked yet) and an `AbstractDefn` rather than reading an empty or hidden
//!   list.
//! * A constructor is dropped from the covering only when
//!   [`unify_indices`](crate::rules::lhs::unify::unify_indices) answers
//!   `NoUnify`, which it does only for a genuine constructor clash at a `data`
//!   type.  Every other answer — including "I cannot tell" — refuses the whole
//!   split.
//! * An *empty* covering therefore means "this type has no inhabitants", and
//!   [`super::cover`] is allowed to treat it as covered.  That is sound
//!   because the only routes to it are "the datatype declares no
//!   constructors" and "every constructor was refuted by a clash".  Neither
//!   route exists at a **record** type, which always has its one constructor
//!   and no indices to clash on, so [`compute_neighbourhoods`] refuses an
//!   empty covering there rather than concluding the record is uninhabited.
//!   That refusal is the one reader of [`DataInfo::kind`].
//!
//! # Records
//!
//! Splitting a record type is [`is_datatype`]'s second arm and needs no
//! eta-expansion: upstream's `split'` treats a record as a one-constructor
//! datatype whose arguments are all parameters, and the eta that makes a
//! record pattern irrefutable is `Rules/LHS.hs`'s business, not this file's.
//! What *is* this file's business is not concluding more than upstream would,
//! and the two record-specific guards below are exactly that:
//!
//! * a **coinductive** record is refused outright ([`is_datatype`]);
//! * an **empty covering** at a record is refused ([`compute_neighbourhoods`]).
//!
//! `no-eta-equality` and the `pattern` keyword are deliberately *not* consulted
//! here.  Upstream does not consult them here either: `checkMatchingAllowed`
//! runs in `Rules/LHS.hs`'s `splitCon` and decides whether the record
//! constructor pattern may exist at all, which is a strictly earlier question.
//! Re-testing it here would refuse `AccNoEtaPatternSplit`, whose record has no
//! eta and whose split is nonetheless legal.
//!
//! What a record split still does **not** get is upstream's
//! `translateCompiledClauses` eta branch: [`crate::compiled_clause`] compiles
//! the one-constructor case as a plain constructor branch, so reducing `f x`
//! at a neutral `x` of record type gets stuck where upstream would
//! eta-expand.  Stuck reduction costs rejections, never acceptances.
//!
//! # What raises `NotImplemented`
//!
//! | case | why |
//! |---|---|
//! | a coinductive record | `CoinductiveDatatype`: forcing the value is what guardedness forbids |
//! | an empty covering at a record | a record is never uninhabited by *this* argument; see above |
//! | an erased split variable | upstream's `ErasedDatatype` rules are subtle and getting them wrong admits erased matches |
//! | a `Prop`-sorted split variable | `checkSortOfSplitVar`; accepting wrongly is large elimination from a proposition |
//! | an irrelevant split variable | `usableRelevance`, same reason |
//! | a higher inductive type | path constructors need `telViewPathBoundary` and the cubical machinery |
//! | an indexed type whose unifier answer is `Stuck` | `Rules/LHS/Unify` has no `Solution` step |
//! | a literal split at a type that is not the literal's | upstream errors; we refuse, which is weaker but never wrong |

use agda_syntax::common::{Arg, ArgInfo, NamedArg};
use agda_utils::Permutation;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::Defn;
use crate::substitute::{apply_subst_type, raise_s};
use crate::syntax_internal::{
    DeBruijnPattern, Dom, DomId, Elim, Pattern, PatternInfoId, QNameId, Tele, Telescope, Term,
    TermId, Tier, Type,
};

use super::r#match::BlockingVar;
use super::split_clause::{Covering, SplitClause};
use super::split_pattern::{
    from_split_patterns, underscore, SplitPatSubst, SplitPatVar, SplitPattern,
};
use super::split_tree::{SplitArg, SplitTag};

/* -------------------------------------------------------------------------- */
/* Knobs                                                                      */
/* -------------------------------------------------------------------------- */

/// `InsertTrailing`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InsertTrailing {
    DoInsertTrailing,
    DontInsertTrailing,
}

/// `AllowPartialCover`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AllowPartialCover {
    YesAllowPartialCover,
    NoAllowPartialCover,
}

/// `CheckEmpty`: use `isEmptyType` to prune constructors?
///
/// `CheckEmpty` exists upstream to break the cycle between `split'` and
/// `isEmptyType`; it is reached only from the interactive case splitter
/// (`splitClauseWithAbsurd`), never from coverage checking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckEmpty {
    CheckEmpty,
    NoCheckEmpty,
}

/// `splitClauseWithAbsurd c x` (`Coverage.hs:1205`): the entry point of
/// `Interaction.MakeCase`.  `Err(sc)` is the absurd clause.
pub fn split_clause_with_absurd(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    x: u32,
) -> TCM<Result<Covering, SplitClause>> {
    split_prime(
        tc,
        CheckEmpty::CheckEmpty,
        AllowPartialCover::NoAllowPartialCover,
        InsertTrailing::DontInsertTrailing,
        sc,
        &BlockingVar {
            var: x,
            cons: Vec::new(),
            lits: Vec::new(),
            overlap: true,
            lazy: false,
        },
    )
}

/// `DataOrRecord`, as [`is_datatype`] reports it.
///
/// Upstream's `IsRecord` carries `InductionAndEta`; this port keeps the bare
/// bit and reads the record's induction and eta back off the `Definition`
/// wherever they are wanted, exactly as [`crate::rules::lhs`]'s own
/// `DataOrRecord` does and for the same reason — a second copy of a field that
/// one site reads is a field with no reader everywhere else.
///
/// The one reader is [`compute_neighbourhoods`], which uses it to refuse an
/// *empty* covering at a record type.  See the note there: that is the only
/// place where "record" changes what may be concluded rather than only how the
/// pieces are computed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SplitTarget {
    IsData,
    IsRecord,
}

/* -------------------------------------------------------------------------- */
/* isDatatype                                                                 */
/* -------------------------------------------------------------------------- */

/// What [`is_datatype`] found.
pub struct DataInfo {
    pub kind: SplitTarget,
    pub name: QNameId,
    /// The data type's parameters.
    pub pars: Vec<TermId>,
    /// Its indices.
    pub ixs: Vec<TermId>,
    /// `dataCons`.
    pub cons: Vec<QNameId>,
}

/// `isDatatype` (`Coverage.hs:752`), at a `data` **or** a `record`.
///
/// # The `Induction` argument
///
/// Upstream takes one, and its only use is
/// `i == Just CoInductive && ind /= CoInductive -> throw CoinductiveDatatype`.
/// Of upstream's three entry points only `splitLast` ever passes `CoInductive`,
/// and `splitLast` serves `TypeChecking/Empty.hs` and the interactive `refine`
/// tactic — neither of which is ported.  Every route into this port's
/// [`split_prime`] comes from [`super::cover`], which is upstream's
/// `split Inductive`, so the argument would be a parameter with one value.  It
/// is therefore not taken and the guard is unconditional: a coinductive record
/// is always refused here.
///
/// # Records
///
/// A record's arguments are **all** parameters and it has no indices
/// (`pars = args`, `ixs = []`), and its covering is the one constructor
/// `recConHead`.  That is not a shortcut: a record *cannot* be indexed, so the
/// `data` arm's `take n_pars` split would be wrong rather than merely
/// different — see [`crate::rules::lhs::is_data_or_record_type`], which makes
/// the same split on the left-hand-side side.
///
/// `checkMatchingAllowed`'s two guards (`SplitOnCoinductive`,
/// `SplitOnNonEtaRecord`) are **not** re-tested here, because upstream does not
/// test them here either: they live in `Rules/LHS.hs`'s `splitCon`, which runs
/// first and is what decides whether a record constructor pattern may exist at
/// all.  The coinductive guard below is upstream's own second line of defence,
/// not a copy of that one; the no-eta one has no counterpart here for the same
/// reason it has none upstream — by the time coverage runs, a `no-eta` record
/// pattern that got this far was licensed by the `pattern` keyword.
pub fn is_datatype(tc: &mut Tc<'_>, at: DomId) -> TCM<DataInfo> {
    let t = crate::rules::term::dom_type(tc, at);
    let b = crate::reduce::whnf(tc, t.term)?;
    if !b.blocker().is_never() {
        return crate::monad::base::pattern_violation(b.blocker());
    }
    let head = b.ignore();
    let Term::Def(d, es) = tc.st.terms.view(head) else {
        return crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        );
    };
    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Err(TCErr::NotImplemented(
            "splitting at a datatype applied to a projection",
        ));
    };
    // ```haskell
    // Def d [Apply phi] | Just d == mIsOne -> do
    //   xs <- liftTCM $ decomposeInterval =<< reduce (unArg phi)
    //   if null xs
    //      then return $ (IsData, d, mkSSet 0, [phi], [], [], NotHIT)
    //      else throw NotADatatype
    // ```
    // (`Coverage.hs:763-767`).  `IsOne φ` is a datatype with no constructors
    // exactly when `φ` has no satisfying face (`decomposeInterval` returns no
    // conjunct, e.g. `φ = i0`), which is what lets an absurd lambda
    // `λ { () }` check at `Partial i0 A`.  Any other `φ` — `i1`, a variable,
    // a disjunction — is not splittable, as upstream.
    if tc.st.cubical_names().is_one == Some(d) && args.len() == 1 {
        let phi = crate::reduce::whnf(tc, args[0].1)?.ignore();
        let xs = crate::conversion::cubical::decompose_interval_consistent(tc, phi)?;
        if xs.is_empty() {
            return Ok(DataInfo {
                kind: SplitTarget::IsData,
                name: d,
                pars: vec![phi],
                ixs: Vec::new(),
                cons: Vec::new(),
            });
        }
        return crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        );
    }
    let Some(def) = tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
        return crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        );
    };
    match &def.the_def {
        // `Def d [] | Just d == mInterval -> throw NotADatatype`
        // (`Coverage.hs:762`): `I` is a `BuiltinData`, and must not split.
        Defn::Datatype(_) if args.is_empty() && tc.st.cubical_names().interval == Some(d) => {
            crate::rules::generic_error(
                tc,
                "Cannot split on argument of non-datatype".to_string(),
            )
        }
        Defn::Datatype(dd) => {
            // A higher inductive type splits into its constructors, path
            // constructors as `ConP`s over `IApplyP`s (`compute_neighbourhood`);
            // [`compute_neighbourhoods`] adds the `hcomp` branch
            // (`computeHCompSplit`), and for an indexed one `cover` adds the
            // `transpX-D` branch (`createMissingIndexedClauses`), as for any
            // indexed family.
            let cons: Vec<QNameId> = dd.cons.to_vec();
            let n = (dd.n_pars as usize).min(args.len());
            let pars: Vec<TermId> = args[..n].iter().map(|(_, u)| *u).collect();
            let ixs: Vec<TermId> = args[n..].iter().map(|(_, u)| *u).collect();
            Ok(DataInfo {
                kind: SplitTarget::IsData,
                name: d,
                pars,
                ixs,
                cons,
            })
        }
        // `dataCons` is only complete once the definition is, so a bare
        // signature must never be read as "this type has no constructors".
        Defn::DataOrRecSig { .. } => Err(TCErr::NotImplemented(
            "splitting a datatype whose constructors have not been checked yet",
        )),
        // ```haskell
        // Record{recPars = np, recConHead = con, recInduction = i, recEtaEquality'}
        //   | i == Just CoInductive && ind /= CoInductive -> throw CoinductiveDatatype
        //   | otherwise -> return (IsRecord …, d, s, args, [], [conName con], NotHIT)
        // ```
        Defn::Record(rd) => {
            if rd.induction == Some(agda_syntax::common::Induction::CoInductive) {
                // Upstream's `CoinductiveDatatype`.  Forcing a coinductive
                // value is exactly what the guardedness checker's argument
                // says cannot happen, so this is a refusal and never an
                // approximation.  `rules/lhs.rs`'s `check_matching_allowed`
                // refuses the same shape one layer up and with a better
                // message, so in practice nothing reaches this line; it is
                // kept because upstream keeps it, and because a future path
                // that builds a record pattern without going through
                // `split_con` must not be able to split a `Stream`.
                return Err(TCErr::NotImplemented(
                    "splitting a coinductive record (upstream reports \
                     CoinductiveDatatype; Rules/LHS.hs's checkMatchingAllowed \
                     normally refuses this before coverage runs)",
                ));
            }
            let con = tc.st.terms.con_head(rd.con_head).name;
            // "`pars = mustAllApplyElims es`, no indices": *every* argument is
            // a parameter.  `n_pars` is not consulted, because a record has no
            // indices for the remainder to be.
            let pars: Vec<TermId> = args.iter().map(|(_, u)| *u).collect();
            Ok(DataInfo {
                kind: SplitTarget::IsRecord,
                name: d,
                pars,
                ixs: Vec::new(),
                cons: vec![con],
            })
        }
        Defn::AbstractDefn(_) => Err(TCErr::NotImplemented(
            "splitting an abstract datatype (needs the abstract-mode machinery)",
        )),
        _ => crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        ),
    }
}

/* -------------------------------------------------------------------------- */
/* computeNeighbourhood                                                       */
/* -------------------------------------------------------------------------- */

/// `computeNeighbourhood delta1 n delta2 d pars ixs hix tel ps con`.
///
/// `Ok(None)` means the constructor is *refuted* by the indices, which is the
/// only licence to drop it from a covering.  See the module documentation.
#[allow(clippy::too_many_arguments)]
pub fn compute_neighbourhood(
    tc: &mut Tc<'_>,
    delta1: &Telescope,
    delta2: &Telescope,
    d: QNameId,
    pars: &[TermId],
    ixs: &[TermId],
    hix: u32,
    dom: DomId,
    ps: &[NamedArg<SplitPattern>],
    n: agda_utils::Symbol,
    c: QNameId,
) -> TCM<Option<(SplitClause, Option<super::indexed::UnifyEquiv>)>> {
    let make_case = tc.env.flags.make_case();
    let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    let a = crate::rules::term::dom_type(tc, dom);

    // `getConForm c`: the constructor head recorded when the constructor was
    // checked, with the name we were asked about.
    let Some(cdef) = tc.st.def_id(c).and_then(|i| tc.st.definition(i)) else {
        return crate::monad::base::impossible();
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return crate::monad::base::impossible();
    };
    let con = cd.src_con;
    let cty = cdef.ty.get();

    // The constructor's type at the data type's parameters.
    let Some(b) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, pars) else {
        return crate::monad::base::impossible();
    };

    // `(TelV gamma0 (El _ d), boundary) <- addContext delta1 $
    //    telViewPathBoundary (ctype `piApply` pars)` (`Coverage.hs:995`): a
    // path constructor's paths become interval binders with their endpoints,
    // which `telePatterns' … gamma boundary` turns into `IApplyP`s below.
    let d1 = delta1.clone();
    let (gamma0, ctarget, boundary) = tc.add_context_tele(&d1, |tc| {
        crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, b)
    })?;

    // "Andreas 2010-09-07 propagate relevance info to new vars /
    //  Andreas 2018-10-17 propagate modality": the variables a split binds are
    // no more usable than the thing that was split on.  Dropping this would
    // let a match on an erased or irrelevant argument hand out unrestricted
    // variables, which is a wrong accept with no symptom.
    let mut gamma = compose_modality_onto(tc, &info, &gamma0);
    // "Andreas, 2012-02-25 preserve name suggestion for recursive arguments
    // of constructor": `preserve (x, t@(El _ (Def d' _))) | d == d' = (n, t)`.
    // Names only, which only printing reads: `Cmd_make_case`'s split clauses
    // and `CoverageIssue`'s missing cases (`test/Fail/Issue708b`: `test (x ∷
    // x₁ ∷ x₂)`).  Done whatever the mode, as upstream does.
    {
        for e in gamma.entries.iter_mut() {
            let t = tc.st.terms.dom(e.dom).value;
            if matches!(tc.st.terms.view(t), Term::Def(d2, _) if d2 == d) {
                e.name = n;
            }
        }
    }
    let ng = gamma.len() as u32;

    // The constructor's own indices.
    let cixs: Vec<(ArgInfo, TermId)> = {
        let g = gamma.clone();
        let bt = tc.add_context_tele(&d1, |tc| {
            tc.add_context_tele(&g, |tc| crate::reduce::whnf(tc, ctarget.term))
        })?;
        let head = bt.ignore();
        let Term::Def(d2, es) = tc.st.terms.view(head) else {
            return Err(TCErr::NotImplemented(
                "a constructor whose target is not a datatype application",
            ));
        };
        if d2 != d {
            return crate::monad::base::impossible();
        }
        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
        let Some(args) = crate::conversion::all_apply_elims(&es) else {
            return Err(TCErr::NotImplemented(
                "a constructor target with a projection",
            ));
        };
        args[pars.len().min(args.len())..]
            .iter()
            .map(|(i, u)| (tc.st.terms.arg_info(*i).clone(), *u))
            .collect::<Vec<(ArgInfo, TermId)>>()
    };
    // `conIxs` with their `ArgInfo`s, for the message of a stuck
    // unification.
    let cixs_args = cixs;
    let cixs: Vec<TermId> = cixs_args.iter().map(|(_, u)| *u).collect();

    // Δ₁Γ, and the target's indices raised into it.
    let mut delta1_gamma = delta1.clone();
    delta1_gamma.entries.extend(gamma.entries.iter().copied());
    let given_ixs: Vec<TermId> = ixs
        .iter()
        .map(|u| crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, ng, *u))
        .collect();

    // The index telescope: `defType d `piApply` pars`, raised into Δ₁Γ.
    let dtype = {
        let Some(ddef) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
            return crate::monad::base::impossible();
        };
        let dty = ddef.ty.get();
        let Some(t) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, dty, pars) else {
            return crate::monad::base::impossible();
        };
        let rho = raise_s(&mut tc.st.terms, ng);
        (t, apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t))
    };
    let (dtype_d1, dtype) = dtype;

    // `dsort <- addContext delta1 $ reduce (getSort dtype)` and
    // `withKIfStrict` (`Coverage.hs:1031-1034`): splitting on a strict data
    // type turns K back on for the unifier's `Deletion` step.  The cohesion
    // update upstream applies to `dtel` first cannot change the sort.
    let (split_on_strict, dsort_is_type) = {
        let s = tc.add_context_tele(&d1, |tc| {
            crate::conversion::sorts::reduce_sort(tc, dtype_d1.sort)
        })?;
        let s = s.ignore();
        (
            crate::rules::lhs::unify::is_strict_data_sort(tc, s),
            matches!(tc.st.terms.view_sort(s), crate::syntax_internal::Sort::Univ(crate::syntax_internal::Univ::UType, _)),
        )
    };

    use crate::rules::lhs::unify::{split_forced, unify_indices, UnifyResult};
    // `forced = replicate (size delta1) NotForced ++! cforced`;
    // `flex = allFlexVars forced delta1Gamma` (`Coverage.hs:1014-1018`).
    let forced = split_forced(tc, con, delta1_gamma.len() - ng as usize);
    match unify_indices(tc, &delta1_gamma, dtype, &cixs, &given_ixs, split_on_strict, &forced)? {
        // The one licence to drop a constructor from a covering.
        UnifyResult::NoUnify(_) => Ok(None),
        // `UnifyBlocked block -> stuck (Just block) []` (`Coverage.hs:1063`):
        // `throwError $ UnificationStuck (Just block) …`, a `SplitError`, so a
        // `Left` that `cover`'s `altM1` steps past, that `checkEmptyType`
        // reads as `DontKnow`, and that, raised by `cover`'s final
        // `splitError`, `catchIlltypedPatternBlockedOnMeta` postpones on.
        UnifyResult::Blocked(bl) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::SplitError(
                crate::monad::base::SplitError::UnificationStuck(Some(bl)),
            ),
        ),
        UnifyResult::Stuck(why) => Err(TCErr::NotImplemented(why)),
        // A certified `UnifyStuck` is `Left (UnificationStuck …)` upstream
        // (`Coverage.hs:1057`).  Its one ported consumer is `checkEmptyType`
        // (`crate::empty`), which reads it as `DontKnow`; it recognises the
        // case by this exact reason.  Every other caller refuses on it.
        //
        // `stuck Nothing errs = throwError $ UnificationStuck Nothing
        // (conName con) (delta1 `abstract` gamma) conIxs givenIxs errs`: the
        // payload is kept for printing only while error rendering records,
        // for `cover`'s `splitError` to attach should this be the error it
        // raises ([`crate::error_pretty::stash_unification_stuck`]).
        UnifyResult::UnificationStuck(_, errs) => {
            let mut stashed = false;
            if let (Some(errs), true) = (errs, crate::error_pretty::recording(tc)) {
                // `givenIxs = raise (size gamma) ixs`, with the `ArgInfo`s
                // of `isDatatype`'s `ixs`: the arguments of the reduced
                // type of the split variable (`mustAllApplyElims es`).
                let infos = tc.add_context_tele(&d1, |tc| -> TCM<Option<Vec<ArgInfo>>> {
                    let b = crate::reduce::whnf(tc, a.term)?;
                    let head = b.ignore();
                    let Term::Def(_, es) = tc.st.terms.view(head) else {
                        return Ok(None);
                    };
                    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
                    let Some(args) = crate::conversion::all_apply_elims(&es) else {
                        return Ok(None);
                    };
                    Ok(Some(args.iter().map(|(i, _)| tc.st.terms.arg_info(*i).clone()).collect()))
                })?;
                if let Some(infos) = infos.filter(|i| i.len() >= given_ixs.len()) {
                    let skip = infos.len() - given_ixs.len();
                    let gixs: Vec<(ArgInfo, TermId)> =
                        infos.into_iter().skip(skip).zip(given_ixs.iter().copied()).collect();
                    let name = tc.st.terms.con_head(con).name;
                    crate::error_pretty::stash_unification_stuck(tc, name, &delta1_gamma, &cixs_args, &gixs, errs);
                    stashed = true;
                }
            }
            if !stashed {
                crate::error_pretty::stash_unification_stuck_none(tc);
            }
            Err(TCErr::NotImplemented(CERTIFIED_UNIFICATION_STUCK))
        }
        UnifyResult::Unifies {
            tel: delta1p,
            sigma: rho0,
            log,
        } => {
            // `tauInv <- getTauInv` and `unifyInfo` (`Coverage.hs:1066-1076`):
            //
            // ```haskell
            // unifyInfo | Type _ <- dsort, not $ null $ conIxs, Right (tau,leftInv) <- tauInv
            //           = TheInfo $ UE delta1Gamma delta1' eqTel … rho0 tau leftInv
            //           | otherwise = NoInfo
            // ```
            //
            // `getTauInv`'s guards: `SplitOnFlat` (a @♭ split), `SplitOnStrict`,
            // then `cubicalCompatible -> buildLeftInverse`; the log is kept
            // only under `--cubical-compatible`.
            //
            // `tauInv` itself does not depend on `dsort` or on there being a
            // `UnifyEquiv` to build: a `Left` other than `SplitOnStrict` is
            // reported whatever the sort (`Coverage.hs:1078-1084`):
            //
            // ```haskell
            // case tauInv of
            //   Right{} -> return ()
            //   Left SplitOnStrict -> return ()
            //   Left x -> whenM cubicalCompatibleOption $
            //     lift $ warning . UnsupportedIndexedMatch =<< prettyTCM x
            // ```
            //
            // With no indices `unifyIndices'` answers `Right` outright
            // (`Unify.hs:233`).  `SplitOnFlat` is `--flat-split`, out of scope.
            let (unify_info, no_left_inv) = match log {
                Some(log)
                    if !cixs.is_empty()
                        && !split_on_strict
                        && info.modality.cohesion != agda_syntax::common::Cohesion::Flat =>
                {
                    if !dsort_is_type {
                        // No `UnifyEquiv` is wanted; only what `tauInv` says
                        // without building anything.
                        (None, crate::rules::lhs::left_inverse::left_inverse_obstacle(tc, &log))
                    } else {
                        match crate::rules::lhs::left_inverse::build_left_inverse(tc, &log) {
                            Ok(Ok(left_inv)) => (
                                Some(super::indexed::UnifyEquiv {
                                    gamma: log.initial.var_tel.clone(),
                                    xtel: log.initial.eq_tel.clone(),
                                    left_inv,
                                }),
                                None,
                            ),
                            Ok(Err(why)) => {
                                if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
                                    eprintln!("LEFTINVDEBUG no left inverse: {why:?}");
                                }
                                (None, Some(why))
                            }
                            // This port's refusal inside the construction: no
                            // `UnifyEquiv`, as for an unported step (see
                            // `left_inverse`'s header).
                            Err(TCErr::NotImplemented(why)) => {
                                if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
                                    eprintln!("LEFTINVDEBUG refused: {why}");
                                }
                                (None, None)
                            }
                            Err(e) => return Err(e),
                        }
                    }
                }
                _ => (None, None),
            };
            if let Some(why) = &no_left_inv {
                crate::warning_pretty::unsupported_indexed_match(tc, why);
            }
            // `splitS |Γ| ρ₀`, first component: `Δ₁' ⊢ ρ₁ : Δ₁`.
            let rho1_p = crate::rules::lhs::unify::PatSubst::drop(ng, rho0.clone())?;
            let rho1 = SplitPatSubst::of_pat_subst(&rho1_p);
            // The type of the split position, in Δ₁'.
            let aprime = rho1.apply_type(tc, a)?;
            let mut cpi = crate::rules::lhs::unify::con_pattern_info(
                false,
                Some(Arg::new(info.clone(), aprime)),
            );
            // `ConP c cpi $ applySubst rho0 (telePatterns' … gamma boundary)`.
            let mut args = tele_split_patterns(tc, &gamma);
            for a in args.iter_mut() {
                if let Pattern::VarP(i, x) = &a.thing.thing {
                    if let Some((_, t, u)) = boundary.iter().find(|(k, _, _)| *k == x.index) {
                        a.thing.thing = Pattern::IApplyP(*i, *t, *u, x.clone());
                    }
                }
            }
            // "Andreas, 2017-09-03, issue #2729: remember that pattern was
            // generated by case split": `cpi = noConPatternInfo{ conPInfo =
            // PatternInfo PatOSplit [], conPRecord = True }`, the arguments
            // `mapArgInfo hiddenInserted . fmap (fmap setSplitArgOrigin)` and
            // named from `gamma0` (`tele2NamedArgs`).  Only the printer reads
            // any of it, so it is recorded for `Cmd_make_case` alone.
            if make_case {
                cpi.info = tc.st.terms.intern_pattern_info(crate::syntax_internal::PatternInfo {
                    origin: crate::syntax_internal::PatOrigin::PatOSplit,
                    as_names: Vec::new(),
                });
                cpi.record = true;
                for (a, e0) in args.iter_mut().zip(gamma0.entries.iter()) {
                    a.info.origin = if agda_syntax::common::visible(&a.info.hiding) {
                        agda_syntax::common::Origin::UserWritten
                    } else {
                        agda_syntax::common::Origin::Inserted
                    };
                    a.thing.name = Some(agda_syntax::common::WithOrigin::new(
                        agda_syntax::common::Origin::Inserted,
                        agda_syntax::common::Ranged::new(
                            agda_syntax::position::Range::None,
                            e0.name,
                        ),
                    ));
                    match &mut a.thing.thing {
                        Pattern::VarP(i, x) | Pattern::IApplyP(i, _, _, x) => {
                            *i = tc.st.terms.intern_pattern_info(crate::syntax_internal::PatternInfo {
                                origin: crate::syntax_internal::PatOrigin::PatOSplitArg(x.name),
                                as_names: Vec::new(),
                            });
                        }
                        _ => {}
                    }
                }
            }
            let args = SplitPatSubst::of_pat_subst(&rho0).apply_patterns(tc, &args)?;
            let conp = Pattern::ConP(con, cpi, args.into_boxed_slice());

            // ρ₃ = consS conp ρ₁ : Δ₁' ⊢ Δ₁(x:D)
            let rho3 = rho1.then_cons(conp);
            let delta2p = rho3.apply_tele(tc, delta2)?;
            let mut delta = delta1p;
            delta.entries.extend(delta2p.entries.iter().copied());
            // ρ = liftS |Δ₂| ρ₃ : Δ' ⊢ Δ₁(x:D)Δ₂
            let rho = rho3.then_lift(delta2.len() as u32);
            let pats = rho.apply_patterns(tc, ps)?;
            let _ = hix;
            Ok(Some((
                SplitClause {
                    tel: delta,
                    pats,
                    subst: rho,
                    // Fixed later by `fix_target_type`.
                    target: None,
                },
                unify_info,
            )))
        }
    }
}

/// `telViewUpTo (-1)`, reducing.  `crate::telescope::tele_view` does not
/// reduce, and a constructor's type may well be a definition that unfolds to a
/// function type.
pub fn pi_view(tc: &mut Tc<'_>, t0: Type) -> TCM<(Telescope, Type)> {
    let mut tel = Tele::empty();
    let mut t = t0;
    // The loop is bounded by the arity of the type.
    loop {
        let so_far = tel.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        let head = b.ignore();
        t = Type {
            sort: t.sort,
            term: head,
        };
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok((tel, t));
        };
        tel.extend(cod.name, dom);
        t = if cod.is_no_abs() {
            let rho = raise_s(&mut tc.st.terms, 1);
            apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
    }
}

/// `mapModality (composeModality m)` over a telescope.
fn compose_modality_onto(tc: &mut Tc<'_>, outer: &ArgInfo, tel: &Telescope) -> Telescope {
    let mut out = tel.clone();
    for e in out.entries.iter_mut() {
        let d = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        info.modality = agda_syntax::common::compose_modality(&outer.modality, &info.modality);
        let id = tc.st.terms.intern_arg_info(info);
        if id != d.info {
            let d2 = Dom { info: id, ..d };
            e.dom = tc.st.terms.alloc_dom(Tier::Scratch, d2);
        }
    }
    out
}

/// `telePatterns`, at [`SplitPattern`].
pub fn tele_split_patterns(tc: &mut Tc<'_>, tel: &Telescope) -> Vec<NamedArg<SplitPattern>> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar::new(e.name, (n - j - 1) as u32),
        );
        out.push(Arg::new(info, agda_syntax::common::unnamed(p)));
    }
    out
}

/* -------------------------------------------------------------------------- */
/* fixTargetType and insertTrailingArgs                                       */
/* -------------------------------------------------------------------------- */

/// `fixTargetType`: move the target type across the split's substitution, and
/// compose the constructor's quantity onto it.
///
/// The quantity half is not cosmetic.  Upstream:
///
/// ```haskell
/// SplitCon c -> getQuantity <$> getOriginalConstInfo c >>= \case
///   Quantity0{} -> return $ mapQuantity (composeQuantity q)
///   _           -> return id
/// ```
///
/// Matching an **erased constructor** makes the right-hand side erased, and
/// dropping that would check the right-hand side in a *more* permissive
/// modality than it is entitled to.  Nothing in this port reads the result
/// today (the right-hand side is checked by `Rules/Def`, which does not call
/// coverage), but the wrong direction of an omission here is the accepting
/// one, so it is done rather than documented as a hole.
///
/// Upstream's other branch — "do nothing if the split variable is itself
/// erased" — is unreachable: [`split_prime`] refuses an erased split variable
/// outright.
pub fn fix_target_type(
    tc: &mut Tc<'_>,
    sc: &mut SplitClause,
    tag: &SplitTag,
    target: DomId,
) -> TCM<()> {
    let d = sc.subst.apply_dom(tc, target)?;
    let SplitTag::SplitCon(c) = tag else {
        sc.target = Some(d);
        return Ok(());
    };
    // `getOriginalConstInfo` resolves through module copies; there is no copy
    // machinery here, so the definition is looked up directly.  A missing
    // definition leaves the quantity alone, which is the only direction that
    // can be wrong — and it cannot happen, because `is_datatype` got the name
    // out of a `DatatypeData` whose constructors have been checked.
    let Some(def) = tc.st.def_id(*c).and_then(|i| tc.st.definition(i)) else {
        sc.target = Some(d);
        return Ok(());
    };
    let q = def.modality.quantity.clone();
    if !agda_syntax::common::has_quantity0(&q) {
        sc.target = Some(d);
        return Ok(());
    }
    let dom = *tc.st.terms.dom(d);
    let mut info = tc.st.terms.arg_info(dom.info).clone();
    info.modality.quantity =
        agda_syntax::common::compose_quantity(&q, &info.modality.quantity);
    let id = tc.st.terms.intern_arg_info(info);
    sc.target = Some(if id == dom.info {
        d
    } else {
        tc.st.terms.alloc_dom(Tier::Scratch, Dom { info: id, ..dom })
    });
    Ok(())
}

/// `hiddenInserted`.  Agda issue #819: visible arguments must be
/// `UserWritten`, or they print as `_`.
fn hidden_inserted(info: &ArgInfo) -> ArgInfo {
    let mut out = info.clone();
    out.origin = if agda_syntax::common::visible(info) {
        agda_syntax::common::Origin::UserWritten
    } else {
        agda_syntax::common::Origin::Inserted
    };
    out
}

/// `insertTrailingArgs`: if the target is still a function type, introduce the
/// remaining arguments as pattern variables.
///
/// Returns the telescope of what was introduced (empty if nothing was).
pub fn insert_trailing_args(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
) -> TCM<(Telescope, SplitClause)> {
    if sc.target.is_some_and(|a| tc.st.terms.dom(a).tactic.is_some()) {
        // The interaction callers (`Interaction/MakeCase.hs:377` and
        // `isCovered`, `Coverage.hs:270`) still refuse past a `@tactic`
        // domain; the coverage checker's own callers use
        // [`insert_trailing_args_force`] with upstream's flag.
        return Err(TCErr::NotImplemented(
            "inserting trailing arguments past a @tactic domain",
        ));
    }
    insert_trailing_args_force(tc, sc, false)
}

/// `insertTrailingArgs force sc` (`Coverage.hs:824-855`):
///
/// ```haskell
/// caseMaybe target fallback $ \ a -> do
///   if isJust (domTactic a) && not force then fallback else do
///   …
///   newTarget = Just $ (if not (null tel) then a & dTactic .~ Nothing else a) $> b
/// ```
///
/// "Force insertion even when there is a 'domTactic'?": only
/// `trySplitRes (BlockedOnApply IsApply)` forces (`Coverage.hs:585`, #5712:
/// a clause with a user argument past the tactic field forces the
/// expansion); every other caller leaves a `@tactic` target alone.
pub fn insert_trailing_args_force(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    force: bool,
) -> TCM<(Telescope, SplitClause)> {
    let Some(a) = sc.target else {
        return Ok((Tele::empty(), sc.clone()));
    };
    if tc.st.terms.dom(a).tactic.is_some() && !force {
        return Ok((Tele::empty(), sc.clone()));
    }
    let at = crate::rules::term::dom_type(tc, a);
    let sctel = sc.tel.clone();
    let (tel, b) = tc.add_context_tele(&sctel, |tc| pi_view(tc, at))?;
    let n = tel.len() as u32;
    let dom_a = *tc.st.terms.dom(a);
    let new_target = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            sort: Some(b.sort),
            value: b.term,
            // `if not (null tel) then a & dTactic .~ Nothing else a`.
            tactic: if n == 0 { dom_a.tactic } else { None },
            ..dom_a
        },
    );
    if n == 0 {
        let mut sc2 = sc.clone();
        sc2.target = Some(new_target);
        return Ok((Tele::empty(), sc2));
    }
    // The new variables extend the telescope, so everything already in the
    // patterns has to be raised past them (Agda issue #1298: dot patterns!).
    let mut sctel2 = crate::telescope::raise_tele(&mut tc.st.terms, Tier::Scratch, n, &sc.tel);
    sctel2.entries.extend(tel.entries.iter().copied());
    let raised = SplitPatSubst::raise(n);
    let mut pats = raised.apply_patterns(tc, &sc.pats)?;
    // `teleNamedArgs tel`: for `Cmd_make_case` (the printer), as upstream
    // builds them — variables named `_` (`deBruijnVar`), arguments named after
    // the binders; the coverage checker keeps the variable names it has
    // always used, which are what its own messages print.
    let make_case = tc.env.flags.make_case();
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let var_name = if make_case { super::split_pattern::underscore() } else { e.name };
        let p = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar::new(var_name, (tel.len() - j - 1) as u32),
        );
        let mut np = agda_syntax::common::unnamed(p);
        if make_case {
            np.name = Some(agda_syntax::common::WithOrigin::new(
                agda_syntax::common::Origin::Inserted,
                agda_syntax::common::Ranged::new(agda_syntax::position::Range::None, e.name),
            ));
        }
        pats.push(Arg::new(hidden_inserted(&info), np));
    }
    Ok((
        tel,
        SplitClause {
            tel: sctel2,
            pats,
            // `wkS n`, not `liftS n`: the variables were added to the *new*
            // part of the telescope only.
            subst: sc.subst.clone().then_wk(n),
            target: Some(new_target),
        },
    ))
}

/// `splitResultPath f sc` (`Coverage.hs:1487`): if the target is a path type,
/// introduce its interval argument as an `IApplyP` pattern.
///
/// ```haskell
/// splitResultPath f sc@(SClause tel ps _ _ target) = do
///   caseMaybe target (return Nothing) $ \ t -> do
///     caseMaybeM (isPath (unDom t)) (return Nothing) $ \ _ -> do
///       (TelV i b, boundary) <- telViewUpToPathBoundary' 1 (unDom t)
///       let tel' = abstract tel i
///           rho  = raiseS 1
///           ps' = applySubst rho (scPats sc) ++! telePatterns i boundary
///           cps' = applySubst rho (scCheckpoints sc)
///           target' = Just $ b <$ t
///       return . Just $ SClause tel' ps' idS cps' target'
/// ```
///
/// The endpoints carried by the `IApplyP` are the path's, raised past the new
/// interval variable; they are what lets `reduceIApply` send `f … i0` to the
/// left endpoint.
pub fn split_result_path(tc: &mut Tc<'_>, sc: &SplitClause) -> TCM<Option<SplitClause>> {
    let Some(a) = sc.target else {
        return Ok(None);
    };
    let at = crate::rules::term::dom_type(tc, a);
    let sctel = sc.tel.clone();
    let red = tc.add_context_tele(&sctel, |tc| crate::reduce::reduce(tc, at.term))?;
    let pv = crate::monad::builtin::path_view(
        tc,
        Type {
            sort: at.sort,
            term: red,
        },
    );
    let crate::monad::builtin::PathView::PathType {
        sort,
        ty: (_, line),
        lhs: (_, x),
        rhs: (_, y),
        ..
    } = pv
    else {
        return Ok(None);
    };
    // `pathViewAsPi'`'s binder name: the line's own, or `"i"`.
    let name = match tc.st.terms.view(line) {
        Term::Lam(_, b) => b.name,
        _ => agda_utils::intern("i"),
    };
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let idom = crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), interval);
    let mut tel2 = sc.tel.clone();
    tel2.extend(name, idom);
    let rho = raise_s(&mut tc.st.terms, 1);
    let [x1, y1, line1] = [x, y, line]
        .map(|t| crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t));
    let sort1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
    let raised = SplitPatSubst::raise(1);
    let mut pats = raised.apply_patterns(tc, &sc.pats)?;
    pats.push(Arg::new(
        agda_syntax::common::default_arg_info(),
        agda_syntax::common::unnamed(Pattern::IApplyP(
            PatternInfoId(0),
            x1,
            y1,
            SplitPatVar::new(name, 0),
        )),
    ));
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let b = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        line1,
        &[crate::syntax_internal::Elim::Apply(info, v0)],
    );
    let dom_a = *tc.st.terms.dom(a);
    let target = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            sort: Some(sort1),
            value: b,
            ..dom_a
        },
    );
    Ok(Some(SplitClause {
        tel: tel2,
        pats,
        subst: SplitPatSubst::id(),
        target: Some(target),
    }))
}

/* -------------------------------------------------------------------------- */
/* lookupPatternVar                                                           */
/* -------------------------------------------------------------------------- */

/// `dbPatPerm`: the permutation from telescope order to pattern order, dot
/// patterns counted.
///
/// Iterative; the patterns are user-sized.
pub fn db_pat_perm(ps: &[NamedArg<DeBruijnPattern>]) -> Option<Permutation> {
    let mut ixs: Vec<Option<u32>> = Vec::new();
    // Depth-first, left to right.
    let mut work: Vec<&DeBruijnPattern> = ps.iter().map(|p| &p.thing.thing).rev().collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => ixs.push(Some(x.index)),
            Pattern::DotP(..) => ixs.push(None),
            Pattern::LitP(..) | Pattern::ProjP(..) => {}
            Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                for q in qs.iter().rev() {
                    work.push(&q.thing.thing);
                }
            }
        }
    }
    let n = ixs.iter().filter(|x| x.is_some()).count();
    let mut picks = Vec::with_capacity(n);
    // `forM (downFrom n) $ \i -> findIndex (Just i ==) ixs`.
    for i in (0..n).rev() {
        let j = ixs.iter().position(|x| *x == Some(i as u32))?;
        picks.push(j);
    }
    Some(Permutation::new(ixs.len(), picks))
}

/// `lookupPatternVar`: turn a de Bruijn index in the split clause telescope
/// into the argument position (from the left, dot patterns included) to split
/// at.
pub fn lookup_pattern_var(tc: &Tc<'_>, sc: &SplitClause, x: u32) -> TCM<SplitArg> {
    let size = sc.tel.len();
    let Some(k) = size.checked_sub(x as usize + 1) else {
        return Err(TCErr::NotImplemented(
            "a blocking variable outside the split clause telescope",
        ));
    };
    let dbp = from_split_patterns(&sc.pats);
    let Some(perm) = db_pat_perm(&dbp) else {
        return Err(TCErr::NotImplemented(
            "the split clause patterns do not form a permutation",
        ));
    };
    let Some(n) = perm.picks().get(k).copied() else {
        return Err(TCErr::NotImplemented(
            "a blocking variable with no pattern position",
        ));
    };
    let info = tc.st.terms.dom(sc.tel.entries[k].dom).info;
    Ok(SplitArg { info, arg: n as u32 })
}

/* -------------------------------------------------------------------------- */
/* splitStrategy                                                              */
/* -------------------------------------------------------------------------- */

/// `splitStrategy`: which blocking variable to try first.
///
/// Strict splits before lazy ones, and the last one tried is marked
/// overlapping so that the final attempt does not insist on a precomputed
/// cover and can therefore produce a decent error.
#[must_use]
pub fn split_strategy(bs: &[BlockingVar]) -> Vec<BlockingVar> {
    let (lazy, strict): (Vec<_>, Vec<_>) = bs.iter().cloned().partition(|b| b.lazy);
    let mut xs: Vec<BlockingVar> = strict;
    xs.extend(lazy);
    if let Some(last) = xs.last_mut() {
        last.overlap = true;
    }
    xs
}

/* -------------------------------------------------------------------------- */
/* split and split'                                                           */
/* -------------------------------------------------------------------------- */

/// The reason a split refuses with when the unifier certifies upstream's
/// `UnificationStuck` (see the `UnifyResult::UnificationStuck` arm of the
/// constructor split).  `crate::empty` compares against it to tell that case
/// from every other refusal.
pub const CERTIFIED_UNIFICATION_STUCK: &str =
    "coverage split: index unification is stuck, as upstream's is (UnificationStuck)";

/// `split ind allowPartialCover sc x`.
///
/// Upstream's `blendInAbsurdClause` turns the "absurd" answer into an *empty*
/// covering.  That is kept, because [`super::cover`] reads an empty covering
/// as "this branch is unreachable"; see [`Covering::clauses`] for why that is
/// sound.
pub fn split(
    tc: &mut Tc<'_>,
    allow_partial_cover: AllowPartialCover,
    sc: &SplitClause,
    x: &BlockingVar,
) -> TCM<Covering> {
    let n = lookup_pattern_var(tc, sc, x.var)?;
    match split_prime(
        tc,
        CheckEmpty::NoCheckEmpty,
        allow_partial_cover,
        InsertTrailing::DoInsertTrailing,
        sc,
        x,
    )? {
        Ok(cov) => Ok(cov),
        Err(_absurd) => Ok(Covering {
            split_arg: n,
            clauses: Vec::new(),
            infos: Vec::new(),
            hcomp_obligation: None,
        }),
    }
}

/// `split'`.
///
/// `Err(SplitClause)` is upstream's `Right (Left sc)`: the split variable's
/// type has no valid constructors, so the clause is absurd.
#[allow(clippy::type_complexity)]
pub fn split_prime(
    tc: &mut Tc<'_>,
    check_empty: CheckEmpty,
    allow_partial_cover: AllowPartialCover,
    insert_trailing: InsertTrailing,
    sc: &SplitClause,
    bv: &BlockingVar,
) -> TCM<Result<Covering, SplitClause>> {
    let x = bv.var;
    let size = sc.tel.len();
    let Some(pos) = size.checked_sub(x as usize + 1) else {
        return Err(TCErr::NotImplemented(
            "a split variable outside the telescope",
        ));
    };
    let delta1 = Tele {
        entries: sc.tel.entries[..pos].to_vec(),
    };
    let dom = sc.tel.entries[pos].dom;
    let delta2 = Tele {
        entries: sc.tel.entries[pos + 1..].to_vec(),
    };

    // `usableRelevance` / `usableQuantity`.  Both are refusals, never
    // approximations: see the module documentation.
    let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    if !agda_syntax::common::usable_relevance(&info) {
        return Err(TCErr::NotImplemented(
            "splitting an irrelevant variable (needs Irrelevance.hs)",
        ));
    }
    if !agda_syntax::common::usable_quantity(&info) {
        return Err(TCErr::NotImplemented(
            "splitting an erased variable (needs upstream's ErasedDatatype rules)",
        ));
    }

    let a = crate::rules::term::dom_type(tc, dom);
    let d1 = delta1.clone();
    let asort = tc.add_context_tele(&d1, |tc| {
        crate::conversion::sorts::reduce_sort(tc, a.sort)
    })?;
    let asort = asort.ignore();
    // `checkSortOfSplitVar`'s `Just UType{} -> whenM isTwoLevelEnabled
    // checkFibrantSplit` arm.  `Coverage.hs:1438` is `inContextOfT $
    // checkSortOfSplitVar dr t' delta2 target` with `target = scTarget sc`, a
    // `Maybe (Dom Type)`.
    //
    // Upstream runs it at the *end* of `split'`, after the neighbourhoods and
    // after the "precomputed set of constructors does not cover all cases"
    // guard; this arm still runs here, where it always has.  The orders
    // differ on an absurd split (`numMatching == 0` returns before upstream's
    // check), where this one can only reject more.  The `Prop` arm is placed
    // at upstream's position, below: an absurd match on an empty proposition
    // into `Set` (`f : ⊥ₚ → Nat; f ()`) is accepted upstream and must not be
    // sort-checked.
    //
    // `dr` is upstream's, recovered the way `mkDR` builds it: from
    // `isDataOrRecordType` on the split variable's own type.  A type that is
    // neither leaves the whole check out, which is the same verdict the
    // caller reaches a few lines later anyway.
    {
        let d1c = delta1.clone();
        let dr = tc
            .add_context_tele(&d1c, |tc| crate::rules::lhs::is_data_or_record_type(tc, a))?
            .map(|(dr, ..)| dr);
        if let Some(dr) = dr {
            let target = sc.target.map(|d| crate::rules::term::dom_type(tc, d));
            let tel = sc.tel.clone();
            let d2 = delta2.clone();
            crate::rules::lhs::check_fibrant_split(
                tc,
                dr,
                asort,
                &tel,
                &d2,
                target,
            )?;
        }
    }

    // `cons <- case checkEmpty of CheckEmpty -> ifM (inContextOfT $
    // isEmptyType $ unDom t) (pure []) (pure cons')`, after `isDatatype`:
    // no constructor survives, so `numMatching` is 0 and the clause is absurd.
    if check_empty == CheckEmpty::CheckEmpty && !(bv.cons.is_empty() && !bv.lits.is_empty()) {
        let d1c = delta1.clone();
        tc.add_context_tele(&d1c, |tc| is_datatype(tc, dom))?;
        let empty = tc.add_context_tele(&d1c, |tc| crate::empty::is_empty_type(tc, a))?;
        if empty {
            return Ok(Err(absurd_split_clause(tc, sc, x)?));
        }
    }

    // Either a constructor split or a literal one.
    let (num_matching, mut ns, infos, hcomp_obligation) = if bv.cons.is_empty() && !bv.lits.is_empty() {
        let (n, ns) = compute_lit_neighbourhoods(tc, sc, &delta1, dom, &delta2, x, &bv.lits)?;
        (n, ns, Vec::new(), None)
    } else {
        compute_neighbourhoods(tc, sc, &delta1, dom, &delta2, x, insert_trailing)?
    };

    // `fixTargetType`.
    if let Some(target) = sc.target {
        for (tag, c) in ns.iter_mut() {
            fix_target_type(tc, c, &tag.clone(), target)?;
        }
    }

    // `insertTrailingArgs`.
    if insert_trailing == InsertTrailing::DoInsertTrailing {
        for (_, c) in ns.iter_mut() {
            let (_, c2) = insert_trailing_args_force(tc, c, false)?;
            *c = c2;
        }
    }

    if num_matching == 0 {
        return Ok(Err(absurd_split_clause(tc, sc, x)?));
    }

    // Agda issue #2594: fail if the constructor set the clauses mention does
    // not cover all of the data type's constructors — unless partial covering
    // is explicitly allowed, which is the second attempt `cover` makes so that
    // the error names the missing case rather than the split.
    if allow_partial_cover == AllowPartialCover::NoAllowPartialCover && !bv.overlap {
        let mut all: Vec<SplitTag> = bv
            .cons
            .iter()
            .map(|c| SplitTag::SplitCon(tc.st.terms.con_head(*c).name))
            .collect();
        all.extend(bv.lits.iter().map(|l| SplitTag::SplitLit(*l)));
        // "clauses for hcomp will be automatically generated."
        if let Some(hq) = crate::monad::builtin::get_primitive_name(tc.st, agda_syntax::builtin::PrimitiveId::PrimHComp) {
            all.push(SplitTag::SplitCon(hq));
        }
        // ```haskell
        // when (allowPartialCover == NoAllowPartialCover && not overlap) $
        //   for_ ns $ \(tag, (sc, _)) -> do
        //     unless (tag `Set.member` all_tags) $ do
        //       isImpossibleClause <- isEmptyTel $ scTel sc
        //       unless isImpossibleClause $ do
        //         throwError (GenericSplitError "precomputed set of constructors does not cover all cases")
        // ```
        // (`Coverage.hs:1426-1435`).  A neighbourhood the clauses do not
        // mention is let through when its telescope is empty: the branch is
        // impossible, and `cover` later infers its absurd clause.  This
        // decides the *split order*, not just the error: when the guard fires
        // on one blocking variable, `cover` moves on to the next one, so
        // `≤-trans {suc k} {zero}` (ccl `Cubical.Data.Nat.Order.Recursive`)
        // was split on `n` instead of `m`, leaving a missing case whose
        // telescope (`suc k ≤ m`, `m ≤ zero`) is not empty: a CoverageIssue
        // where `agda` accepts.
        //
        // The emptiness check cannot cycle: it splits with the
        // `BlockingVar`'s `overlap` set (`splitLast`'s `BlockingVar 0 [] []
        // True False`), so it never reaches this guard; the nesting is one
        // level deep.
        //
        // `isEmptyTel` is `isRight <$> checkEmptyTel`.  Only a positive
        // "empty" lets the branch through.  `Fail` and `DontKnow` are
        // upstream's `False`, the error below.  What this port *refuses* to
        // decide, or an error thrown inside the check (which upstream
        // propagates out of `cover`), is a refusal here: reading it as
        // `False` would let `cover` quietly pick a different split order, and
        // so a different case tree, from upstream's.
        for (tag, c) in &ns {
            if !all.contains(tag) {
                let tel = c.tel.clone();
                let r = tc.in_top_context(|tc| crate::empty::check_empty_tel(tc, &tel));
                let empty = match r {
                    Ok(Ok(())) => true,
                    Ok(Err(crate::empty::NonEmpty::Fail | crate::empty::NonEmpty::DontKnow(_))) => false,
                    Ok(Err(crate::empty::NonEmpty::Refuse(why))) => {
                        return Err(TCErr::NotImplemented(why))
                    }
                    Err(e @ TCErr::NotImplemented(_)) => return Err(e),
                    Err(_) => {
                        return Err(TCErr::NotImplemented(
                            "an error inside isEmptyTel in split's precomputed-cover \
                             guard (Coverage.hs:1429), which upstream propagates out of cover",
                        ))
                    }
                };
                if !empty {
                    return crate::rules::generic_error(
                        tc,
                        "precomputed set of constructors does not cover all cases".to_string(),
                    );
                }
            }
        }
    }

    // `let t' = set lensSort s $ unDom t
    //  liftTCM $ inContextOfT $ checkSortOfSplitVar dr t' delta2 target`
    // (`Coverage.hs:1437`), its `Just UProp{}` arm, at upstream's position:
    // after the absurd return and the partial-cover guard.
    {
        let d1c = delta1.clone();
        let r = tc.add_context_tele(&d1c, |tc| crate::rules::lhs::is_data_or_record_type(tc, a))?;
        match r {
            Some((dr, d, ..)) => {
                let target = sc.target.map(|t| crate::rules::term::dom_type(tc, t));
                let tel = sc.tel.clone();
                crate::rules::lhs::check_prop_split(tc, dr, d, asort, &tel, target)?;
            }
            // A literal split (`computeLitNeighborhoods` reports `IsData` with
            // sort `mkType 0`, never `Prop`), or a type the neighbourhoods
            // above already classified some other way.  Neither is a `Prop`
            // split unless the variable's own sort says so, and then refuse.
            None => {
                if tc.st.terms.view_sort(asort).is_prop() {
                    return Err(TCErr::NotImplemented(
                        "splitting a Prop-sorted variable whose type is not a \
                         data or record type (checkSortOfSplitVar)",
                    ));
                }
            }
        }
    }

    let split_arg = lookup_pattern_var(tc, sc, x)?;
    Ok(Ok(Covering {
        split_arg,
        clauses: ns,
        infos,
        hcomp_obligation,
    }))
}

/// `split'`'s `numMatching == 0` arm: the type has no inhabitants, so the
/// clause is absurd.  `absurdp = VarP (PatternInfo PatOAbsurd []) $
/// SplitPatVar underscore 0 []`.
///
/// The `PatOAbsurd` origin is recorded for `Cmd_make_case` only (`eMakeCase`),
/// the one reader; coverage checking keeps the default pattern info it has
/// always built.
fn absurd_split_clause(tc: &mut Tc<'_>, sc: &SplitClause, x: u32) -> TCM<SplitClause> {
    let absurdp = if tc.env.flags.make_case() {
        let i = tc.st.terms.intern_pattern_info(crate::syntax_internal::PatternInfo {
            origin: crate::syntax_internal::PatOrigin::PatOAbsurd,
            as_names: Vec::new(),
        });
        Pattern::VarP(i, SplitPatVar::new(super::split_pattern::underscore(), 0))
    } else {
        super::split_pattern::var_pat(0)
    };
    let rho = SplitPatSubst::raise(1).then_cons(absurdp).then_lift(x);
    let pats = rho.apply_patterns(tc, &sc.pats)?;
    Ok(SplitClause {
        tel: sc.tel.clone(),
        pats,
        // `__IMPOSSIBLE__` upstream: not used.  The identity is the harmless
        // stand-in, and nothing downstream reads it.
        subst: SplitPatSubst::id(),
        target: None,
    })
}

/// The constructor half of `split'`'s `computeNeighborhoods`.
///
/// # `--cubical-compatible` adds an `hcomp` branch, which this port does not build
///
/// Upstream's closure does not stop at the constructors:
///
/// ```haskell
/// hcompsc <- if isFib && (isHIT == YesHIT || not (null ixs))
///                     && not (null mns) && inserttrailing == DoInsertTrailing
///            then computeHCompSplit delta1 n delta2 d pars ixs x tel ps cps
///            else return Nothing
/// ...
/// ns ++ catMaybes [hcompsc | not (null ns)]
/// ```
///
/// and `computeHCompSplit` (`Coverage.hs:906`) opens with
/// `withK <- not <$> cubicalCompatibleOption; if withK then return Nothing`.
/// So under `--cubical-compatible` — which `--cubical` implies — splitting a
/// **fibrant higher or indexed** family produces one extra split branch, tagged
/// with `primHComp`, which `cover` then feeds to
/// `createMissingHCompClause`/`createMissingIndexedClauses`
/// (`Coverage/Cubical.hs`, which also reads `dataTranspIx`).  Those clauses
/// are not built; only whether upstream could build them is checked (the
/// comment at the call below, and [`hcomp_clause_obligation`]).
fn compute_neighbourhoods(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    x: u32,
    insert_trailing: InsertTrailing,
) -> TCM<(
    usize,
    Vec<(SplitTag, SplitClause)>,
    Vec<(QNameId, super::indexed::UnifyEquiv)>,
    Option<HCompObligation>,
)> {
    let d1 = delta1.clone();
    let info = tc.add_context_tele(&d1, |tc| is_datatype(tc, dom))?;
    let mut ns: Vec<(SplitTag, SplitClause)> = Vec::with_capacity(info.cons.len());
    let mut infos: Vec<(QNameId, super::indexed::UnifyEquiv)> = Vec::new();
    for c in &info.cons {
        if let Some((sc2, ue)) = compute_neighbourhood(
            tc,
            delta1,
            delta2,
            info.name,
            &info.pars,
            &info.ixs,
            x,
            dom,
            &sc.pats,
            sc.tel.entries[delta1.len()].name,
            *c,
        )? {
            if let Some(ue) = ue {
                infos.push((*c, ue));
            }
            ns.push((SplitTag::SplitCon(*c), sc2));
        }
    }
    // **The one place `DataInfo::kind` changes a verdict.**
    //
    // An empty covering is read by [`super::cover`] as "this type has no
    // inhabitants, so this branch needs no clause" — the single place in the
    // coverage checker where an absence is success.  At a `data` type the two
    // routes to it are both sound (no constructors declared; every constructor
    // refuted by a genuine index clash).  At a *record* type neither route
    // exists: `cons` is the one `recConHead` and a record has no indices for
    // [`compute_neighbourhood`]'s unifier to clash on, so `ns` empty here is
    // not "the type is empty", it is "something above is wrong".  A record
    // whose field type is empty is still not itself refutable — it has a
    // constructor, and upstream does not refute it either.
    //
    // Refusing rather than asserting: the assertion would be a comment-level
    // safety property, and this file's own header is a list of those.
    if info.kind == SplitTarget::IsRecord && ns.is_empty() {
        return Err(TCErr::NotImplemented(
            "a record type whose sole constructor was dropped from the \
             covering; a record has no indices to be refuted by, so an empty \
             covering here would claim the record type is uninhabited",
        ));
    }
    // A higher inductive type or an indexed family: upstream adds the `hcomp`
    // branch here (`computeHCompSplit`, `isHIT == YesHIT || not (null ixs)`)
    // and `cover` fills it with `createMissingHCompClause`; for an indexed
    // family `createMissingIndexedClauses` adds `transpX-D` clauses too (when
    // the unifier built its equivalence).  Whether upstream *could* build
    // the `hcomp` clause is a verdict, [`hcomp_clause_obligation`], which
    // `cover` discharges where upstream calls `createMissingHCompClause`:
    // after `createMissingIndexedClauses`, whose own failures
    // (`CannotGenerateTransportClause`, `CannotGenerateHCompClause`) come
    // first.
    let mut obligation = None;
    if (!info.ixs.is_empty() || crate::rules::data::cons_of_hit_data(tc, info.name))
        && !ns.is_empty()
        && insert_trailing == InsertTrailing::DoInsertTrailing
        && tc.st.pragma_options().cubical_compatible_option()
    {
        // The obligation is `createMissingHCompClause`'s, which upstream
        // meets in `cover`, never in `splitLast`: an emptiness check
        // (`checkEmptyType`, whose split clause has `splitLast`'s dummy `Prop`
        // target) builds no `hcomp` clause, so it has no obligation either.
        // Checking that dummy target against `Type l` made every emptiness
        // check of an indexed family under --cubical-compatible fail with
        // `CannotCreateMissingClause` (interaction `Issue388`).
        if !is_split_last_target(tc, sc) {
            obligation = Some(HCompObligation {
                delta1: delta1.clone(),
                dom,
                delta2: delta2.clone(),
            });
        }
        // `ns ++ catMaybes [fmap … hcompsc | not (null ns)]`: the branch goes
        // after the constructors and is not counted among them.
        if let Some((hq, hsc)) =
            super::hcomp_clause::compute_hcomp_split(tc, delta1, delta2, dom, &sc.pats)?
        {
            let n = ns.len();
            ns.push((SplitTag::SplitCon(hq), hsc));
            return Ok((n, ns, infos, obligation));
        }
    }
    let n = ns.len();
    Ok((n, ns, infos, obligation))
}

/// The split a [`hcomp_clause_obligation`] is about: `Δ₁ (x : D) Δ₂`.
#[derive(Clone, Debug)]
pub struct HCompObligation {
    delta1: Telescope,
    dom: DomId,
    delta2: Telescope,
}

/// Discharge `cov`'s [`hcomp_clause_obligation`], for the split clause `sc`
/// it was split from: `cover`'s `createMissingHCompClause`
/// (`Coverage.hs:523-530`).
pub(crate) fn discharge_hcomp_obligation(tc: &mut Tc<'_>, sc: &SplitClause, ob: &HCompObligation) -> TCM<()> {
    hcomp_clause_obligation(tc, sc, &ob.delta1, ob.dom, &ob.delta2)
}

/// Is the split clause's target `splitLast`'s `__DUMMY_TERM_WITH__
/// "splitLastTarget"` (`Coverage.hs:1219`, made by `crate::empty`)?
fn is_split_last_target(tc: &mut Tc<'_>, sc: &SplitClause) -> bool {
    let Some(t) = sc.target else { return false };
    let v = tc.st.terms.dom(t).value;
    matches!(
        tc.st.terms.view(v),
        Term::Dummy(crate::syntax_internal::DummyKind::DummyNamed(s), _)
            if agda_utils::resolve(s) == "splitLastTarget"
    )
}

/// Would `createMissingHCompClause` (`Coverage/Cubical.hs:919`) succeed for
/// a split on a higher inductive type at `dom`?
///
/// The clause it builds for `f … (hcomp {φ} u u0) δ` is a `comp` over the
/// target along `hfill φ u u0 i`, after `trFillTel` transports δ along the
/// same line.  It fails -- `SplitError.CannotCreateMissingClause`, a type
/// error -- in exactly two places:
///
/// * `trFillTel'`/`transpSysTel'` over Δ (the telescope after the split
///   variable): an entry whose sort is `Prop` (issue #6060/#7535),
///   `PiSort`/`FunSort`/`UnivSort`/`MetaS`/`DefS`/`DummyS` is
///   `noTranspError`.
/// * `ty_level`: the target's sort must reduce to `Type l`; anything else is
///   "Cannot compose with type family".
///
/// Each entry is classified on its reduced sort.  `Type l` passes.  A type
/// that *is* the interval passes too: `IntervalUniv` takes the `l = Nothing`
/// branch, and `I` does not depend on the line, which is the condition that
/// branch checks.  `Prop` fails for certain.  Every other shape -- `SSet`,
/// `Setω`, a level or lock type, a stuck sort -- is refused (exit 86), since
/// its outcome turns on details (`noTranspSort`'s freeness test) this does
/// not reproduce; refusing is the over-rejecting direction.
///
/// `isFib` (the split variable's sort is fibrant) and `hasHComp dsort` (the
/// data type's sort is `Type l`) gate whether the branch exists at all; when
/// either fails there is no `hcomp` clause and nothing to check.
fn hcomp_clause_obligation(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
) -> TCM<()> {
    use crate::syntax_internal::{Sort, Univ};
    enum Verdict {
        Ok,
        Fail,
        Unknown,
    }
    fn classify(tc: &mut Tc<'_>, t: Type, allow_interval: bool) -> TCM<Verdict> {
        let s = crate::conversion::sorts::reduce_sort(tc, t.sort)?.ignore();
        Ok(match tc.st.terms.view_sort(s) {
            Sort::Univ(Univ::UType, _) => Verdict::Ok,
            Sort::Univ(Univ::UProp, _) | Sort::Inf(Univ::UProp, _) => Verdict::Fail,
            Sort::IntervalUniv if allow_interval => {
                let v = crate::reduce::reduce(tc, t.term)?;
                match tc.st.terms.view(v) {
                    Term::Def(q, _)
                        if tc.st.terms.spine(v).is_empty()
                            && tc.st.cubical_names().interval == Some(q) =>
                    {
                        Verdict::Ok
                    }
                    _ => Verdict::Unknown,
                }
            }
            _ => Verdict::Unknown,
        })
    }

    // `isFib <- isFibrant' t` and `hasHComp dsort`: the split variable's
    // type must be in `Type l`, or there is no `hcomp` branch.
    let d1 = delta1.clone();
    let a = crate::rules::term::dom_type(tc, dom);
    let fib = tc.add_context_tele(&d1, |tc| {
        let s = crate::conversion::sorts::reduce_sort(tc, a.sort)?.ignore();
        TCM::Ok(matches!(tc.st.terms.view_sort(s), Sort::Univ(Univ::UType, _)))
    })?;
    if !fib {
        return Ok(());
    }

    let mut verdicts: Vec<Verdict> = Vec::new();
    // Δ, each entry in Δ₁(x : D)Δ[..j].
    let mut ctx = delta1.clone();
    ctx.extend(agda_utils::intern("x"), dom);
    for e in &delta2.entries {
        let t = crate::rules::term::dom_type(tc, e.dom);
        let c = ctx.clone();
        let v = tc.add_context_tele(&c, |tc| classify(tc, t, true))?;
        verdicts.push(v);
        ctx.extend(e.name, e.dom);
    }
    // The target, in the split clause's own telescope.
    let Some(target) = sc.target else {
        return Err(TCErr::NotImplemented(
            "an hcomp clause for a split clause without a target type",
        ));
    };
    let tt = crate::rules::term::dom_type(tc, target);
    let tel = sc.tel.clone();
    let v = tc.add_context_tele(&tel, |tc| classify(tc, tt, false))?;
    verdicts.push(v);

    if verdicts.iter().any(|v| matches!(v, Verdict::Fail)) {
        return crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::SplitError(
                crate::monad::base::SplitError::CannotCreateMissingClause,
            ),
        );
    }
    if verdicts.iter().any(|v| matches!(v, Verdict::Unknown)) {
        return Err(TCErr::NotImplemented(
            "the hcomp clause of a split on a higher inductive type or an indexed family, where a type \
             to transport or compose is not in `Type l` (Coverage/Cubical.hs \
             createMissingHCompClause)",
        ));
    }
    Ok(())
}

/// The literal half: `computeLitNeighborhoods`.
///
/// One branch per literal the clauses mention, plus a catchall whose pattern
/// variable *records the excluded literals* — see
/// [`super::split_pattern`] for why that is load-bearing.
fn compute_lit_neighbourhoods(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    x: u32,
    lits: &[crate::syntax_internal::LitId],
) -> TCM<(usize, Vec<(SplitTag, SplitClause)>)> {
    // "check that the type of the variable is the type of the literals".
    let a = crate::rules::term::dom_type(tc, dom);
    let d1 = delta1.clone();
    let Some(first) = lits.first().copied() else {
        return crate::monad::base::impossible();
    };
    let l0 = tc.st.terms.literal(first).into_owned();
    let ok = tc.add_context_tele(&d1, |tc| {
        let lt = crate::monad::builtin::lit_type(tc, &l0)?;
        let r: Option<()> = crate::monad::base::try_speculative(tc, |tc| {
            crate::conversion::equal_type(tc, a, lt)
        })?;
        TCM::<bool>::Ok(r.is_some())
    })?;
    if !ok {
        return crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        );
    }

    let mut ns: Vec<(SplitTag, SplitClause)> = Vec::with_capacity(lits.len() + 1);
    for l in lits {
        // Δ₂[x := lit], and the patterns with `lit` plugged in.
        let lt = tc.st.terms.lit(Tier::Scratch, *l);
        let rho_t = crate::substitute::singleton_s(&mut tc.st.terms, lt);
        let delta2p =
            crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho_t, delta2);
        let mut delta = delta1.clone();
        delta.entries.extend(delta2p.entries.iter().copied());
        let rho = SplitPatSubst::id()
            .then_cons(Pattern::LitP(PatternInfoId(0), *l))
            .then_lift(x);
        let pats = rho.apply_patterns(tc, &sc.pats)?;
        ns.push((
            SplitTag::SplitLit(*l),
            SplitClause {
                tel: delta,
                pats,
                subst: rho,
                target: None,
            },
        ));
    }
    // The catchall.  The telescope is unchanged, and the variable remembers
    // every literal that has already been ruled out here.
    {
        let varp = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar {
                name: underscore(),
                index: 0,
                excluded_lits: lits.to_vec(),
            },
        );
        let rho = SplitPatSubst::raise(1).then_cons(varp).then_lift(x);
        let pats = rho.apply_patterns(tc, &sc.pats)?;
        ns.push((
            SplitTag::SplitCatchall,
            SplitClause {
                tel: sc.tel.clone(),
                pats,
                subst: rho,
                target: None,
            },
        ));
    }
    let n = ns.len();
    Ok((n, ns))
}



/* -------------------------------------------------------------------------- */
/* splitResultRecord                                                          */
/* -------------------------------------------------------------------------- */

/// `splitResultRecord f sc` (`Coverage.hs:1504`).
///
/// If the target type of `sc` is a record type, returns the covering set of
/// split clauses — `sc` extended by **every** valid projection pattern.
/// "Note that the empty set of split clauses is returned if the record has no
/// fields", which [`super::cover`] reads as "this branch needs no clause", and
/// which is right: a record with no fields has exactly one inhabitant.
///
/// # This is the function that makes a copattern definition a coverage obligation
///
/// [`crate::rules::lhs`]'s `split_rest` accepts one projection at a time and
/// says nothing about completeness.  The claim "this definition defines all of
/// the fields" is made *here*, by enumerating `_recFields` in full and
/// requiring every one of them to be covered.  A record with three fields and
/// two copattern clauses produces three branches, the third of which no clause
/// matches, which [`super::cover`] records as a missing clause and
/// `compile_clauses` turns into `[CoverageIssue]`.
///
/// The field list comes from
/// [`RecordData::fields`](crate::monad::state::RecordData::fields) and from
/// nowhere else — the same discipline [`is_datatype`]'s constructor list has,
/// and for the same reason: a field silently dropped here is a field the
/// definition never has to define.
///
/// # Deviation from the Haskell original
///
/// * **`fieldSub` is not built.**  Upstream substitutes the record's
///   parameters and the previous fields' values into `proj` before taking its
///   type, and says why: "Needs to be applied to potential tactic in proj."
///   This port's `_recFields` is `Arg QName`, not `Dom QName`, and carries no
///   tactic, so `applySubst fieldSub proj` is the identity on every value that
///   can be built here.  The *type* is instantiated by `piApply pargs`, which
///   is a separate step and is done.
/// * **`projOrigin` is fixed at `ProjPostfix`** rather than read from
///   `--postfix-projections`.  `agda-tc` has no `postfix_projections` field in
///   its [`PragmaOptions`](crate::monad::options::PragmaOptions), and the
///   origin is display-only: [`super::r#match`] compares projection patterns
///   by *name*, never by origin, and so does `reduce`'s case-tree walker.
///   `ProjPostfix` is Agda 2.9.0's default (`WithDefault<bool, True>`).
/// * Upstream's commented-out `strongRecord` check is left out, as upstream
///   leaves it out: "Andreas, 2018-06-09, issue #2170, we always have
///   irrelevant projections available on the lhs."
/// * **`Option` rather than upstream's `Either SplitError Covering`.**
///   Upstream distinguishes `CosplitNoTarget` (no target type at all) from
///   `CosplitNoRecordType` (a target that is not a record), and its
///   `splitError` prints which.  Here neither is printed and neither changes a
///   verdict — [`super::cover`]'s caller reports the whole split clause
///   missing on a final split and falls back to a variable split otherwise,
///   the same way for both — so an enum with two variants that no reader tells
///   apart would be two constructors with no consumer.  `None` is the pair.
///   These are deliberately **not** [`TCErr`]s either way: they are
///   well-defined negative answers, which is a different thing from "this port
///   cannot analyse it".
pub fn split_result_record(
    tc: &mut Tc<'_>,
    f: QNameId,
    sc: &SplitClause,
) -> TCM<Option<Covering>> {
    use agda_syntax::common::{Hiding, LensHiding, ProjOrigin};

    // `caseMaybe target (failure CosplitNoTarget)`.
    let Some(target) = sc.target else {
        return Ok(None);
    };
    let t = crate::rules::term::dom_type(tc, target);
    let sctel = sc.tel.clone();

    // `addContext tel $ isRecordType (unDom t)`.
    let rec = tc.add_context_tele(&sctel, |tc| {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Def(r, _) = tc.st.terms.view(head) else {
            return Ok(None);
        };
        let es: Vec<Elim> = tc.st.terms.spine(head).to_vec();
        let Some(vs) = crate::conversion::all_apply_elims(&es) else {
            return Ok(None);
        };
        let fs = match tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) {
            Some(def) => match &def.the_def {
                // `recFields`' `domTactic`, set from `ftel` (`Rules/Record.hs:169`
                // `setTactic`): read off the field half of `recTel`.
                Defn::Record(rd) => {
                    let off = rd.tel.len().saturating_sub(rd.fields.len());
                    let tacs: Vec<Option<TermId>> = (0..rd.fields.len())
                        .map(|i| {
                            rd.tel.entries.get(off + i).and_then(|e| tc.st.terms.dom(e.dom).tactic)
                        })
                        .collect();
                    (rd.fields.to_vec(), tacs, off)
                }
                _ => return Ok(None),
            },
            None => return Ok(None),
        };
        Ok::<_, TCErr>(Some((vs, fs.0, fs.1, fs.2)))
    })?;
    // `failure . CosplitNoRecordType =<< buildClosure (unDom t)`.
    let Some((vs, fs, tacs, npars)) = rec else {
        return Ok(None);
    };
    // `fieldSub` below pairs `vs` with the record telescope's parameters.
    if tacs.iter().any(Option::is_some) && vs.len() != npars {
        return Err(TCErr::NotImplemented(
            "a @tactic field of a record applied to a parameter count other than its \
             telescope's (splitResultRecord's fieldSub)",
        ));
    }

    // `let es = patternsToElims (fromSplitPatterns ps)` and
    // `self = defaultArg $ Def f [] `applyE` es`.  Note: module parameters are
    // part of `ps`.
    let dbp = from_split_patterns(&sc.pats);
    let self_ = tc.add_context_tele(&sctel, |tc| {
        let es = crate::rules::lhs::patterns_to_elims(tc, &dbp)?;
        Ok::<_, TCErr>(tc.st.terms.def(Tier::Scratch, f, &es))
    })?;

    // `let n = defaultArg $ permRange $ fromMaybe __IMPOSSIBLE__ $ dbPatPerm ...`
    //
    // "Andreas & James, 2013-11-19 includes the dot patterns!  See
    // test/succeed/CopatternsAndDotPatterns.agda for a case with dot patterns
    // and copatterns which fails for `n = size tel` with a broken case tree."
    let Some(perm) = db_pat_perm(&dbp) else {
        return Err(TCErr::NotImplemented(
            "the split clause patterns do not form a permutation (splitResultRecord)",
        ));
    };
    let split_arg = SplitArg {
        info: tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info()),
        arg: perm.range() as u32,
    };

    // `pargs = vs ++! [self]`.
    let mut pargs: Vec<TermId> = vs.iter().map(|(_, u)| *u).collect();
    pargs.push(self_);

    let dom_target = *tc.st.terms.dom(target);
    let mut clauses: Vec<(SplitTag, SplitClause)> = Vec::with_capacity(fs.len());
    // `fieldValues = for fs $ \ proj -> unArg self `applyE` [Proj ProjSystem (unDom proj)]`.
    let field_values: Vec<TermId> = fs
        .iter()
        .map(|p| {
            crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                self_,
                &[Elim::Proj(ProjOrigin::ProjSystem, p.thing)],
            )
        })
        .collect();
    for (k, (proj, tac)) in fs.iter().zip(tacs.iter()).enumerate() {
        // "Substitution for parameters and previous fields.  Needs to be
        // applied to potential tactic in proj.":
        // `fieldSub = reverse (map' unArg vs ++! prevFields) ++# EmptyS impossible`,
        // `proj' = applySubst fieldSub proj`.  The tactic is scoped over the
        // record telescope's parameters and the fields before this one.
        let tac: Option<TermId> = tac.map(|t| {
            let mut sub = crate::substitute::empty_s(&mut tc.st.terms);
            for u in vs.iter().map(|(_, u)| *u).chain(field_values[..k].iter().copied()) {
                sub = crate::substitute::cons_s(&mut tc.st.terms, u, sub);
            }
            crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, t)
        });
        let tac = &tac;
        let d = proj.thing;
        // `dType <- defType <$> getConstInfo (unDom proj)`.
        let Some(dty) = tc
            .st
            .def_id(d)
            .and_then(|i| tc.st.definition(i))
            .map(|x| x.ty.get())
        else {
            return Err(TCErr::NotImplemented(
                "a record field with no definition in the signature (splitResultRecord)",
            ));
        };
        // `target' = Just $ proj' $> dType `piApply` pargs`.
        let bty =
            tc.add_context_tele(&sctel, |tc| crate::telescope::pi_apply_m(tc, dty, &pargs))?;
        let Some(bty) = bty else {
            return Err(TCErr::NotImplemented(
                "a record field whose type is not a function type (splitResultRecord)",
            ));
        };
        // The new target's `Dom` decoration is the *field*'s, as upstream's
        // `proj' $> …` makes it, `domTactic` included (it is what makes a
        // missing tactic field `inferMissingClause`'s business, refused in
        // `cover`).  The old target's `is_finite`/`tactic` do not survive:
        // this is a different domain.
        let info_id = tc.st.terms.intern_arg_info(proj.info.clone());
        let new_target = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info: info_id,
                name: dom_target.name,
                is_finite: false,
                tactic: *tac,
                sort: Some(bty.sort),
                value: bty.term,
            },
        );
        // `projArg = fmap (Named Nothing . ProjP projOrigin) $ argFromDom $
        //  setHiding NotHidden proj`.  Always visible (issue #2287).
        let mut pinfo: ArgInfo = proj.info.clone();
        pinfo.set_hiding(Hiding::NotHidden);
        let mut pats = sc.pats.clone();
        pats.push(Arg::new(
            pinfo,
            agda_syntax::common::unnamed(Pattern::ProjP(ProjOrigin::ProjPostfix, d)),
        ));
        clauses.push((
            SplitTag::SplitCon(d),
            SplitClause {
                tel: sc.tel.clone(),
                pats,
                // `scSubst = idS`: nothing was substituted, so the previous
                // split's substitution must not be applied again (issue #1294).
                subst: SplitPatSubst::id(),
                target: Some(new_target),
            },
        ));
    }
    Ok(Some(Covering {
        split_arg,
        clauses,
        infos: Vec::new(),
        hcomp_obligation: None,
    }))
}
