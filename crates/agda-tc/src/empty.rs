//! `Agda.TypeChecking.Empty`: `isEmptyType`, `ensureEmptyType` and
//! `checkEmptyTel`.
//!
//! An absurd pattern is an assertion that a type is empty, and accepting it at
//! an inhabited type is a proof of `⊥` from nothing — no later pass catches it.
//! Upstream answers the question with the coverage checker: it appends a fresh
//! variable `_ : t` to the context telescope and asks `splitLast` to split on
//! it; the type is empty exactly when the resulting covering has no clauses,
//! i.e. when every constructor was *refuted* by the unifier
//! (`Empty.hs:67-105`).  This port does the same through
//! [`crate::coverage::split::split`], whose own contract is that a constructor
//! is dropped only on a genuine `NoUnify`.
//!
//! # Where this port answers less than upstream
//!
//! Upstream's `ErrorNonEmpty` has three answers: `Fail` (not empty, report
//! `ShouldBeEmpty`), `FailBecause`, and `DontKnow` (blocked: postpone an
//! `IsEmpty` constraint).  This port has no `IsEmpty` constraint, so
//! `DontKnow` — and everything the splitter *refuses* rather than decides
//! (`NotImplemented`, a pattern violation) — becomes a `NotImplemented`
//! refusal.  The only route to "empty" is an empty covering or an
//! eta-record with a provably empty field, exactly upstream's two.
//!
//! # Recursion
//!
//! `checkEmptyType` and `checkEmptyTel` are mutually recursive upstream, once
//! per level of record nesting.  Here they are one worklist of
//! `(context extension, type)` items, so a deeply nested record does not grow
//! the Rust stack.

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{Blocker, Dom, NamedNameId, Tele, TeleEntry, Telescope, Term, Tier, Type};

/// `ErrorNonEmpty`, minus `FailBecause` (folded into [`NonEmpty::Fail`]: both
/// end as a rejection), and with this port's own refusals as a fourth answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NonEmpty {
    /// `Fail` / `FailBecause`: the type is (possibly) inhabited.
    Fail,
    /// `DontKnow b`: upstream's own "cannot decide yet", for exactly its two
    /// reasons — the type is blocked (`tryRecordType`'s `Blocked b`), or
    /// `splitLast` is `UnificationStuck` (certified as upstream's, see
    /// [`crate::rules::lhs::unify::UnifyResult::UnificationStuck`]), blocked
    /// on any meta of the telescope.  [`ensure_empty_type`] postpones it as an
    /// `IsEmpty` constraint.  The blocker may be `neverUnblock`; the
    /// constraint then stays unsolved and the module is rejected.
    DontKnow(Blocker),
    /// A split this port cannot perform, or a `DontKnow` it cannot attribute
    /// to upstream's reasons: a refusal.
    Refuse(&'static str),
}

impl NonEmpty {
    /// `ErrorNonEmpty`'s `Semigroup` (`Empty.hs:39`): `DontKnow` dominates
    /// `Fail`, and two `DontKnow`s wait for both.  A refusal dominates
    /// everything: a combined answer that leans on a refused item is not
    /// upstream's.
    fn combine(self, other: NonEmpty) -> NonEmpty {
        match (self, other) {
            (r @ NonEmpty::Refuse(_), _) | (_, r @ NonEmpty::Refuse(_)) => r,
            (NonEmpty::DontKnow(a), NonEmpty::DontKnow(b)) => NonEmpty::DontKnow(a.both(b)),
            (d @ NonEmpty::DontKnow(_), NonEmpty::Fail) | (NonEmpty::Fail, d @ NonEmpty::DontKnow(_)) => d,
            (NonEmpty::Fail, NonEmpty::Fail) => NonEmpty::Fail,
        }
    }
}

/// Upper bound on worklist items, so a (non-terminating) chain of eta-record
/// fields cannot spin forever.  Hitting it is a refusal.
const MAX_ITEMS: usize = 10_000;

/// `ensureEmptyType` (`Empty.hs:52`).
///
/// ```haskell
/// ensureEmptyType r t = caseEitherM (checkEmptyType r t) failure return
///   where
///   failure (DontKnow u)      = addConstraint u $ IsEmpty r t
///   failure (FailBecause err) = throwError err
///   failure Fail              = typeError $ ShouldBeEmpty t []
/// ```
///
/// `Fail` is upstream's `ShouldBeEmpty` type error.  `DontKnow u` posts the
/// `IsEmpty` constraint, which `constraints::solve_constraint` re-runs this
/// function on when `u` fires.  A constraint never discharged is left over at
/// the end of the declaration, and `rules::decl::check_solved` rejects it: the
/// absurd pattern is never taken on trust.  A refusal stays a refusal.
pub fn ensure_empty_type(tc: &mut Tc<'_>, r: crate::monad::base::RangeId, t: Type) -> TCM<()> {
    let answer = check_empty_type(tc, t)?;
    ensure_empty_answer(tc, None, r, t, answer)
}

/// `ensureEmptyType`'s `failure`, given `checkEmptyType`'s answer; a
/// constraint it posts (`IsEmpty r t`) is posted at `at` when given.
fn ensure_empty_answer(
    tc: &mut Tc<'_>,
    at: Option<crate::monad::base::CallRange>,
    r: crate::monad::base::RangeId,
    t: Type,
    answer: Result<(), NonEmpty>,
) -> TCM<()> {
    match answer {
        Ok(()) => Ok(()),
        Err(NonEmpty::DontKnow(u)) => {
            let t = tc.st.terms.promote_ty(t);
            let post = |tc: &mut Tc<'_>| {
                crate::constraints::add_constraint(tc, u, crate::monad::state::Constraint::IsEmpty(r, t))
            };
            match at {
                Some(at) => tc.trace_range(at, post),
                None => post(tc),
            }
        }
        Err(NonEmpty::Refuse(why)) => Err(TCErr::NotImplemented(why)),
        Err(NonEmpty::Fail) => {
            let t = tc.st.terms.promote_ty(t);
            crate::rules::type_error(tc, crate::monad::base::TypeError::ShouldBeEmpty(t))
        }
    }
}

/// [`ensure_empty_type`] for an absurd pattern at `r`: `ensureEmptyType r t`
/// keeps `r` for the `IsEmpty r t` constraint it may post (whose closure's
/// `envRange` is `r` too); a `ShouldBeEmpty` it raises is at the caller's
/// `envRange` (`getRange` of the `TCErr`).
pub fn ensure_empty_type_at(tc: &mut Tc<'_>, r: agda_syntax::position::Range, t: Type) -> TCM<()> {
    let answer = check_empty_type(tc, t)?;
    let rid = tc.st.side.intern_range(r.clone());
    ensure_empty_answer(tc, Some(crate::monad::base::CallRange::of(r)), rid, t, answer)
}

/// `isEmptyType` (`Empty.hs:61`): `isRight <$> checkEmptyType`.
///
/// Note this answers `false` for a `DontKnow`, as upstream does; a caller that
/// treats `false` as "proceed as if inhabited" is on the safe side.
pub fn is_empty_type(tc: &mut Tc<'_>, t: Type) -> TCM<bool> {
    Ok(check_empty_type(tc, t)?.is_ok())
}

/// `checkEmptyType` (`Empty.hs:71`), in the current context.
pub fn check_empty_type(tc: &mut Tc<'_>, t: Type) -> TCM<Result<(), NonEmpty>> {
    Ok(check_items(tc, vec![(0, Tele::empty(), t)])?.map(|_| ()))
}

/// `checkEmptyTel` (`Empty.hs:104`) without the index: is *some* type in `tel`
/// empty?  `tel` lives in the current context.
pub fn check_empty_tel(tc: &mut Tc<'_>, tel: &Telescope) -> TCM<Result<(), NonEmpty>> {
    Ok(check_empty_tel_index(tc, tel)?.map(|_| ()))
}

/// `checkEmptyTel` (`Empty.hs:104`): the index (0 = leftmost) of the first
/// entry of `tel` whose type is empty.
pub fn check_empty_tel_index(tc: &mut Tc<'_>, tel: &Telescope) -> TCM<Result<usize, NonEmpty>> {
    let items = tel_items(tc, &Tele::empty(), tel)
        .into_iter()
        .enumerate()
        .map(|(i, (ext, t))| (i, ext, t))
        .collect();
    check_items(tc, items)
}

/// One worklist item per entry of `tel`: entry `i`'s type, under `ext`
/// extended by entries `0..i` (`underAbstraction dom tel` in `checkEmptyTel`'s
/// `loop`).
fn tel_items(tc: &mut Tc<'_>, ext: &Telescope, tel: &Telescope) -> Vec<(Telescope, Type)> {
    let mut out = Vec::with_capacity(tel.len());
    let mut prefix = ext.clone();
    for e in &tel.entries {
        let ty = crate::rules::term::dom_type(tc, e.dom);
        out.push((prefix.clone(), ty));
        prefix.entries.push(*e);
    }
    out
}

/// What one item decided.
enum Step {
    Empty,
    NonEmpty(NonEmpty),
    /// An eta record: empty iff one of these (field) items is.
    Fields(Vec<(Telescope, Type)>),
}

/// `orEitherM` over a worklist: `Ok(())` as soon as any item is empty;
/// otherwise the combined `ErrorNonEmpty`, where `DontKnow` dominates `Fail`
/// (`Empty.hs:39`'s `Semigroup` instance).
/// Each item carries the index of the top-level telescope entry it came from
/// (an eta record's fields inherit their record's), which is what an empty
/// answer reports (`checkEmptyTel`'s `i <$`).
fn check_items(
    tc: &mut Tc<'_>,
    mut work: Vec<(usize, Telescope, Type)>,
) -> TCM<Result<usize, NonEmpty>> {
    // Left-to-right, as `orEitherM` and `checkEmptyTel`'s `loop` go.
    work.reverse();
    let mut acc = NonEmpty::Fail;
    let mut seen = 0usize;
    while let Some((idx, ext, t)) = work.pop() {
        seen += 1;
        if seen > MAX_ITEMS {
            return Ok(Err(NonEmpty::Refuse(
                "isEmptyType: too many nested eta-record fields",
            )));
        }
        let e2 = ext.clone();
        let step = tc.add_context_tele(&e2, |tc| check_one(tc, &ext, t))?;
        match step {
            Step::Empty => return Ok(Ok(idx)),
            Step::NonEmpty(d) => acc = acc.combine(d),
            Step::Fields(mut items) => {
                items.reverse();
                work.extend(items.into_iter().map(|(e, t)| (idx, e, t)));
            }
        }
    }
    Ok(Err(acc))
}

/// One `checkEmptyType` step, in the context the item lives in (`ext` has
/// already been added; it is passed so field items can extend it).
fn check_one(tc: &mut Tc<'_>, ext: &Telescope, t: Type) -> TCM<Step> {
    // `tryRecordType t`: whnf, and a blocked type is `DontKnow`.
    let b = crate::reduce::whnf(tc, t.term)?;
    // `Left (Blocked b t) -> return $ Left (DontKnow b)`.
    let blocker = b.blocker();
    if !blocker.is_never() {
        return Ok(Step::NonEmpty(NonEmpty::DontKnow(blocker)));
    }
    let head = b.ignore();
    if let Term::Def(d, es) = tc.st.terms.view(head) {
        // `isDatatype`'s `IsOne` arm (`Coverage.hs:763-767`), which upstream
        // reaches through `splitLast`: `IsOne φ` is a constructorless
        // datatype when `decomposeInterval φ` is empty (so `splitLast`
        // returns an empty covering and the type is empty), and
        // `NotADatatype` (a `Left`, so `Fail`) otherwise.  It is decided here
        // because this pre-filter would otherwise send a primitive head to
        // `Fail` before the splitter sees it; `coverage::split::is_datatype`
        // carries the same arm for the clause-coverage route.
        if tc.st.cubical_names().is_one == Some(d) {
            let es: Vec<crate::syntax_internal::Elim> =
                tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
            if let Some(args) = crate::conversion::all_apply_elims(&es) {
                if args.len() == 1 {
                    let phi = crate::reduce::whnf(tc, args[0].1)?.ignore();
                    if crate::conversion::cubical::decompose_interval_consistent(tc, phi)?.is_empty() {
                        return Ok(Step::Empty);
                    }
                }
            }
            return Ok(Step::NonEmpty(NonEmpty::Fail));
        }
        // `isDatatype`'s first arm, `Def d [] | Just d == mInterval -> throw
        // NotADatatype` (`Coverage.hs:762`), which `checkEmptyType` reads as
        // `Left _ -> return $ Left Fail` (`Empty.hs:94`).  `I` is a
        // `Datatype` in this port's signature, so without this arm it reached
        // `split_last`, whose `NotADatatype` propagates as an error: a
        // missing case whose telescope had an interval variable before an
        // empty one (`(i : I) (x : ⊥)`) was never found absurd, a wrong
        // `CoverageIssue` (cubical `Cubical.Data.Fin.Recursive.Properties`).
        if tc.st.cubical_names().interval == Some(d)
            && tc.st.terms.elims(Tier::of(head.raw()), es).is_empty()
        {
            return Ok(Step::NonEmpty(NonEmpty::Fail));
        }
        // `tryRecordType` and `isDatatype` both go through `getConstInfo`: an
        // `abstract` type hidden here is an `AbstractDefn` (handed to the
        // splitter below, which refuses it).
        let def = tc
            .st
            .def_id(d)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .map(|def| def.the_def.clone());
        match def.as_ref() {
            // `Right (r, pars, def)`: an eta record is empty iff one of its
            // fields is (`checkEmptyTel $ _recTel def `apply` pars`); a record
            // without eta is `Fail`.
            Some(Defn::Record(rd)) => {
                if !crate::conversion::is_eta_record(tc, d) {
                    return Ok(Step::NonEmpty(NonEmpty::Fail));
                }
                let con = tc.st.terms.con_head(rd.con_head).name;
                let es: Vec<crate::syntax_internal::Elim> =
                    tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
                let Some(args) = crate::conversion::all_apply_elims(&es) else {
                    return Ok(Step::NonEmpty(NonEmpty::Refuse(
                        "absurd pattern at a record type applied to a projection",
                    )));
                };
                let pars: Vec<_> = args.iter().map(|(_, u)| *u).collect();
                // `_recTel def `apply` pars` is the constructor type's
                // telescope at the parameters (`TelV recTel _ == telView'
                // recConType`).
                let Some(cty) = tc.st.def_id(con).and_then(|i| tc.st.definition(i)).map(|c| c.ty.get())
                else {
                    return crate::monad::base::impossible();
                };
                let Some(ct) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, &pars)
                else {
                    return crate::monad::base::impossible();
                };
                let (fields, _) = crate::coverage::split::pi_view(tc, ct)?;
                return Ok(Step::Fields(tel_items(tc, ext, &fields)));
            }
            // The previous port's whole answer, and still the cheap one: a
            // `data` type that declares no constructors.  Upstream reaches the
            // same verdict through `splitLast` (an empty covering), but the
            // split also runs this port's `Prop` refusals, which
            // upstream's `Prop`-sorted dummy target lets through here.
            Some(Defn::Datatype(dd)) if dd.cons.is_empty() && dd.path_cons.is_empty() => {
                return Ok(Step::Empty);
            }
            // Handed to the splitter, which refuses the signature-only and
            // abstract shapes itself.
            Some(Defn::Datatype(_) | Defn::DataOrRecSig { .. } | Defn::AbstractDefn(_)) => {}
            // `isDatatype`'s `NotADatatype`, a `Left` of `splitLast` and so
            // `Fail` (`Empty.hs:92`).  Decided here rather than read back off
            // the splitter's error, so that every *thrown* error out of the
            // splitter can propagate as upstream's does.
            _ => return Ok(Step::NonEmpty(NonEmpty::Fail)),
        }
    } else {
        return Ok(Step::NonEmpty(NonEmpty::Fail));
    }
    split_last(tc, t)
}

/// The non-record arm of `checkEmptyType`: split on a fresh last variable of
/// type `t` and see whether any constructor survives.
fn split_last(tc: &mut Tc<'_>, t: Type) -> TCM<Step> {
    // Upstream's `splitLast` passes a dummy `Prop` target (`Coverage.hs:1219`),
    // so that `checkSortOfSplitVar` lets a `Prop`-sorted split through and
    // runs the two-level fibrancy check against `Prop`.  Under `--two-level`
    // (and `--cubical`, which implies it) that check is `checkFibrantSplit`
    // (`Rules/LHS.hs:2114`): the target's sort `Prop` is fibrant
    // (`isFibrant'`, `Irrelevance.hs:425`, `univFibrancy UProp`), and Δ₂ is
    // empty because the split variable is the telescope's last.  So upstream
    // never rejects there, and neither does `rules::lhs::check_fibrant_split`
    // on the same target, which the splitter below runs.
    //
    // Upstream marks this "TODO 2ltt: allows (Empty_fib -> Empty_strict)
    // which is not conservative" (`Coverage.hs:1218`): an empty *fibrant*
    // type may be eliminated into a strict one by an absurd pattern.  That is
    // the installed `agda` 2.9.0's behaviour, which is the reference, so it is
    // ported as is (`scripts/empty-oracle`'s `AccTwoLevelFibToStrict`).
    //
    // (This was a blanket refusal under `--two-level` until the target was
    // ported; under `--cubical` it sent every inferred absurd clause to
    // `CoverageIssue`, ccl census 2026-10-29.)

    // `tel0 <- getContextTelescope; gamma = telToList tel0 ++ [(_ , t)]`.
    let mut gamma = tc.context_telescope();
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(t.sort),
            value: t.term,
        },
    );
    gamma.entries.push(TeleEntry {
        name: agda_utils::intern("_"),
        dom,
    });
    let pats = crate::coverage::split::tele_split_patterns(tc, &gamma);
    // `target = Just $ defaultDom $ El (mkProp 0) $ __DUMMY_TERM_WITH__
    // "splitLastTarget"` (`Coverage.hs:1219`).  Its only reader is
    // `checkSortOfSplitVar`: a `Prop` target is what lets `checkPropSplit` pass,
    // so that the emptiness of a *proposition* can be decided at all.  Without
    // it, `rules::lhs::check_prop_split` sees no target and raises
    // `SplitInProp` from inside an emptiness check.
    let target = {
        let l = tc.st.terms.closed_level(Tier::Scratch, 0);
        let s = tc
            .st
            .terms
            .univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UProp, l);
        let v = tc
            .st
            .terms
            .dummy(Tier::Scratch, agda_utils::intern("splitLastTarget"), &[]);
        tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value: v,
            },
        )
    };
    let sc = crate::coverage::split_clause::SplitClause {
        tel: gamma,
        pats,
        subst: crate::coverage::split_pattern::SplitPatSubst::id(),
        target: Some(target),
    };
    // `BlockingVar 0 [] [] True False`.
    let bv = crate::coverage::r#match::BlockingVar {
        var: 0,
        cons: Vec::new(),
        lits: Vec::new(),
        overlap: true,
        lazy: false,
    };
    // `dontAssignMetas $ splitLast Inductive tel ps`, over the *closed*
    // telescope Γ(_ : t): the splitter adds Δ₁ itself, so it runs in the top
    // context, as `coverage_check` does.
    let r = tc.in_top_context(|tc| {
        tc.scoped(
            |e| e.flags.set_assign_metas(false),
            |tc| {
                crate::coverage::split::split(
                    tc,
                    crate::coverage::split::AllowPartialCover::NoAllowPartialCover,
                    &sc,
                    &bv,
                )
            },
        )
    });
    // `Left UnificationStuck{}` covers both of upstream's forms: the
    // certified `UnifyStuck` (raised with this exact reason) and
    // `UnifyBlocked`'s `UnificationStuck (Just block)` (`Coverage.hs:1063`,
    // raised by `coverage::split` as the `SplitError` itself).
    let unification_stuck = match &r {
        Err(TCErr::NotImplemented(why)) => *why == crate::coverage::split::CERTIFIED_UNIFICATION_STUCK,
        Err(TCErr::TypeError(d)) => matches!(
            d.kind,
            crate::monad::base::TypeError::SplitError(
                crate::monad::base::SplitError::UnificationStuck(Some(_))
            )
        ),
        _ => false,
    };
    match r {
        // `if null ps then Right () else ShouldBeEmpty`.
        Ok(cov) if cov.clauses.is_empty() => Ok(Step::Empty),
        Ok(_) => Ok(Step::NonEmpty(NonEmpty::Fail)),
        // ```haskell
        // Left UnificationStuck{} -> do
        //   blocker <- unblockOnAnyMetaIn <$> instantiateFull tel
        //   return $ Left $ DontKnow blocker
        // ```
        //
        // Only a stuck unification the unifier *certifies* as upstream's, or
        // a blocked one, reaches this arm.  With no meta in the telescope the
        // blocker is `neverUnblock`, and the constraint is never discharged.
        Err(_) if unification_stuck => {
            let mut b = Blocker::never();
            for e in &sc.tel.entries {
                let ty = crate::rules::term::dom_type(tc, e.dom);
                let ty = crate::generalize::instantiate_full_ty(tc, ty)?;
                let bi =crate::meta_vars::unblock_on_any_meta_in_ty(tc, ty)?;
                b = b.either(bi);
            }
            Ok(Step::NonEmpty(NonEmpty::DontKnow(b)))
        }
        // Everything else this port's splitter declines to decide is a
        // refusal, never a `Fail` that a record-field search could step past
        // and never an `Empty`.
        Err(TCErr::NotImplemented(why)) => Ok(Step::NonEmpty(NonEmpty::Refuse(why))),
        Err(TCErr::PatternErr(_)) => Ok(Step::NonEmpty(NonEmpty::Refuse(
            "isEmptyType: the split is blocked on a meta (upstream postpones)",
        ))),
        // Any other error propagates.  Upstream's `NotADatatype` (a `Left`,
        // hence `Fail`) was decided before the split; what reaches here as a
        // type error is either thrown upstream too (`checkSortOfSplitVar`) or
        // a `SplitError` this port raises as an error.  Propagating it rejects
        // where upstream might answer `Fail` and keep searching other record
        // fields -- the over-rejecting direction.  Reading it as `Fail` would
        // let a later field's `Empty` win past an error upstream throws, which
        // is the accepting one.
        Err(e) => Err(e),
    }
}
