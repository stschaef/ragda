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
/// Only `NoCheckEmpty` is implemented.  `CheckEmpty` exists upstream to break
/// the cycle between `split'` and `isEmptyType`, and it is reached only from
/// the interactive case splitter, which this port does not have.  Pruning
/// *fewer* constructors can only produce more branches to cover, so the
/// missing case is the over-rejecting one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckEmpty {
    NoCheckEmpty,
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
    let Term::Def(d, es) = tc.st.terms.term(head) else {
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
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return crate::rules::generic_error(
            tc,
            "Cannot split on argument of non-datatype".to_string(),
        );
    };
    match &def.the_def {
        Defn::Datatype(dd) => {
            if !dd.path_cons.is_empty() {
                return Err(TCErr::NotImplemented(
                    "splitting a higher inductive type (needs telViewPathBoundary)",
                ));
            }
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
    c: QNameId,
) -> TCM<Option<SplitClause>> {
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

    // `telViewPathBoundary`, minus the boundary: path constructors are refused
    // by `is_datatype` before we get here.
    let d1 = delta1.clone();
    let (gamma0, ctarget) = tc.add_context_tele(&d1, |tc| pi_view(tc, b))?;

    // "Andreas 2010-09-07 propagate relevance info to new vars /
    //  Andreas 2018-10-17 propagate modality": the variables a split binds are
    // no more usable than the thing that was split on.  Dropping this would
    // let a match on an erased or irrelevant argument hand out unrestricted
    // variables, which is a wrong accept with no symptom.
    let gamma = compose_modality_onto(tc, &info, &gamma0);
    let ng = gamma.len() as u32;

    // The constructor's own indices.
    let cixs: Vec<TermId> = {
        let g = gamma.clone();
        let bt = tc.add_context_tele(&d1, |tc| {
            tc.add_context_tele(&g, |tc| crate::reduce::whnf(tc, ctarget.term))
        })?;
        let head = bt.ignore();
        let Term::Def(d2, es) = tc.st.terms.term(head) else {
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
            .map(|(_, u)| *u)
            .collect()
    };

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
        apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t)
    };

    use crate::rules::lhs::unify::{has_forced_arguments, unify_indices, UnifyResult};
    // See `unify::has_forced_arguments`: the unifier's `Solution` step assumes
    // there are none.
    if has_forced_arguments(tc, con) {
        return Err(TCErr::NotImplemented(
            "splitting on a constructor with forced arguments (needs patternBindingForcedVars)",
        ));
    }
    match unify_indices(tc, &delta1_gamma, dtype, &cixs, &given_ixs)? {
        // The one licence to drop a constructor from a covering.
        UnifyResult::NoUnify => Ok(None),
        UnifyResult::Blocked(bl) => crate::monad::base::pattern_violation(bl),
        UnifyResult::Stuck(why) => Err(TCErr::NotImplemented(why)),
        UnifyResult::Unifies {
            tel: delta1p,
            sigma: rho0,
        } => {
            // `splitS |Γ| ρ₀`, first component: `Δ₁' ⊢ ρ₁ : Δ₁`.
            let rho1_p = crate::rules::lhs::unify::PatSubst::drop(ng, rho0.clone())?;
            let rho1 = SplitPatSubst::of_pat_subst(&rho1_p);
            // The type of the split position, in Δ₁'.
            let aprime = rho1.apply_type(tc, a)?;
            let cpi = crate::rules::lhs::unify::con_pattern_info(
                false,
                Some(Arg::new(info.clone(), aprime)),
            );
            // `ConP c cpi $ applySubst rho0 (telePatterns gamma)`.
            let args = tele_split_patterns(tc, &gamma);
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
            Ok(Some(SplitClause {
                tel: delta,
                pats,
                subst: rho,
                // Fixed later by `fix_target_type`.
                target: None,
            }))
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
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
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
    let Some(a) = sc.target else {
        return Ok((Tele::empty(), sc.clone()));
    };
    if tc.st.terms.dom(a).tactic.is_some() {
        // Upstream only forces insertion past a `@tactic` when asked to
        // (issue #5712), and the only caller that asks is the one that infers
        // a missing tactic clause, which is not ported.
        return Err(TCErr::NotImplemented(
            "inserting trailing arguments past a @tactic domain",
        ));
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
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar::new(e.name, (tel.len() - j - 1) as u32),
        );
        pats.push(Arg::new(
            hidden_inserted(&info),
            agda_syntax::common::unnamed(p),
        ));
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

/// `splitResultPath`: if the target is a path type, introduce its interval
/// variable as an `IApplyP` copattern.
///
/// ```haskell
/// splitResultPath f sc@(SClause tel ps _ _ target) = do
///   caseMaybe target (return Nothing) $ \ t -> do
///         caseMaybeM (isPath (unDom t)) (return Nothing) $ \ _ -> do
///                (TelV i b, boundary) <- telViewUpToPathBoundary' 1 (unDom t)
///                let tel' = abstract tel i
///                    rho  = raiseS 1
///                    ps' = applySubst rho (scPats sc) ++! telePatterns i boundary
///                    cps' = applySubst rho (scCheckpoints sc)
///                    target' = Just $ b <$ t
///                return . Just $ SClause tel' ps' idS cps' target'
/// ```
///
/// This is what lets the coverage checker follow a clause such as
/// `sym p i = p (~ i)` past the path in `y ≡ x`: without it, the match of
/// that clause against the split clause `sym p` blocks on an argument that
/// cannot be introduced by `insertTrailingArgs` (which only peels `Pi`), and
/// the checker has to give up.
///
/// # Deviation from the Haskell original
///
/// `isPath` and the view are run under `tel`, where the target lives.
/// Upstream runs them in the ambient context, relying on the reduction of a
/// path type's head never needing the local variables' types; adding the
/// context can only make the view more accurate.  `scCheckpoints` is not
/// represented in this port's `SplitClause`.
pub fn split_result_path(tc: &mut Tc<'_>, sc: &SplitClause) -> TCM<Option<SplitClause>> {
    let Some(t) = sc.target else {
        return Ok(None);
    };
    let at = crate::rules::term::dom_type(tc, t);
    let sctel = sc.tel.clone();
    let viewed = tc.add_context_tele(&sctel, |tc| {
        let b = crate::reduce::whnf(tc, at.term)?;
        let red = Type {
            sort: at.sort,
            term: b.ignore(),
        };
        if crate::telescope::path_view_as_pi_whnf(tc, red).is_none() {
            return Ok(None);
        }
        crate::telescope::tel_view_up_to_path_boundary_(tc, Some(1), red).map(Some)
    })?;
    let Some((i, b, boundary)) = viewed else {
        return Ok(None);
    };
    if i.len() != 1 || boundary.is_empty() {
        // `isPath` said yes, so the one-step view peels exactly the path.
        return crate::monad::base::impossible();
    }
    let mut tel2 = sc.tel.clone();
    tel2.entries.extend(i.entries.iter().copied());
    let mut pats = SplitPatSubst::raise(1).apply_patterns(tc, &sc.pats)?;
    for q in crate::telescope::tele_patterns(&tc.st.terms, &i, &boundary) {
        let info = q.info;
        let p = match q.thing.thing {
            Pattern::IApplyP(pi, x, y, v) => Pattern::IApplyP(pi, x, y, SplitPatVar::of_db(&v)),
            Pattern::VarP(pi, v) => Pattern::VarP(pi, SplitPatVar::of_db(&v)),
            _ => return crate::monad::base::impossible(),
        };
        pats.push(Arg::new(info, agda_syntax::common::unnamed(p)));
    }
    let dom_t = *tc.st.terms.dom(t);
    let target = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            sort: Some(b.sort),
            value: b.term,
            ..dom_t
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
    let CheckEmpty::NoCheckEmpty = check_empty;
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

    // `checkSortOfSplitVar`, conservatively: accepting a `Prop`-sorted split
    // wrongly is large elimination from a proposition, so the whole class is
    // refused rather than approximated.  `rules/lhs.rs`'s `split_con` does the
    // same and for the same reason.
    //
    // Upstream's `checkPropSplit` has one arm this refusal swallows —
    // `IsRecord InductionAndEta{recordInduction = Nothing} -> return ()`, i.e.
    // a record declared with neither `inductive` nor `coinductive` may be
    // split in `Prop`.  Widening to it would need `DataInfo::kind` *here*, but
    // the check runs before [`compute_neighbourhoods`] does and upstream's runs
    // after, so it would also need the order moved; and the direction of the
    // change is "accept more in `Prop`", which is the one direction this file
    // does not take on a guess.  Left refusing, and named so the next reader
    // knows it is a decision rather than an oversight.
    let a = crate::rules::term::dom_type(tc, dom);
    let d1 = delta1.clone();
    let asort = tc.add_context_tele(&d1, |tc| {
        crate::conversion::sorts::reduce_sort(tc, a.sort)
    })?;
    let asort = asort.ignore();
    if tc.st.terms.sort(asort).is_prop() {
        return Err(TCErr::NotImplemented(
            "splitting a Prop-sorted variable (needs checkSortOfSplitVar)",
        ));
    }
    // The other arm of the same `case`: `Just UType{} -> whenM
    // isTwoLevelEnabled checkFibrantSplit`.  `Coverage.hs:1438` is
    // `inContextOfT $ checkSortOfSplitVar dr t' delta2 target` with `target =
    // scTarget sc`, a `Maybe (Dom Type)`.
    //
    // Upstream runs it at the *end* of `split'`, after the neighbourhoods and
    // after the "precomputed set of constructors does not cover all cases"
    // guard; it runs here beside the `Prop` refusal instead, for the reason
    // the paragraph above gives -- that refusal is already out of upstream's
    // order and keeping the two arms of one `case` together is worth more than
    // matching an ordering that only decides which of two rejections is
    // reported first.  Both orders reject the same files.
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

    // Either a constructor split or a literal one.
    let (num_matching, mut ns) = if bv.cons.is_empty() && !bv.lits.is_empty() {
        compute_lit_neighbourhoods(tc, sc, &delta1, dom, &delta2, x, &bv.lits)?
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
            let (_, c2) = insert_trailing_args(tc, c)?;
            *c = c2;
        }
    }

    if num_matching == 0 {
        // The type has no inhabitants: the clause is absurd.  Upstream builds
        // an absurd pattern here; we build the same variable pattern it does,
        // with no `PatOAbsurd` origin because the `PatternInfo` table has no
        // writer (see `coverage/mod.rs`'s interface requests).
        let absurdp = super::split_pattern::var_pat(0);
        let rho = SplitPatSubst::raise(1).then_cons(absurdp).then_lift(x);
        let pats = rho.apply_patterns(tc, &sc.pats)?;
        return Ok(Err(SplitClause {
            tel: sc.tel.clone(),
            pats,
            // `__IMPOSSIBLE__` upstream: not used.  The identity is the
            // harmless stand-in, and nothing downstream reads it.
            subst: SplitPatSubst::id(),
            target: None,
        }));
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
        // Upstream also lets a neighbourhood through when `isEmptyTel (scTel sc)`
        // says the branch is impossible.  `isEmptyTel` lives in
        // `TypeChecking/Empty.hs`, which is not ported, so this port takes the
        // conservative reading — "not known to be impossible" — and complains.
        // That only ever costs a second attempt: `cover` immediately retries
        // with `YesAllowPartialCover`, which skips this check altogether and
        // reports the genuinely missing cases.  The *verdict* is the same
        // either way; this check only decides which error the user sees first.
        for (tag, _) in &ns {
            if !all.contains(tag) {
                return crate::rules::generic_error(
                    tc,
                    "precomputed set of constructors does not cover all cases".to_string(),
                );
            }
        }
    }

    let split_arg = lookup_pattern_var(tc, sc, x)?;
    Ok(Ok(Covering {
        split_arg,
        clauses: ns,
    }))
}

/// The constructor half of `split'`'s `computeNeighborhoods`.
///
/// # `--cubical-compatible` adds an `hcomp` branch, and this port refuses it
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
/// (`Coverage/Cubical.hs`, which also reads `dataTranspIx`).  None of that is
/// ported.
///
/// A missing branch in a covering is the **wrong-accept** direction — it is a
/// case the user never wrote and the checker never asks for — so it is refused
/// rather than skipped.  Two of upstream's four conditions are already
/// discharged elsewhere and are therefore not re-tested:
///
/// * `isHIT == YesHIT` cannot hold, because [`is_datatype`] refuses to split a
///   type with path constructors at all;
/// * `isFib` is not read.  `isFibrant'` is false for `Prop`, `SizeUniv`,
///   `LockUniv` and `IntervalUniv`, and [`split_prime`] has already refused a
///   `Prop`-sorted split variable; for the rest, refusing where upstream would
///   have found `hasHComp dsort == Nothing` (a sort that is not `Type ℓ`) is
///   the over-rejecting direction and costs only exit 86.
fn compute_neighbourhoods(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    x: u32,
    insert_trailing: InsertTrailing,
) -> TCM<(usize, Vec<(SplitTag, SplitClause)>)> {
    let d1 = delta1.clone();
    let info = tc.add_context_tele(&d1, |tc| is_datatype(tc, dom))?;
    let mut ns: Vec<(SplitTag, SplitClause)> = Vec::with_capacity(info.cons.len());
    for c in &info.cons {
        if let Some(sc2) = compute_neighbourhood(
            tc,
            delta1,
            delta2,
            info.name,
            &info.pars,
            &info.ixs,
            x,
            dom,
            &sc.pats,
            *c,
        )? {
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
    if !info.ixs.is_empty()
        && !ns.is_empty()
        && insert_trailing == InsertTrailing::DoInsertTrailing
        && tc.st.pragma_options().cubical_compatible_option()
    {
        return Err(TCErr::NotImplemented(
            "--cubical-compatible splitting an indexed family (Coverage.hs's \
             computeHCompSplit adds an hcomp branch to the covering, and \
             Coverage/Cubical.hs's createMissingHCompClause is not ported)",
        ));
    }
    let n = ns.len();
    Ok((n, ns))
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
    let l0 = tc.st.terms.literal(first).clone();
    let ok = tc.add_context_tele(&d1, |tc| {
        let lt = crate::monad::builtin::lit_type(tc, &l0)?;
        let r: Option<()> = crate::monad::base::try_speculative(tc, |tc| {
            crate::conversion::equal_type(tc, a, lt)
        });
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
        let Term::Def(r, _) = tc.st.terms.term(head) else {
            return Ok(None);
        };
        let es: Vec<Elim> = tc.st.terms.spine(head).to_vec();
        let Some(vs) = crate::conversion::all_apply_elims(&es) else {
            return Ok(None);
        };
        let fs = match tc.st.def_id(r).and_then(|i| tc.st.definition(i)) {
            Some(def) => match &def.the_def {
                Defn::Record(rd) => rd.fields.to_vec(),
                _ => return Ok(None),
            },
            None => return Ok(None),
        };
        Ok::<_, TCErr>(Some((vs, fs)))
    })?;
    // `failure . CosplitNoRecordType =<< buildClosure (unDom t)`.
    let Some((vs, fs)) = rec else {
        return Ok(None);
    };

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
    for proj in &fs {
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
        // `proj' $> …` makes it.  The old target's `is_finite`/`tactic` do not
        // survive: this is a different domain.
        let info_id = tc.st.terms.intern_arg_info(proj.info.clone());
        let new_target = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info: info_id,
                name: dom_target.name,
                is_finite: false,
                tactic: None,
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
    }))
}
