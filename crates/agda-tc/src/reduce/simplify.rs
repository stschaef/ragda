//! `Agda.TypeChecking.Reduce`'s `Simplify` (`Reduce.hs:1129-1196`): unfold a
//! definition only when the unfolding *simplifies*.
//!
//! ```haskell
//! instance Simplify Term where
//!   simplify' v = do
//!     v <- instantiate' v
//!     let iapp es m = ignoreBlocking <$> reduceIApply' (fmap notBlocked . simplify') (notBlocked <$> m) es
//!     case v of
//!       Def f vs   -> iapp vs $ do
//!         let keepGoing simp v = return (simp, notBlocked v)
//!         (simpl, v) <- unfoldDefinition' keepGoing (Def f []) f vs
//!         case simpl of
//!           YesSimplification -> simplifyBlocked' v -- Dangerous, but if @simpl@ then @v /= Def f vs@
//!           NoSimplification  -> Def f <$> simplify' vs
//!       MetaV x vs -> iapp vs $ MetaV x  <$> simplify' vs
//!       Con c ci vs-> iapp vs $ Con c ci <$> simplify' vs
//!       Sort s     -> Sort     <$> simplify' s
//!       Level l    -> levelTm  <$> simplify' l
//!       Pi a b     -> Pi       <$> simplify' a <*> simplify' b
//!       Lit l      -> return v
//!       Var i vs   -> iapp vs $ Var i    <$> simplify' vs
//!       Lam h v    -> Lam h    <$> simplify' v
//!       DontCare v -> dontCare <$> simplify' v
//!       Dummy{}    -> return v
//!
//! simplifyBlocked' (Blocked _ t)    = return t
//! simplifyBlocked' (NotBlocked _ t) = simplify' t
//! ```
//!
//! # Where the simplification flag comes from
//!
//! `unfoldDefinition'` (`Reduce.hs:713`) runs **one** `unfoldDefinitionStep`
//! and reports its `Simplification`.  A case-tree match reports
//! `YesSimplification` once it has split on a constructor, a literal, a
//! projection or a `DefP` head (`CompiledClause/Match.hs:179-195`'s
//! `performedSimplification`); a `Done` reached without one — an alias, a
//! module-application copy, a function that only binds variables, a
//! `PrimitiveSort` — reports `NoSimplification`, and `simplify` then keeps
//! `Def f` and simplifies only its arguments.  A primitive that fires reports
//! `YesSimplification` (`redReturn`), except `primComp` off `i1`
//! (`redReturnNoSimpl`, `Primitive/Cubical.hs:765`).
//!
//! The step runs on the one evaluator, [`Machine`], under a
//! [`TopMode::Simplify`] gate: the outermost unfolding stops at its `Done`
//! leaf (or its primitive's `redReturn`) instead of evaluating the result,
//! exactly as [`super::try_reduce_non_recursive_clause`]'s gate does for the
//! termination checker.  Arguments the match must inspect are still forced to
//! weak-head normal form by the machine, as `match'` forces them with
//! `unfoldCorecursionE`.  Batch reduction never sets the gate, and the only
//! state it adds to batch runs is the `MatchState::simpl` bit, written and
//! never read, so `whnf`, `reduce` and `normalise` are unchanged.
//!
//! # Deviations from the Haskell original
//!
//! * **Sorts and levels are returned as they are.**  Upstream's `Simplify
//!   Sort` and `Simplify Level` rebuild through `piSortM`/`funSortM`/
//!   `univSort`/`levelMax`; this port's [`super::normalise`] does not descend
//!   into a `Sort` or `Level` either, so `simplify` does what `normalise`
//!   does there and the two display modes agree with each other.  The
//!   display variants ([`simplify_display`], `normalise_display`) do treat
//!   a `Univ` sort's level and a `Level` term as upstream does.  A `Pi`'s
//!   domain and codomain *terms* are simplified; their sorts are kept.
//! * `Dummy` is returned as is, as upstream does (`Dummy{} -> return v`).
//! * The termination checker's `Done` guard (`couldBeRecursive mr &&
//!   defTerminationUnconfirmed`) is not repeated: [`super::may_unfold`]
//!   already refuses an unconfirmed function outright, as `whnf` does.
//!
//! # Iterative
//!
//! Like [`super::normalise`], the descent runs on an explicit job stack:
//! a simplified term's structure is not bounded by the source text.

use super::*;
use crate::conversion::cubical::IntervalView as IV;

/// `unfoldDefinition' keepGoing (Def f []) f es` with `keepGoing simp v =
/// return (simp, notBlocked v)` (`Reduce.hs:713-719`, called from
/// `Reduce.hs:1173`).
///
/// `Some((simpl, v))` is `YesReduction simpl v` (one step, unevaluated);
/// `None` is `NoReduction`, i.e. `(NoSimplification, _)`.
pub(crate) fn unfold_definition_step_simplify(
    tc: &mut Tc<'_>,
    f: QNameId,
    es: &[Elim],
) -> TCM<Option<(bool, TermId)>> {
    let mut mach = Machine::new();
    // A one-step machine with a gated top.
    mach.top = Some(TopGate {
        f,
        mode: TopMode::Simplify,
        reduct: None,
        simpl: false,
    });
    let spine = mach.slots_of(es, NIL_ENV);
    let base = mach.push_spine(&spine);
    // `unfoldDefinitionStep`, minus `reduceIApply`, which `simplify'` has
    // already run (`iapp`).
    let focus = mach.unfold_def(tc, f, base)?;
    mach.run_focus(tc, focus)?;
    Ok(mach.top.take().and_then(|g| g.reduct.map(|v| (g.simpl, v))))
}

/// `reduceIApply' (fmap notBlocked . simplify') d es` (`Reduce.hs:567`), the
/// part before `d`: the first `IApply x y r` whose `r` reduces (`reduceB'`)
/// to an endpoint gives `x`/`y` applied to the eliminations after it, to be
/// simplified in turn.  `None`: no endpoint fired, run `d`.
fn iapply_endpoint(tc: &mut Tc<'_>, es: &[Elim]) -> TCM<Option<TermId>> {
    for (idx, e) in es.iter().enumerate() {
        let Elim::IApply(x, y, r) = *e else { continue };
        let r = whnf(tc, r)?.ignore();
        let end = match crate::conversion::cubical::interval_view(tc, r) {
            IV::IZero => x,
            IV::IOne => y,
            _ => continue,
        };
        return match gated_apply(tc, end, &es[idx + 1..]) {
            Some(w) => Ok(Some(w)),
            None => Err(TCErr::NotImplemented(
                "a path endpoint eliminated by what cannot eliminate it",
            )),
        };
    }
    Ok(None)
}

/// `simplify`: `instance Simplify Term` (`Reduce.hs:1167`).  The result lives
/// in the scratch tier, as [`super::normalise`]'s does.
pub fn simplify(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    simplify_with(tc, t, false)
}

/// [`simplify`] for printing: the levels of the sorts and levels it meets
/// are simplified and `lzero`/`lsuc`/`_⊔_` decoded, as upstream's `Simplify
/// Sort`/`Simplify Level` do (`Reduce.hs:1205,1215`; see
/// [`crate::conversion::levels::display_level_term`]).
pub fn simplify_display(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    simplify_with(tc, t, true)
}

fn simplify_with(tc: &mut Tc<'_>, t: TermId, display: bool) -> TCM<TermId> {
    /// The head a `Rebuild` job will put back together.
    enum Head {
        Var(u32),
        Def(QNameId),
        Con(ConHeadId, crate::syntax_internal::ConInfo),
        Meta(agda_syntax::common::MetaId),
        Lam(ArgInfoId, AbsKind, agda_utils::Symbol),
        DontCare,
        Pi(crate::syntax_internal::DomId, Abs<crate::syntax_internal::Type>),
    }

    enum Job {
        Simp(TermId),
        Rebuild {
            head: Head,
            elims: SmallVec<[Elim; 6]>,
            holes: usize,
        },
    }

    let mut jobs: Vec<Job> = vec![Job::Simp(t)];
    let mut vals: Vec<TermId> = Vec::new();
    // The job stack is on the heap.  No work cap, as in `agda` and as in
    // [`super::normalise`]: each `whnf` below keeps the machine's live-heap
    // guard (see `SHARE_REFERENCE_STEP_LIMIT`).
    while let Some(job) = jobs.pop() {
        match job {
            Job::Simp(t) => {
                let t = instantiate(tc, t)?;
                let head = match tc.st.terms.view(t) {
                    Term::Var(i, _) => Head::Var(i),
                    Term::Def(f, _) => Head::Def(f),
                    Term::Con(c, ci, _) => Head::Con(c, ci),
                    Term::MetaV(m, _) => Head::Meta(m),
                    Term::Lam(info, b) => {
                        jobs.push(Job::Rebuild {
                            head: Head::Lam(info, b.kind, b.name),
                            elims: SmallVec::new(),
                            holes: 1,
                        });
                        jobs.push(Job::Simp(b.body));
                        continue;
                    }
                    Term::DontCare(u) => {
                        jobs.push(Job::Rebuild {
                            head: Head::DontCare,
                            elims: SmallVec::new(),
                            holes: 1,
                        });
                        jobs.push(Job::Simp(u));
                        continue;
                    }
                    Term::Pi(d, cod) => {
                        let dv = tc.st.terms.dom(d).value;
                        jobs.push(Job::Rebuild {
                            head: Head::Pi(d, cod),
                            elims: SmallVec::new(),
                            holes: 2,
                        });
                        jobs.push(Job::Simp(cod.body.term));
                        jobs.push(Job::Simp(dv));
                        continue;
                    }
                    // `Lit l -> return v`, `Dummy{} -> return v`; sorts and
                    // levels: see the module's deviations.
                    Term::Lit(_) | Term::Dummy(..) => {
                        vals.push(t);
                        continue;
                    }
                    Term::Sort(_) | Term::Level(_) => {
                        let t = if display {
                            crate::conversion::levels::display_level_term(tc, t, true)?
                        } else {
                            t
                        };
                        vals.push(t);
                        continue;
                    }
                };
                let elims: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
                // `iapp vs $ …`: the endpoint rule comes first.
                if let Some(w) = iapply_endpoint(tc, &elims)? {
                    jobs.push(Job::Simp(w));
                    continue;
                }
                if let Head::Def(f) = head {
                    if let Some((true, v)) = unfold_definition_step_simplify(tc, f, &elims)? {
                        // `YesSimplification -> simplifyBlocked' v`, and `v`
                        // is `notBlocked` (`keepGoing`), so `simplify' v`.
                        jobs.push(Job::Simp(v));
                        continue;
                    }
                    // `NoSimplification -> Def f <$> simplify' vs`: the
                    // unfolding, if any, is dropped.
                }
                if elims.is_empty() {
                    let t = if display && matches!(head, Head::Def(_)) {
                        crate::conversion::levels::display_level_term(tc, t, true)?
                    } else {
                        t
                    };
                    vals.push(t);
                    continue;
                }
                let mut subs: SmallVec<[TermId; 8]> = SmallVec::new();
                for e in elims.iter() {
                    match *e {
                        Elim::Apply(_, u) => subs.push(u),
                        Elim::Proj(..) => {}
                        Elim::IApply(x, y, r) => {
                            subs.push(x);
                            subs.push(y);
                            subs.push(r);
                        }
                    }
                }
                let holes = subs.len();
                jobs.push(Job::Rebuild { head, elims, holes });
                for u in subs.into_iter().rev() {
                    jobs.push(Job::Simp(u));
                }
            }
            Job::Rebuild { head, elims, holes } => {
                let at = vals.len() - holes;
                let parts: Vec<TermId> = vals.split_off(at);
                let mut k = 0usize;
                let mut out: SmallVec<[Elim; 6]> = SmallVec::with_capacity(elims.len());
                for e in elims.iter() {
                    out.push(match *e {
                        Elim::Apply(i, _) => {
                            let u = parts[k];
                            k += 1;
                            Elim::Apply(i, u)
                        }
                        Elim::Proj(o, f) => Elim::Proj(o, f),
                        Elim::IApply(..) => {
                            let e = Elim::IApply(parts[k], parts[k + 1], parts[k + 2]);
                            k += 3;
                            e
                        }
                    });
                }
                let v = match head {
                    Head::Var(i) => tc.st.terms.var(Tier::Scratch, i, &out),
                    Head::Def(f) => {
                        let v = tc.st.terms.def(Tier::Scratch, f, &out);
                        if display {
                            crate::conversion::levels::display_level_term(tc, v, true)?
                        } else {
                            v
                        }
                    }
                    Head::Con(c, ci) => tc.st.terms.con(Tier::Scratch, c, ci, &out),
                    Head::Meta(m) => tc.st.terms.meta_v(Tier::Scratch, m, &out),
                    Head::Lam(info, kind, name) => tc.st.terms.lam(
                        Tier::Scratch,
                        info,
                        Abs {
                            kind,
                            name,
                            body: parts[0],
                        },
                    ),
                    // `dontCare`: do not double-wrap.
                    Head::DontCare => match tc.st.terms.view(parts[0]) {
                        Term::DontCare(_) => parts[0],
                        _ => tc.st.terms.dont_care(Tier::Scratch, parts[0]),
                    },
                    Head::Pi(d, cod) => {
                        let mut dom = *tc.st.terms.dom(d);
                        dom.value = parts[0];
                        let d = tc.st.terms.alloc_dom(Tier::Scratch, dom);
                        let cod = Abs {
                            body: crate::syntax_internal::Type {
                                sort: cod.body.sort,
                                term: parts[1],
                            },
                            ..cod
                        };
                        tc.st.terms.pi(Tier::Scratch, d, cod)
                    }
                };
                vals.push(v);
            }
        }
    }
    debug_assert_eq!(vals.len(), 1, "simplify leaves exactly one value");
    vals.pop().ok_or(TCErr::NotImplemented("simplify produced no value"))
}

