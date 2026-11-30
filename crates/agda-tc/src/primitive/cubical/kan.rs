//! `primTransHComp` past `φ = i1`: the Kan operations of
//! `Agda.TypeChecking.Primitive.Cubical`, by cases on the type.
//!
//! [`crate::reduce`]'s `PrimTrans`/`PrimHComp` arm reduces `φ` and, when it is
//! `i1`, answers itself: that equation does not look at the type.  Every
//! other case dispatches on the head of the (reduced) family, and that is
//! this module, [`trans_hcomp`]:
//!
//! | family head | upstream | here |
//! |---|---|---|
//! | `MetaV` | stuck on the meta | ported |
//! | `Pi` | `doPiKanOp`, only when `nelims > 0` | ported |
//! | `Sort (Type l)` | `transp` is the identity, `hcomp` is normal | ported |
//! | `Glue` | `doGlueKanOp` | **refused** |
//! | `hcomp {Type}` | `doHCompUKanOp` | **refused** |
//! | `PathP` | `doPathPKanOp`, only when `nelims > 0` | ported |
//! | record | `recComp`'s generated `transp-R`/`hcomp-R` | **refused** where upstream reads the kit, ported elsewhere |
//! | data | `compData` over `dataTransp` / `conComp` | ported where it reads no generated definition, **refused** where it does |
//! | `constTransp` axiom | `transp` is the identity | ported |
//! | anything else | stuck | ported |
//!
//! # Refusing versus going stuck
//!
//! Upstream's `fallback` (`NoReduction`) is part of the specification: a
//! `transp` over a postulated family *is* a neutral, and a port that refused
//! it would over-reject.  So wherever upstream falls back this port goes stuck
//! too, and the stuck term carries upstream's reduced arguments (the `φ = i0`
//! system of an `hcomp` becomes `isOneEmpty`, the base of a data `hcomp`
//! becomes its whnf) because the term upstream returns is the term later
//! compared.
//!
//! Wherever upstream *reduces* to something this port cannot build, it
//! refuses (`TCErr::NotImplemented`), never goes stuck: a stuck `transp` that
//! upstream would have reduced is a term the conversion checker will compare
//! structurally, and a Kan operation's whole content is that it computes.
//! The refusals are exactly the rows marked so in the table.  The records and
//! data types refuse where upstream applies a *generated* definition --
//! `defineTranspFun`, `defineCompData`, `defineCompKitR` (`Rules/Data.hs`,
//! `Rules/Record/Cubical.hs`) -- because whether that definition exists at
//! all decides between reducing and going stuck, so not even the stuck answer
//! is safe without it.
//!
//! # Nested reduction
//!
//! Upstream reduces the family body, sorts, and the data `hcomp`'s base and
//! system with `reduceB'` in the middle of the primitive.  Here those are
//! nested [`crate::reduce::whnf`] calls through [`kan_whnf`]: a Kan operation
//! whose type is reached through another Kan operation is one Rust frame per
//! level, a depth the user chooses, so the stack grows on demand there
//! (`agda_utils::stack`), as GHC's does upstream.

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::{get_builtin_, get_builtin_name, get_primitive_name, get_primitive_term_};
use crate::primitive::build::{Build, Opened};
use crate::primitive::cubical::base::{interval_view, IntervalView};
use crate::syntax_internal::{
    Abs, AbsKind, Blocked, DomId, Elim, Sort, Term, TermId, Tier, Type, Univ,
};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};

/// `Command`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Cmd {
    Transp,
    HComp,
}

/// `Reduced MaybeReducedArgs Term`, for the Kan operations.
pub(crate) enum KanOutcome {
    /// `redReturn v`.
    Yes(TermId),
    /// `redReturn v` where `v` is a generated record Kan operation and the
    /// projection that follows the primitive's arguments has been applied
    /// to it already: the machine drops that one elimination.  See
    /// [`record_kit`].
    YesProj(TermId),
    /// `NoReduction args`: the blocking of the reduced arguments, and the
    /// argument slots whose term upstream returned *changed* -- the `φ = i0`
    /// system rewritten to `isOneEmpty`, a base or a system replaced by its
    /// whnf.  Every other slot is returned as the machine holds it.
    No {
        blocked: Blocked<()>,
        overrides: Vec<(usize, TermId)>,
    },
}

/// The arguments of `primTransHComp`, as the machine has them.
///
/// `ba` and `phi` have been reduced (`reduceB'`), with their blocking; the
/// rest are the arguments as given.
pub(crate) struct KanArgs {
    pub cmd: Cmd,
    /// `l`: a level family for `transp`, a level for `hcomp`.
    pub l: TermId,
    pub ba: TermId,
    pub ba_blk: Blocked<()>,
    pub phi: TermId,
    pub phi_blk: Blocked<()>,
    /// The system, for `hcomp`.
    pub u: Option<TermId>,
    pub u0: TermId,
    /// How many eliminations follow the primitive's own arguments.
    pub nelims: usize,
    /// The first of those, when it is a projection.
    pub next_proj: Option<crate::syntax_internal::QNameId>,
}

/// `reduceB'` from inside a Kan operation; see the module header.  The
/// nesting is user-chosen, so the stack grows on demand
/// (`agda_utils::stack`); upstream has no limit.
pub(crate) fn kan_whnf(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    agda_utils::stack::ensure_sufficient_stack(|| crate::reduce::whnf(tc, t))
}

fn blk_of<A>(b: &Blocked<A>) -> Blocked<()> {
    match b {
        Blocked::Blocked(x, _) => Blocked::Blocked(x.clone(), ()),
        Blocked::NotBlocked(w, _) => Blocked::NotBlocked(*w, ()),
    }
}

fn both(a: Blocked<()>, b: Blocked<()>) -> Blocked<()> {
    a.combine(b, |(), ()| ())
}

/// `absBody`: the body of an abstraction in the context extended by its
/// binder, raising a `NoAbs` body.
fn abs_body(tc: &mut Tc<'_>, b: Abs<TermId>) -> TermId {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, b.body),
    }
}

fn abs_body_ty(tc: &mut Tc<'_>, b: Abs<Type>) -> Type {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

/// `allApplyElims = mapM isApplyElim` (`Syntax/Internal/Elim.hs:62`), with
///
/// ```haskell
/// isApplyElim (Apply u) = Just u
/// isApplyElim Proj{}    = Nothing
/// isApplyElim (IApply _ _ r) = Just $! defaultArg r
/// ```
///
/// A path application *is* an argument here.  It has to be: `etaOnce`
/// contracts the path lambda `λ i → D i` to `D`, so `transport (λ i → D i)`
/// is stored as `transport D`, and `transport`'s own `p i` then builds
/// `Def D [IApply _ _ i]`.  Reading only `Apply`s left that type line
/// without a `transp-D` (`Cubical.HITs.James.Inductive.Reduced`'s
/// `pathToEquiv (λ i → 𝕁Path∞ i)`; `scripts/clause-eta-oracle`'s
/// `AccPathLamContracted`).
pub(crate) fn all_apply(es: &[Elim]) -> Option<Vec<TermId>> {
    es.iter().map(|e| match e {
        Elim::Apply(_, t) => Some(*t),
        Elim::IApply(_, _, r) => Some(*r),
        Elim::Proj(..) => None,
    }).collect()
}

/// `reduce (getSort t)` at `Type l`: `Some l` as a term, else `None`.
fn type_level(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> TCM<Option<TermId>> {
    let s = crate::conversion::sorts::reduce_sort(tc, s)?.ignore();
    Ok(match tc.st.terms.view_sort(s) {
        Sort::Univ(Univ::UType, l) => Some(tc.st.terms.level_term(Tier::Scratch, l)),
        _ => None,
    })
}

pub(crate) fn refuse<T>(what: &'static str) -> TCM<T> {
    Err(TCErr::NotImplemented(what))
}

/* -------------------------------------------------------------------------- */
/* primTransHComp                                                             */
/* -------------------------------------------------------------------------- */

/// `primTransHComp cmd ts nelims`, every case but `φ = i1` (which the
/// machine answers before calling this).
///
/// ```haskell
/// sbA <- reduceB' bA
/// t <- case unArg <$> ignoreBlocking sbA of
///   IsFam (Lam _ t) -> Just . fmap IsFam <$> reduceB' (absBody t)
///   IsFam _         -> pure Nothing
///   IsNot t         -> pure . Just . fmap IsNot $ (t <$ sbA)
/// case t of
///   Nothing -> fallback' (famThing <$> sbA)
///   Just st -> … case famThing t of …
/// ```
pub(crate) fn trans_hcomp(tc: &mut Tc<'_>, a: &KanArgs) -> TCM<KanOutcome> {
    let vphi = interval_view(tc, a.phi);

    // The family, reduced: under its binder for `transp`.
    let st: Blocked<TermId> = match a.cmd {
        Cmd::Transp => match tc.st.terms.view(a.ba) {
            Term::Lam(_, body) => {
                let t = abs_body(tc, body);
                kan_whnf(tc, t)?
            }
            // `IsFam _ -> pure Nothing`, i.e. `fallback' (famThing <$> sbA)`.
            _ => return fallback(tc, a, vphi, a.ba_blk.clone()),
        },
        Cmd::HComp => match &a.ba_blk {
            Blocked::Blocked(b, ()) => Blocked::Blocked(b.clone(), a.ba),
            Blocked::NotBlocked(w, ()) => Blocked::NotBlocked(*w, a.ba),
        },
    };
    // `fallback = fallback' (fmap famThing $ st *> sbA)`.
    let fb_blk = both(blk_of(&st), a.ba_blk.clone());
    let t = st.ignore();

    let glue = get_primitive_name(tc.st, PrimitiveId::PrimGlue);
    let hcomp = get_primitive_name(tc.st, PrimitiveId::PrimHComp);

    match tc.st.terms.view(t) {
        // "Metavariables are stuck."
        Term::MetaV(m, _) => {
            let b = both(Blocked::on_meta(m, ()), a.ba_blk.clone());
            fallback(tc, a, vphi, b)
        }

        // "For Π types, we prefer to keep the Kan operations around, so only
        // actually reduce if we applied them to a nonzero positive of
        // eliminations."
        Term::Pi(dom, cod) => {
            if a.nelims == 0 {
                return fallback(tc, a, vphi, fb_blk);
            }
            match do_pi_kan_op(tc, a, dom, cod)? {
                Some(v) => Ok(KanOutcome::Yes(v)),
                None => fallback(tc, a, vphi, fb_blk),
            }
        }

        // "transp (λ i → Type _) φ is always the identity function", and
        // "hcomp {Type} is actually a normal form!"
        Term::Sort(s) if matches!(tc.st.terms.view_sort(s), Sort::Univ(Univ::UType, _)) => match a.cmd {
            Cmd::Transp => Ok(KanOutcome::Yes(a.u0)),
            Cmd::HComp => fallback(tc, a, vphi, fb_blk),
        },

        // "Glue types have their own implementation of Kan operations":
        // `maybe fallback redReturn =<< doGlueKanOp operation (… <$ t) Head`.
        Term::Def(q, _) if Some(q) == glue && is_n_applies(tc, t, 6) => {
            let xs: Vec<TermId> = all_apply(&tc.st.terms.spine(t).to_vec()).unwrap_or_default();
            let d = [xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]];
            match crate::primitive::cubical::kan_glue::do_glue_kan_op(
                tc,
                a.cmd,
                a.phi,
                a.u,
                a.u0,
                d,
                crate::primitive::cubical::kan_glue::TermPosition::Head,
            )? {
                Some(v) => Ok(KanOutcome::Yes(v)),
                None => fallback(tc, a, vphi, fb_blk),
            }
        }

        // "Formal homogeneous compositions in the universe":
        // `doHCompUKanOp operation ((Level la <$ s, phi', bT, bA) <$ t) Head`.
        Term::Def(q, _) if Some(q) == hcomp && is_hcomp_u(tc, t) => {
            let xs: Vec<TermId> = all_apply(&tc.st.terms.spine(t).to_vec()).unwrap_or_default();
            let Term::Sort(s) = tc.st.terms.view(xs[1]) else {
                return crate::monad::base::impossible();
            };
            let Sort::Univ(Univ::UType, la) = tc.st.terms.view_sort(s) else {
                return crate::monad::base::impossible();
            };
            let la = tc.st.terms.level_term(Tier::Scratch, la);
            let d = [la, xs[2], xs[3], xs[4]];
            match crate::primitive::cubical::kan_glue::do_hcomp_u_kan_op(
                tc,
                a.cmd,
                a.phi,
                a.u,
                a.u0,
                d,
                crate::primitive::cubical::kan_glue::TermPosition::Head,
            )? {
                Some(v) => Ok(KanOutcome::Yes(v)),
                None => fallback(tc, a, vphi, fb_blk),
            }
        }

        _ => {
            // `d | PathType _ _ _ bA x y <- pathV (El __DUMMY_SORT__ d)`.
            let dummy = tc
                .st
                .terms
                .dummy_s(Tier::Scratch, agda_utils::intern("primTransHComp"));
            let pv = crate::monad::builtin::path_view(tc, Type { sort: dummy, term: t });
            if let crate::monad::builtin::PathView::PathType { ty, lhs, rhs, .. } = pv {
                if a.nelims == 0 {
                    return fallback(tc, a, vphi, fb_blk);
                }
                return Ok(KanOutcome::Yes(do_path_p_kan_op(tc, a, ty.1, lhs.1, rhs.1)?));
            }
            match tc.st.terms.view(t) {
                Term::Def(q, _) => {
                    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                    def_case(tc, a, vphi, fb_blk, q, &es)
                }
                _ => fallback(tc, a, vphi, fb_blk),
            }
        }
    }
}

pub(crate) fn is_n_applies(tc: &Tc<'_>, t: TermId, n: usize) -> bool {
    let es = tc.st.terms.spine(t);
    es.len() == n && es.iter().all(|e| matches!(e, Elim::Apply(..)))
}

/// `Def q [Apply _, Apply s, Apply phi', Apply bT, Apply bA] | Just q ==
/// mHComp, Sort (Type la) <- unArg s` -- `s` *as given*, unreduced.
fn is_hcomp_u(tc: &Tc<'_>, t: TermId) -> bool {
    if !is_n_applies(tc, t, 5) {
        return false;
    }
    let Elim::Apply(_, s) = tc.st.terms.spine(t)[1] else {
        return false;
    };
    match tc.st.terms.term(s) {
        Term::Sort(s) => matches!(tc.st.terms.sort(s), Sort::Univ(Univ::UType, _)),
        _ => false,
    }
}

/// `fallback' sc`:
///
/// ```haskell
/// u' <- case cmd of
///   DoHComp -> (:[]) <$> case vphi of
///     IZero -> fmap (reduced . notBlocked . argN) . runNamesT [] $ do
///         l <- open . unArg . famThing $ l
///         c <- open . unArg . ignoreBlocking $ sc
///         lam "i" $ \ i -> clP builtinIsOneEmpty <#> l <#> ilam "o" (\ _ -> c)
///     _ -> pure $ notReduced $ fromMaybe __IMPOSSIBLE__ u
///   DoTransp -> return []
/// pure . NoReduction $ [notReduced (famThing l), reduced sc, reduced sphi] ++ u' ++ [notReduced u0]
/// ```
///
/// `sc`'s *value* is always the reduced `bA` the machine already holds in
/// slot 1 (`st *> sbA` keeps `sbA`'s value); only its blocking varies, and
/// that is the argument.
fn fallback(tc: &mut Tc<'_>, a: &KanArgs, vphi: IntervalView, sc_blk: Blocked<()>) -> TCM<KanOutcome> {
    let mut overrides = Vec::new();
    if a.cmd == Cmd::HComp && vphi == IntervalView::IZero {
        overrides.push((3, is_one_empty_system(tc, a.l, a.ba)?));
    }
    Ok(KanOutcome::No {
        blocked: both(sc_blk, a.phi_blk.clone()),
        overrides,
    })
}

/// `lam "i" $ \ i -> isOneEmpty <#> l <#> ilam "o" (\ _ -> c)`.
fn is_one_empty_system(tc: &mut Tc<'_>, l: TermId, c: TermId) -> TCM<TermId> {
    let empty = get_builtin_(tc.st, BuiltinId::BuiltinIsOneEmpty)?;
    let mut b = Build::new(tc);
    let l = b.open(l);
    let c = b.open(c);
    b.lam("i", |b, _i| {
        let lv = b.get(l);
        let ty = b.ilam("o", |b, _o| Ok(b.get(c)))?;
        let e = b.happ(empty, lv);
        Ok(b.happ(e, ty))
    })
}

/* -------------------------------------------------------------------------- */
/* Records, data types, axioms                                                */
/* -------------------------------------------------------------------------- */

/// The `Def q es` case: records, data types and `constTransp` axioms.
fn def_case(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    vphi: IntervalView,
    fb_blk: Blocked<()>,
    q: crate::syntax_internal::QNameId,
    es: &[Elim],
) -> TCM<KanOutcome> {
    use crate::monad::state::{Defn, EtaEquality};
    let Some(defn) = crate::opacity::visible_defn(tc.st, &tc.env, q) else {
        return refuse("transp/hcomp at a type whose definition is not visible (getConstInfo)");
    };
    match defn {
        Defn::Record(r) => {
            let eta = matches!(
                r.eta_equality,
                EtaEquality::Specified(true) | EtaEquality::Inferred(true)
            );
            // `doR`: "If it's a no-eta, pattern-matching record, then the Kan
            // operations behave as they do for data types; Only reduce when
            // the base is a constructor" -- `unArg u0`, unreduced.  "For every
            // other case … hold off until there are projections."
            let do_r = if !eta && r.pattern_matching {
                matches!(tc.st.terms.view(a.u0), Term::Con(..))
            } else {
                a.nelims > 0
            };
            let as_ = all_apply(es);
            let n_pars = r.tel.len().saturating_sub(r.fields.len());
            if r.fields.is_empty() {
                // `recComp` of a field-less record is `emptyCompKit`
                // (`Rules/Record.hs:254`; `addCompositionForRecord`'s `null
                // fs` branch writes the *constructor's* `conComp`), so the
                // first two guards fail and the third is taken.
                return match as_ {
                    Some(_) => comp_data(tc, a, vphi, fb_blk, false, n_pars, es),
                    None => fallback(tc, a, vphi, fb_blk),
                };
            }
            if !do_r || as_.is_none() {
                // Neither kit guard can fire and the third needs no fields.
                return fallback(tc, a, vphi, fb_blk);
            }
            // `doR` with fields: the answer is `recComp`'s generated
            // `transp-R`/`hcomp-R` if it exists, and `fallback` if it does
            // not.
            if !eta && r.pattern_matching {
                // `NoEta PatternMatching`: `recComp` is `defineCompData`'s
                // kit, the data-type construction.
                return refuse(
                    "transp/hcomp at a no-eta pattern-matching record with fields \
                     (Rules/Record/Cubical.hs:56 defineCompData, which this port does not build)",
                );
            }
            // `defineCompKitR`, unless "the record has irrelevant fields but
            // irrelevant projections are disabled" -- always disabled in this
            // dialect -- in which case the kit is `emptyCompKit`.
            let irrelevant_field = r
                .fields
                .iter()
                .any(|f| agda_syntax::common::is_irrelevant(&f.info));
            if irrelevant_field {
                return fallback(tc, a, vphi, fb_blk);
            }
            let Some(as_) = as_ else {
                return crate::monad::base::impossible();
            };
            match record_kit(tc, a, q, &r, &as_)? {
                Some(o) => Ok(o),
                None => fallback(tc, a, vphi, fb_blk),
            }
        }
        Defn::Datatype(d) => {
            let hit = !d.path_cons.is_empty();
            let ixs = d.n_ixs;
            // `and [ hit == NotHIT && ixs == 0 | DoHComp <- [cmd] ]`: "if this
            // data type is indexed and/or a higher inductive type, then hcomp
            // is normal".
            if a.cmd == Cmd::HComp && (hit || ixs > 0) {
                return fallback(tc, a, vphi, fb_blk);
            }
            // `compData (Just trD) …`: the generated `transp-D` of a data
            // type with parameters or indices (a HIT or not, but not an
            // indexed HIT), computed at its clauses ([`data_transp`]).
            if a.cmd == Cmd::Transp && d.n_pars + ixs > 0 {
                if let Some(as_) = all_apply(es) {
                    return data_transp(tc, a, fb_blk, q, &d, &as_);
                }
            }
            match all_apply(es) {
                Some(_) => comp_data(
                    tc,
                    a,
                    vphi,
                    fb_blk,
                    hit || ixs > 0,
                    (d.n_pars + d.n_ixs) as usize,
                    es,
                ),
                None => fallback(tc, a, vphi, fb_blk),
            }
        }
        // "Is this an axiom with constant transport? Then. Well. Transport is
        // constant."
        Defn::Axiom { constr_transp: true } if es.is_empty() && a.cmd == Cmd::Transp => {
            Ok(KanOutcome::Yes(a.u0))
        }
        _ => fallback(tc, a, vphi, fb_blk),
    }
}

/// `compData`, for the cases that read no generated definition.
///
/// ```haskell
/// compData mtrD False _ cmd@DoHComp (IsNot l) (IsNot ps) fsc sphi (Just u) a0 = do
///   su  <- reduceB' u
///   sa0 <- reduceB' a0
///   …
///   sameConHeadBack (isLit a0) (isCon a0) su $ \ h su -> … conComp …
///   -- with  sameConHeadBack Nothing Nothing su k = noRed' su
/// compData mtrD        _     0     DoTransp … a0 = redReturn $ unArg a0
/// compData (Just trD) isHIT _ cmd@DoTransp … = redReturn $ Def trD [] `apply` …
/// compData mtrD isHIT _ cmd@DoTransp … = … constrForm a0 … conComp …
/// ```
///
/// Ported: the `hcomp` whose base is neither a literal nor a constructor
/// (`noRed'`), and the `transp` of a type with no parameters and no indices.
/// Refused: every case that applies `dataTransp` or a constructor's
/// `conComp`, and the `hcomp` of a literal or constructor base, whose answer
/// depends on the system's faces through `allComponentsBack` and then on
/// `conComp`.
fn comp_data(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    vphi: IntervalView,
    sc_blk: Blocked<()>,
    _is_hit_or_ix: bool,
    nargs: usize,
    ps: &[Elim],
) -> TCM<KanOutcome> {
    match a.cmd {
        Cmd::Transp => {
            if nargs == 0 {
                return Ok(KanOutcome::Yes(a.u0));
            }
            refuse(
                "transp at a data type or record with parameters or indices \
                 (Rules/Data.hs defineTranspFun / defineCompData: the generated transport is \
                 not built by this port)",
            )
        }
        Cmd::HComp => {
            let Some(u) = a.u else {
                return crate::monad::base::impossible();
            };
            let su = kan_whnf(tc, u)?;
            let sa0 = kan_whnf(tc, a.u0)?;
            let a0 = *sa0.value();
            // `noRed' su`:
            //   NoReduction [notReduced l, reduced sc, reduced sphi, reduced su', reduced sa0]
            //   su' = case view phi of IZero -> isOneEmpty system ; _ -> su
            let no_red = |tc: &mut Tc<'_>, su: &Blocked<TermId>| -> TCM<KanOutcome> {
                let su_term = if vphi == IntervalView::IZero {
                    is_one_empty_system(tc, a.l, a.ba)?
                } else {
                    *su.value()
                };
                let su_blk = if vphi == IntervalView::IZero {
                    Blocked::not_blocked(())
                } else {
                    blk_of(su)
                };
                let blocked =
                    both(both(sc_blk.clone(), a.phi_blk.clone()), both(su_blk, blk_of(&sa0)));
                Ok(KanOutcome::No {
                    blocked,
                    overrides: vec![(3, su_term), (4, a0)],
                })
            };
            // `sameConHeadBack (isLit a0) (isCon (constrForm a0)) su k`.
            let lt = match tc.st.terms.view(a0) {
                Term::Lit(l) => Some(l),
                _ => None,
            };
            let a0c = constr_form(tc, a0)?;
            let h = match tc.st.terms.view(a0c) {
                Term::Con(c, _, _) => Some(tc.st.terms.con_head(c).name),
                _ => None,
            };
            if lt.is_none() && h.is_none() {
                return no_red(tc, &su);
            }
            let phi = a.phi;
            let comps = all_components_back(tc, phi, *su.value())?;
            // `(lit, hd) = unzip b`.
            let mut all_lit = true;
            let mut all_hd = true;
            for (t, _) in &comps {
                let tl = match tc.st.terms.view(*t.value()) {
                    Term::Lit(l) => Some(l),
                    _ => None,
                };
                let lit_eq = match (tl, lt) {
                    (None, None) => true,
                    (Some(x), Some(y)) => tc.st.terms.literal(x) == tc.st.terms.literal(y),
                    _ => false,
                };
                all_lit &= lit_eq;
                let tc_ = constr_form(tc, *t.value())?;
                let th = match tc.st.terms.view(tc_) {
                    Term::Con(c, _, _) => Some(tc.st.terms.con_head(c).name),
                    _ => None,
                };
                all_hd &= th == h;
            }
            // `if isJust lt && and lit then redReturn a0`.
            if lt.is_some() && all_lit {
                return Ok(KanOutcome::Yes(a0));
            }
            // `su <- caseMaybe (sequence ts) (return su) $ \ ts -> …`.
            let su2 = if comps.iter().all(|(_, w)| w.is_some()) {
                let rebuilt = rebuild_system(tc, a.l, a.ba, *su.value(), &comps)?;
                let mut blk = Blocked::not_blocked(());
                for (t, _) in &comps {
                    blk = both(blk, blk_of(t));
                }
                match blk {
                    Blocked::Blocked(b, ()) => Blocked::Blocked(b, rebuilt),
                    Blocked::NotBlocked(w, ()) => Blocked::NotBlocked(w, rebuilt),
                }
            } else {
                su.clone()
            };
            if !(h.is_some() && all_hd) {
                return no_red(tc, &su2);
            }
            // `k h su`: `Constructor{ conComp = cm } <- getConstInfo (conName h)`.
            let Some(hname) = h else {
                return crate::monad::base::impossible();
            };
            let kit = match crate::opacity::visible_defn(tc.st, &tc.env, hname) {
                Some(crate::monad::state::Defn::Constructor(cd)) => cd.comp,
                _ => None,
            };
            match kit.and_then(|k| k.hcomp) {
                // `Def hcompD [] `apply` (ps ++ map argN [phi,u,a0])`
                Some(hq) => {
                    let mut es: Vec<Elim> = ps.to_vec();
                    let info = tc
                        .st
                        .terms
                        .intern_arg_info(agda_syntax::common::default_arg_info());
                    es.push(Elim::Apply(info, phi));
                    es.push(Elim::Apply(info, *su2.value()));
                    es.push(Elim::Apply(info, a0));
                    Ok(KanOutcome::Yes(tc.st.terms.def(Tier::Scratch, hq, &es)))
                }
                None => no_red(tc, &su2),
            }
        }
    }
}

/// `constructorForm`: a natural-number literal as `zero` / `suc (lit n-1)`;
/// anything else unchanged.
fn constr_form(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    let Term::Lit(l) = tc.st.terms.view(t) else {
        return Ok(t);
    };
    let agda_syntax::literal::Literal::LitNat(n) = tc.st.terms.literal(l).into_owned() else {
        return Ok(t);
    };
    let Some((z, s)) = tc.st.reduce_cache_mut().nat_constructors() else {
        return Ok(t);
    };
    let zero = num_traits_is_zero(&n);
    let name = if zero { z } else { s };
    let Some(ch) = tc.st.terms.lookup_con_head(name) else {
        return Ok(t);
    };
    if zero {
        return Ok(tc
            .st
            .terms
            .con(Tier::Scratch, ch, agda_syntax::common::ConOrigin::ConOSystem, &[]));
    }
    let pred = tc
        .st
        .terms
        .intern_literal(agda_syntax::literal::Literal::LitNat(n - 1u32));
    let pred = tc.st.terms.lit(Tier::Scratch, pred);
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    Ok(tc.st.terms.con(
        Tier::Scratch,
        ch,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[Elim::Apply(info, pred)],
    ))
}

fn num_traits_is_zero<N: PartialEq + From<u32>>(n: &N) -> bool {
    *n == N::from(0u32)
}

/// One face of `allComponentsBack`: the reduced component (in Γ', i, o, Γ'
/// being Γ without the face's variables), and -- when the face had no
/// leftover neutrals -- the component re-abstracted and weakened back to Γ
/// together with its variable assignment.
type Component = (Blocked<TermId>, Option<(TermId, Vec<(u32, bool)>)>);

/// `allComponentsBack unview phi u p` (`Primitive/Cubical.hs`):
///
/// ```haskell
/// as <- decomposeInterval phi
/// (flags,t_alphas) <- fmap unzip . forM as $ \ (bs,ts) -> do
///      let u' = listS bs' `applySubst` u
///          bs' = IntMap.toAscList $ IntMap.map boolToI bs
///      let weaken = foldr (\ j s -> s `composeS` raiseFromS j 1) idS (map fst bs')
///      t <- reduce2Lam u'
///      return $ (p $ ignoreBlocking t, listToMaybe [ (weaken `applySubst` (lamlam <$> t),bs) | null ts ])
/// ```
fn all_components_back(tc: &mut Tc<'_>, phi: TermId, u: TermId) -> TCM<Vec<Component>> {
    use crate::substitute as S;
    let faces = crate::conversion::cubical::decompose_interval_consistent(tc, phi)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let mut out = Vec::with_capacity(faces.len());
    for (bs, ts) in faces {
        let n = bs.keys().next_back().map_or(0, |k| k + 1);
        let b = bs.len() as u32;
        // `listS bs'`: the face's variables replaced by their endpoints and
        // removed from the context.
        let mut sigma = S::wk_s(&mut tc.st.terms, n - b, S::id_s());
        for k in (0..n).rev() {
            let t = match bs.get(&k) {
                Some(true) => io,
                Some(false) => iz,
                None => {
                    let below = bs.keys().filter(|j| **j < k).count() as u32;
                    tc.st.terms.var(Tier::Scratch, k - below, &[])
                }
            };
            sigma = S::cons_s(&mut tc.st.terms, t, sigma);
        }
        let u1 = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, u);
        let t = reduce_2_lam(tc, u1)?;
        let comp = if ts.is_empty() {
            // `weaken`: the inverse, putting the removed variables back.
            let mut w = S::wk_s(&mut tc.st.terms, n, S::id_s());
            let kept: Vec<u32> = (0..n).filter(|k| !bs.contains_key(k)).collect();
            for &k in kept.iter().rev() {
                let v = tc.st.terms.var(Tier::Scratch, k, &[]);
                w = S::cons_s(&mut tc.st.terms, v, w);
            }
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let irr = {
                let mut i = agda_syntax::common::default_arg_info();
                agda_syntax::common::LensRelevance::set_relevance(
                    &mut i,
                    agda_syntax::common::irrelevant(),
                );
                tc.st.terms.intern_arg_info(i)
            };
            let inner = tc
                .st
                .terms
                .lam(Tier::Scratch, irr, Abs::abs(agda_utils::intern("o"), *t.value()));
            let ll = tc
                .st
                .terms
                .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("i"), inner));
            let ll = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, w, ll);
            Some((ll, bs.iter().map(|(k, v)| (*k, *v)).collect()))
        } else {
            None
        };
        out.push((t, comp));
    }
    Ok(out)
}

/// `reduce2Lam`: reduce under the system's two binders, `i` and the
/// `IsOne` proof, eta-expanding a non-lambda.
fn reduce_2_lam(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    let step = |tc: &mut Tc<'_>, t: TermId, irrelevant: bool| -> TCM<TermId> {
        let t = kan_whnf(tc, t)?.ignore();
        Ok(match tc.st.terms.view(t) {
            Term::Lam(_, body) => abs_body(tc, body),
            _ => {
                let mut i = agda_syntax::common::default_arg_info();
                if irrelevant {
                    agda_syntax::common::LensRelevance::set_relevance(
                        &mut i,
                        agda_syntax::common::irrelevant(),
                    );
                }
                let info = tc.st.terms.intern_arg_info(i);
                let t1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, t);
                let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    t1,
                    &[Elim::Apply(info, v0)],
                )
            }
        })
    };
    let t1 = step(tc, t, false)?;
    let t2 = step(tc, t1, true)?;
    kan_whnf(tc, t2)
}

/// The system rebuilt from its reduced faces:
///
/// ```haskell
/// phis = for bools $ \ m -> foldr (iMin . (\(i,b) -> applyUnless b iNeg $ var i)) iO (IntMap.toList m)
/// lam "i" $ \ i -> combine l c (u <@> i) $ zip phis (map (\ t -> t <@> i) us)
/// combine l ty d [] = d
/// combine l ty d [(psi,u)] = u
/// combine l ty d ((psi,u):xs)
///   = pure tPOr <#> l <@> psi <@> foldr (imax . fst) iz xs
///               <#> ilam "o" (\ _ -> ty) <@> u <@> (combine l ty d xs)
/// ```
fn rebuild_system(
    tc: &mut Tc<'_>,
    l: TermId,
    c: TermId,
    u: TermId,
    comps: &[Component],
) -> TCM<TermId> {
    let t_por = get_primitive_term_(tc, PrimitiveId::PrimPOr)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    // The face formulas, in Γ.
    let mut phis = Vec::with_capacity(comps.len());
    let mut us = Vec::with_capacity(comps.len());
    for (_, w) in comps {
        let Some((t, bs)) = w else {
            return crate::monad::base::impossible();
        };
        let mut f = io;
        for &(k, bv) in bs.iter().rev() {
            let v = tc.st.terms.var(Tier::Scratch, k, &[]);
            let lit = if bv {
                v
            } else {
                crate::primitive::cubical::base::ineg(tc, v)?
            };
            f = crate::primitive::cubical::base::imin(tc, lit, f)?;
        }
        phis.push(f);
        us.push(*t);
    }
    let mut b = Build::new(tc);
    let l_o = b.open(l);
    let c_o = b.open(c);
    let u_o = b.open(u);
    let phis_o: Vec<Opened> = phis.iter().map(|t| b.open(*t)).collect();
    let us_o: Vec<Opened> = us.iter().map(|t| b.open(*t)).collect();
    b.lam("i", |b, i| {
        let iv = b.var(i);
        let uv = b.get(u_o);
        let d = b.app(uv, iv);
        let n = phis_o.len();
        if n == 0 {
            return Ok(d);
        }
        // Right fold: start from the last component.
        let ui = |b: &mut Build<'_, '_>, k: usize| -> TermId {
            let t = b.get(us_o[k]);
            let iv = b.var(i);
            b.app(t, iv)
        };
        let mut acc = ui(b, n - 1);
        for k in (0..n - 1).rev() {
            // `foldr (imax . fst) iz xs`, over the components after `k`.
            let mut rest = iz;
            for j in (k + 1..n).rev() {
                let p = b.get(phis_o[j]);
                rest = b.imax(p, rest)?;
            }
            let lv = b.get(l_o);
            let psi = b.get(phis_o[k]);
            let ty = b.ilam("o", |b, _| Ok(b.get(c_o)))?;
            let uk = ui(b, k);
            let t = b.happ(t_por, lv);
            let t = b.app(t, psi);
            let t = b.app(t, rest);
            let t = b.happ(t, ty);
            let t = b.app(t, uk);
            acc = b.app(t, acc);
        }
        Ok(acc)
    })
}

/* -------------------------------------------------------------------------- */
/* Data types with parameters: defineTranspFun                                */
/* -------------------------------------------------------------------------- */

/// A constructor's field telescope `aTel`, in the context of the data type's
/// parameters (`TelV prm tcon' <- telViewUpTo npars tcon; TelV aTel ty <-
/// telViewUpTo nargs tcon'`), with the constructor's `ConstructorData`.
pub(crate) fn constructor_fields(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::QNameId,
    n_pars: usize,
) -> TCM<crate::syntax_internal::Telescope> {
    use crate::monad::state::Defn;
    let Some(def) = tc.st.def_id(c).and_then(|d| tc.st.definition(d)) else {
        return refuse("transp at a data type whose constructor is not in the signature");
    };
    let Defn::Constructor(cd) = &def.the_def else {
        return refuse("transp at a data type whose constructor is not a constructor");
    };
    let arity = cd.arity as usize;
    let ty = def.ty.get();
    let (_, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_pars, ty);
    let (atel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, arity, rest);
    if atel.len() != arity {
        return refuse("transp at a data type whose constructor type is not a telescope of its arity");
    }
    Ok(atel)
}

/// `compData mtrD isHIT _ DoTransp …` with `mtrD = Nothing`, at an indexed
/// family (`Primitive/Cubical.hs:686`): the family has no `trD`
/// (`defineTranspFun` gives up when an index is outside `Type _`,
/// `Rules/Data.hs:863-864`), and its constructors have no Kan operations of
/// their own (`checkConstructor` leaves `conComp` empty unless `nofIxs == 0`,
/// `Rules/Data.hs:325-327`), so
///
/// ```haskell
/// case constrForm a0 of
///   Con h _ args -> case nameOfTransp cm of … Nothing -> noRed
///   Def q es | isHIT, Just q == mhcompName, Just [_l0,_c0,psi,u,u0] <- allApplyElims es ->
///     -- hcomp (sc 1) [psi |-> transp sc phi u] (transp sc phi u0)
///     pure hcomp <#> (l <@> pure io) <#> (bC <@> pure io) <#> psi
///           <@> lam "j" (\ j -> ilam "o" $ \ o -> pure transp <#> l <@> bC <@> phi <@> (u <@> j <..> o))
///           <@> (pure transp <#> l <@> bC <@> phi <@> u0)
///   _ -> noRed
/// ```
///
/// where `isHIT` is `hit == YesHIT || ixs > 0` (`:577`), true here.
fn data_transp_no_trd(tc: &mut Tc<'_>, a: &KanArgs, sc_blk: Blocked<()>) -> TCM<KanOutcome> {
    let sa0 = kan_whnf(tc, a.u0)?;
    let a0 = *sa0.value();
    let is_hcomp = matches!(
        tc.st.terms.view(a0),
        Term::Def(q, _) if Some(q) == get_primitive_name(tc.st, PrimitiveId::PrimHComp)
    ) && is_n_applies(tc, a0, 5);
    if !is_hcomp {
        return Ok(KanOutcome::No {
            blocked: both(both(sc_blk, a.phi_blk.clone()), blk_of(&sa0)),
            overrides: Vec::new(),
        });
    }
    let es: Vec<Elim> = tc.st.terms.spine(a0).to_vec();
    let Some(xs) = all_apply(&es) else {
        return crate::monad::base::impossible();
    };
    let (psi, u, u0) = (xs[2], xs[3], xs[4]);
    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let mut b = Build::new(tc);
    let (l_o, ba_o, phi_o, u_o) = (b.open(a.l), b.open(a.ba), b.open(a.phi), b.open(u));
    let l1 = b.app(a.l, io);
    let ty1 = b.app(a.ba, io);
    let sys = b.lam("j", |b, j| {
        b.ilam("o", |b, o| {
            let (uv, jv, ov) = (b.get(u_o), b.var(j), b.var(o));
            let t = b.app(uv, jv);
            let t = b.iapp(t, ov);
            let (l, ba, phi) = (b.get(l_o), b.get(ba_o), b.get(phi_o));
            tr_d(b, l, ba, phi, t)
        })
    })?;
    let base = tr_d(&mut b, a.l, a.ba, a.phi, u0)?;
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, ty1);
    let t = b.happ(t, psi);
    let t = b.app(t, sys);
    Ok(KanOutcome::Yes(b.app(t, base)))
}

/// `compData (Just trD) … DoTransp …` together with the clauses
/// `defineTranspFun`/`defineConClause` give `trD` (`Rules/Data.hs:841`,
/// `:942`), for a data type with parameters or indices, a HIT or not:
///
/// ```haskell
/// compData (Just trD) isHIT _ cmd@DoTransp (IsFam l) (IsFam ps) fsc sphi Nothing a0 =
///   redReturn $ Def trD [] `apply` (map (fmap lam_i) ps ++ map argN [phi,unArg a0])
/// -- with clauses
/// --   trD δ i1 u0          = u0                              (conPFallThrough)
/// --   trD δ φ (hcomp u u0) = hcomp (λ k o → trD δ φ (u k o)) (trD δ φ u0)   -- HITs only
/// --   trD δ φ (c as0)      = c (transpTel (λ i → aTel[δ i]) φ as0), boundary-corrected
/// --                          for a path constructor   -- for every c
/// ```
///
/// # Deviation from the Haskell original
///
/// `trD` is not generated; its clauses are run here, at the reduction:
///
/// * whether `trD` *exists* is decided as `defineTranspFun` decides it --
///   the data sort is `Type _` and every field of every constructor
///   transports (`transpTel`'s `noTranspError`: a field sort that is not
///   `Type l` or `I` makes upstream give up on the whole definition, and with no
///   `trD` the answer is a different equation, so that case **refuses**);
/// * the `φ = i1` clause never fires here, because `primTransHComp` has
///   answered at `φ = i1` already;
/// * a base that is not a constructor leaves `trD δ φ a0` stuck upstream;
///   here the `transp` itself stays stuck, which is the same neutral under a
///   different head.
fn data_transp(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    sc_blk: Blocked<()>,
    dname: crate::syntax_internal::QNameId,
    d: &crate::monad::state::DatatypeData,
    as_: &[TermId],
) -> TCM<KanOutcome> {
    let n_pars = d.n_pars as usize;
    let hit = !d.path_cons.is_empty();
    if as_.len() != n_pars + d.n_ixs as usize {
        return refuse("transp at a data type applied to other than its parameters and indices");
    }
    // `defineTranspFun`'s `mixs <- traverse toLType ixs` and `mtrX`.
    let ix = if d.n_ixs > 0 {
        match super::kan_ix::ix_data(tc, dname, d)? {
            Some(ix) => Some(ix),
            // An index outside `Type _`: `defineTranspFun` gives no `trD`.
            None => return data_transp_no_trd(tc, a, sc_blk),
        }
    } else {
        None
    };
    // `dataSort = s@(Type _)`.
    let ds = d.sort.get();
    let data_sort_ok = match tc.st.terms.view(ds.term) {
        Term::Sort(s) => matches!(field_sort(tc, s)?, Sort::Univ(Univ::UType, _)),
        _ => false,
    };
    if !data_sort_ok {
        return refuse(
            "transp at a data type whose sort is not Type _ (Rules/Data.hs defineTranspFun \
             generates no transport for it, and the equation that applies instead reads conComp)",
        );
    }
    // Every field of every constructor transports (`tryTranspError` around
    // `defineConClause`): `Type l`, or the interval itself, which
    // `transpTel`'s `gTransp Nothing` keeps (`noTranspSort` at a type that
    // does not mention `i` is `axi`, the argument).  Anything else refuses.
    for &c in d.cons.iter() {
        let cf = constructor_fields_boundary(tc, c, n_pars)?;
        for e in &cf.atel.entries {
            if field_kind(tc, e.dom)?.is_none() {
                return refuse(
                    "transp at a data type with a field outside Type _ (transpTel's \
                     noTranspError or its gTransp Nothing branch, Primitive/Cubical.hs:842)",
                );
            }
        }
        if !cf.boundary.is_empty() && ltype_level(tc, cf.target.sort)?.is_none() {
            return refuse("transp at a path constructor whose target is not in Type _");
        }
    }

    let sa0 = kan_whnf(tc, a.u0)?;
    let a0 = *sa0.value();
    match tc.st.terms.view(a0) {
        Term::Con(ch, _, _) => {
            let cname = tc.st.terms.con_head(ch).name;
            if !d.cons.contains(&cname) {
                return refuse("transp at a data type whose base is a constructor of another type");
            }
            data_transp_con(tc, a, n_pars, as_, a0, ch, cname, ix.as_ref())
        }
        // `c_HComp` (`Rules/Data.hs:1018`), the `hcomp` clause of a HIT or
        // an indexed family.
        Term::Def(q, _)
            if (hit || ix.is_some())
                && Some(q) == get_primitive_name(tc.st, PrimitiveId::PrimHComp)
                && is_n_applies(tc, a0, 5) =>
        {
            let es: Vec<Elim> = tc.st.terms.spine(a0).to_vec();
            let Some(xs) = all_apply(&es) else {
                return crate::monad::base::impossible();
            };
            Ok(KanOutcome::Yes(transp_over_hcomp(tc, a, xs[2], xs[3], xs[4])?))
        }
        // `c_trX` (`Rules/Data.hs:1052`): the base is `transpX-D`.
        Term::Def(q, _)
            if ix.as_ref().is_some_and(|x| x.trx == q)
                && is_n_applies(tc, a0, n_pars + d.n_ixs as usize + 2) =>
        {
            let es: Vec<Elim> = tc.st.terms.spine(a0).to_vec();
            let (Some(xs), Some(ix)) = (all_apply(&es), ix.as_ref()) else {
                return crate::monad::base::impossible();
            };
            Ok(KanOutcome::Yes(super::kan_ix::transp_over_trx(
                tc, a, ix, as_, &xs,
            )?))
        }
        _ => Ok(KanOutcome::No {
            blocked: both(both(sc_blk, a.phi_blk.clone()), blk_of(&sa0)),
            overrides: Vec::new(),
        }),
    }
}

/// `trD δ φ x`.  `compData (Just trD) … DoTransp` rewrites *every* transport
/// at `D δ` (with parameters) to `trD δ φ x`, so the transport over the
/// family is `trD`'s redex; it is written as that transport, which reduces
/// here to what `trD`'s clauses give.
pub(crate) fn tr_d(b: &mut Build<'_, '_>, l: TermId, ba: TermId, phi: TermId, x: TermId) -> TCM<TermId> {
    let t_trans = get_primitive_term_(b.tc, PrimitiveId::PrimTrans)?;
    let t = b.happ(t_trans, l);
    let t = b.app(t, ba);
    let t = b.app(t, phi);
    Ok(b.app(t, x))
}

/// The `hcomp` clause of a HIT's `trD` (`Rules/Data.hs:1018`):
///
/// ```haskell
/// -- trD δ x φ (hcomp [hφ ↦ u] u0) ↦ rhsHComp
/// rhsHComp = hcomp rhsTy [(hphi, lam "i" $ \ i -> ilam "o" $ \ o -> trD δ φ (u <@> i <..> o))]
///                  (trD δ φ u0)
/// hcomp ty sys u0 = … face <- foldr max (pure iz) (map fst sys)
///                     sys <- lam "i'" $ \ i -> combineSys l ty [(phi, u <@> i) | (phi,u) <- sys]
///                     pure tHComp <#> l <#> ty <#> pure face <@> pure sys <@> u0
/// ```
fn transp_over_hcomp(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    hphi: TermId,
    u: TermId,
    u0: TermId,
) -> TCM<TermId> {
    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let mut b = Build::new(tc);
    let (l_o, ba_o, phi_o, u_o) = (b.open(a.l), b.open(a.ba), b.open(a.phi), b.open(u));
    let l1 = b.app(a.l, io);
    let ty1 = b.app(a.ba, io);
    let (l1_o, ty1_o, hphi_o) = (b.open(l1), b.open(ty1), b.open(hphi));
    let face = b.imax(hphi, iz)?;
    let sys = b.lam("i'", |b, i| {
        let side = b.ilam("o", |b, o| {
            let (uv, iv, ov) = (b.get(u_o), b.var(i), b.var(o));
            let t = b.app(uv, iv);
            let t = b.iapp(t, ov);
            let (l, ba, phi) = (b.get(l_o), b.get(ba_o), b.get(phi_o));
            tr_d(b, l, ba, phi, t)
        })?;
        let (l1, ty1, hp) = (b.get(l1_o), b.get(ty1_o), b.get(hphi_o));
        combine_sys(b, l1, ty1, &[(hp, side)])
    })?;
    let base = tr_d(&mut b, a.l, a.ba, a.phi, u0)?;
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, ty1);
    let t = b.happ(t, face);
    let t = b.app(t, sys);
    Ok(b.app(t, base))
}

/// A constructor's fields as `defineConClause` sees them:
/// `TelV prm tcon' <- telViewUpTo npars tcon;
///  (TelV aTel ty, boundary) <- telViewUpToPathBoundary nargs tcon'`.
/// `atel` lives in `prm`; `target` and `boundary` in `prm.aTel`.
pub(crate) struct ConFields {
    pub(crate) atel: crate::syntax_internal::Telescope,
    pub(crate) target: Type,
    pub(crate) boundary: Vec<(u32, TermId, TermId)>,
}

fn constructor_fields_boundary(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::QNameId,
    n_pars: usize,
) -> TCM<ConFields> {
    use crate::monad::state::Defn;
    let Some(def) = tc.st.def_id(c).and_then(|d| tc.st.definition(d)) else {
        return refuse("transp at a data type whose constructor is not in the signature");
    };
    let Defn::Constructor(cd) = &def.the_def else {
        return refuse("transp at a data type whose constructor is not a constructor");
    };
    let arity = cd.arity as usize;
    let ty = def.ty.get();
    let (prm, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_pars, ty);
    if prm.len() != n_pars {
        return refuse("transp at a data type whose constructor type has too few parameters");
    }
    let (atel, target, boundary) = tc.add_context_tele(&prm, |tc| {
        crate::rules::lhs::tel_view_up_to_path_boundary(tc, arity, rest)
    })?;
    if atel.len() != arity {
        return refuse("transp at a data type whose constructor type is not a telescope of its arity");
    }
    Ok(ConFields {
        atel,
        target,
        boundary,
    })
}

/// Whether a type is the builtin interval `I` itself.
pub(crate) fn is_interval_type(tc: &Tc<'_>, t: TermId) -> bool {
    let Some(interval) = get_builtin_name(tc.st, BuiltinId::BuiltinInterval) else {
        return false;
    };
    matches!(tc.st.terms.term(t), Term::Def(q, _) if q == interval)
        && tc.st.terms.spine(t).is_empty()
}

/// What `transpTel` does with a field: `Some(Some(l))` for `Type l`
/// (transport it at `l`), `Some(None)` for the interval itself (keep it:
/// `IntervalUniv -> pure Nothing`, then `gTransp Nothing` at a type that
/// does not mention `i` is `axi`, the argument), `None` for anything else
/// (refuse).
fn field_kind(tc: &mut Tc<'_>, dom: DomId) -> TCM<Option<Option<TermId>>> {
    let dd = tc.st.terms.dom(dom).clone();
    let Some(s) = dd.sort else {
        return Ok(None);
    };
    if let Some(l) = ltype_level(tc, s)? {
        return Ok(Some(Some(l)));
    }
    Ok(match field_sort(tc, s)? {
        Sort::IntervalUniv if is_interval_type(tc, dd.value) => Some(None),
        _ => None,
    })
}

/// `trD δ φ (c as0)` (`defineConClause`, `Rules/Data.hs:1119`), for a point
/// or path constructor of a non-indexed type (`mtrX = Nothing`):
///
/// ```haskell
/// as1  <- transpTel aTelI phi as0
/// as01 <- bind "i" $ \ i -> trFillTel aTelI phi as0 i
/// cas1 = applyN u $ map (<@> pure io) delta ++ as1   -- u = Con chead ConOSystem (teleElims aTel boundary)
/// if null boundary then cas1 else
///   hcomp rhsTy [(blineFace, lam "i" $ \ i -> bline <@> neg i)
///               ,(phi      , lam "i" $ \ _ -> ilam "o" $ \ _ -> orig)] cas1
/// blineFace = applyN bsysFace $ map (<@> pure io) delta ++ as1
/// bline = lam "i" $ \ i -> ilam "o" $ \ o ->
///           trD (λ j → δ (j ∨ i)) (phi ∨ i) (applyN bsys (map (<@> i) delta ++ as01 i) <..> o)
/// (bsysFace, bsys) = combineSys' l ty [(neg i, pElem l), (i, pElem r) | (i,(l,r)) <- boundary]
/// ```
///
/// `orig`, the constructor pattern at `δ i0`, is the base itself.
fn data_transp_con(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    n_pars: usize,
    as_: &[TermId],
    a0: TermId,
    ch: crate::syntax_internal::ConHeadId,
    cname: crate::syntax_internal::QNameId,
    ix: Option<&super::kan_ix::IxData>,
) -> TCM<KanOutcome> {
    use crate::substitute as S;
    let cf = constructor_fields_boundary(tc, cname, n_pars)?;
    let m = cf.atel.len();
    if as_.len() < n_pars {
        return refuse("transp at a data type applied to fewer than its parameters");
    }
    // `as0`: the arguments, an `IApply`'s being its interval argument (what
    // the pattern's `varBoundary` binds).
    let es: Vec<Elim> = tc.st.terms.spine(a0).to_vec();
    if es.len() != m {
        return refuse("transp at a data type whose base constructor is not fully applied");
    }
    let mut as0 = Vec::with_capacity(m);
    for (k, e) in es.iter().enumerate() {
        let var_k = (m - 1 - k) as u32;
        let is_bnd = cf.boundary.iter().any(|(r, _, _)| *r == var_k);
        match (*e, is_bnd) {
            (Elim::Apply(_, t), false) => as0.push(t),
            (Elim::IApply(_, _, r), true) => as0.push(r),
            _ => {
                return refuse(
                    "transp at a data type whose base's spine does not match its constructor's boundary",
                )
            }
        }
    }
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    // `aTelI`, in Γ, i: the parameters are the family's own arguments.
    let delta = &as_[..n_pars];
    let rev_as: Vec<TermId> = delta.iter().rev().copied().collect();
    let rho_i = S::parallel_s(&mut tc.st.terms, &rev_as);
    let atel_i = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho_i, &cf.atel);
    let as1 = transp_tel(tc, &atel_i, a.phi, &as0)?;
    // `δ i1`, in Γ.
    let sub_i1 = S::cons_s(&mut tc.st.terms, io, S::id_s());
    let delta1: Vec<TermId> = delta
        .iter()
        .map(|t| S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub_i1, *t))
        .collect();
    // σ1 : Γ ⊢ (δ i1, as1) : Δ.aTel.
    let mut s1: Vec<TermId> = as1.iter().rev().copied().collect();
    s1.extend(delta1.iter().rev().copied());
    let sigma1 = S::parallel_s(&mut tc.st.terms, &s1);
    // `cas1`, with `teleElims aTel boundary`.
    let mut elims = Vec::with_capacity(m);
    for (k, e) in cf.atel.entries.iter().enumerate() {
        let var_k = (m - 1 - k) as u32;
        match cf.boundary.iter().find(|(r, _, _)| *r == var_k) {
            Some(&(_, x, y)) => {
                let x1 = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma1, x);
                let y1 = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma1, y);
                elims.push(Elim::IApply(x1, y1, as1[k]));
            }
            None => {
                let info = tc.st.terms.dom(e.dom).info;
                elims.push(Elim::Apply(info, as1[k]));
            }
        }
    }
    let cas1 = tc
        .st
        .terms
        .con(Tier::Scratch, ch, agda_syntax::common::ConOrigin::ConOSystem, &elims);
    // `base | Just trX <- mtrX = trX (δ i1) (sym trx') phi cas1`.
    let as01 = if ix.is_some() || !cf.boundary.is_empty() {
        tr_fill_tel(tc, &atel_i, a.phi, &as0)?
    } else {
        Vec::new()
    };
    let ixcon = match ix {
        Some(ix) => Some(super::kan_ix::indexed_con_base(
            tc, a, ix, as_, &cf, sigma1, &as01, cas1,
        )?),
        None => None,
    };
    // `base`: `cas1`, or `trX (δ i1) (sym trx') phi cas1`.
    let base = ixcon.as_ref().map_or(cas1, |c| c.base);
    if cf.boundary.is_empty() {
        return Ok(KanOutcome::Yes(base));
    }

    // "We have to correct the boundary for path constructors."
    let (bface, belem) = boundary_system(tc, &cf)?;
    let bface1 = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma1, bface);
    // `q2_f`, for an indexed family (`Rules/Data.hs:1243`).
    let ixfill = match (ix, ixcon.as_ref()) {
        (Some(ix), Some(con)) => {
            Some((ix, con, super::kan_ix::indexed_con_fill(tc, a, ix, as_, con)?))
        }
        _ => None,
    };
    // σ_i : Γ, i ⊢ (δ i, as01 i) : Δ.aTel, and `v0 = bsys[δ i, as01 i]`.
    let mut si: Vec<TermId> = as01.iter().rev().copied().collect();
    si.extend(delta.iter().rev().copied());
    let sigma_i = S::parallel_s(&mut tc.st.terms, &si);
    let v0_i = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma_i, belem);

    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let mut b = Build::new(tc);
    let (l_o, ba_o, phi_o) = (b.open(a.l), b.open(a.ba), b.open(a.phi));
    let a0_o = b.open(a0);
    let bface_o = b.open(bface1);
    let l1 = b.app(a.l, io);
    let ty1 = b.app(a.ba, io);
    let (l1_o, ty1_o) = (b.open(l1), b.open(ty1));
    let phi_iz = b.imax(a.phi, iz)?;
    let face = b.imax(bface1, phi_iz)?;
    let sys = b.lam("i'", |b, i| {
        let iv = b.var(i);
        let r = b.ineg(iv)?;
        // `bline <@> r`.
        let r_o = b.open(r);
        let s1 = b.ilam("o", |b, o| {
            let rv = b.get(r_o);
            // `v0` is in Γ, i; here it is at depth `k` over Γ, with i := r.
            let k = b.depth();
            let up = S::raise_s(&mut b.tc.st.terms, k);
            let sig = S::cons_s(&mut b.tc.st.terms, rv, up);
            let v = S::apply_subst_term(&mut b.tc.st.terms, Tier::Scratch, sig, v0_i);
            let ov = b.var(o);
            let vo = b.iapp(v, ov);
            // `caseMaybe mtrX squeezedv0 $ \ trX -> …`.
            if let Some((ix, con, fill)) = &ixfill {
                return super::kan_ix::indexed_squeeze(b, a, ix, as_, con, fill, rv, vo);
            }
            let lf = b.lam("j", |b, j| {
                let (lv, jv, rv) = (b.get(l_o), b.var(j), b.get(r_o));
                let x = b.imax(jv, rv)?;
                Ok(b.app(lv, x))
            })?;
            let af = b.lam("j", |b, j| {
                let (av, jv, rv) = (b.get(ba_o), b.var(j), b.get(r_o));
                let x = b.imax(jv, rv)?;
                Ok(b.app(av, x))
            })?;
            let (phi, rv) = (b.get(phi_o), b.get(r_o));
            let pr = b.imax(phi, rv)?;
            tr_d(b, lf, af, pr, vo)
        })?;
        let s2 = b.ilam("o", |b, _| Ok(b.get(a0_o)))?;
        let (l1, ty1) = (b.get(l1_o), b.get(ty1_o));
        let (bf, ph) = (b.get(bface_o), b.get(phi_o));
        combine_sys(b, l1, ty1, &[(bf, s1), (ph, s2)])
    })?;
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, ty1);
    let t = b.happ(t, face);
    let t = b.app(t, sys);
    Ok(KanOutcome::Yes(b.app(t, base)))
}

/// `(bsysFace, bsys) = combineSys' l ty [(neg i, pElem l), (i, pElem r) | (i,(l,r)) <- boundary]`
/// in Δ.aTel, where `LEl l ty <- toLType ty` is the constructor's target.
fn boundary_system(tc: &mut Tc<'_>, cf: &ConFields) -> TCM<(TermId, TermId)> {
    let Some(l) = ltype_level(tc, cf.target.sort)? else {
        return refuse("transp at a path constructor whose target is not in Type _");
    };
    let mut b = Build::new(tc);
    let mut xs: Vec<(TermId, TermId)> = Vec::new();
    for &(r, x, y) in &cf.boundary {
        let rv = b.tc.st.terms.var(Tier::Scratch, r, &[]);
        let nr = b.ineg(rv)?;
        let (x_o, y_o) = (b.open(x), b.open(y));
        let px = b.ilam("o", |b, _| Ok(b.get(x_o)))?;
        let py = b.ilam("o", |b, _| Ok(b.get(y_o)))?;
        xs.push((nr, px));
        xs.push((rv, py));
    }
    // `combineSys'`: the face is the right fold of `imax`, the element is
    // `combineSys`'s.
    let mut face: Option<TermId> = None;
    for &(psi, _) in xs.iter().rev() {
        face = Some(match face {
            None => psi,
            Some(phi) => b.imax(psi, phi)?,
        });
    }
    let Some(face) = face else {
        return crate::monad::base::impossible();
    };
    let elem = combine_sys(&mut b, l, cf.target.term, &xs)?;
    Ok((face, elem))
}

/// `transpTel (Abs "i" delta) phi args` with every field in `Type l` or the
/// interval itself (`Primitive/Cubical.hs:842`, `flag = False`, no system):
///
/// ```haskell
/// go (ExtendTel t delta) (u:us) phi (a:args) = do
///   s <- reduce $ getSort t
///   … Univ UType l -> l = lam_i (Level l)
///   b  <- gTransp l (Abs "i" t) [] phi a           -- transp l (λ i → t) phi a
///   bf <- bind "i" $ \ i -> gTransp (λ j → l (i ∧ j)) (λ j → t[i ∧ j]) [] (~ i ∨ phi) a
///   (:) (b <$ a) <$> go (lazyAbsApp delta bf) us phi args
/// ```
///
/// `tel` is in context Γ, i (variable 0 the family binder); `phi` and `args`
/// in Γ.
fn transp_tel(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
    phi: TermId,
    args: &[TermId],
) -> TCM<Vec<TermId>> {
    super::kan_ix::transp_sys_tel(tc, tel, &[], phi, args)
}

/// `trFillTel aTelI phi as0 i` (`Primitive/Cubical.hs:1020`), in Γ, i:
/// `transpTel (Abs "j" aTelI[i := j ∧ i]) (~ i ∨ phi) as0`.  `tel` is in
/// Γ, i; `phi` and `args` in Γ.
pub(crate) fn tr_fill_tel(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
    phi: TermId,
    args: &[TermId],
) -> TCM<Vec<TermId>> {
    use crate::substitute as S;
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let v1 = tc.st.terms.var(Tier::Scratch, 1, &[]);
    let ji = crate::primitive::cubical::base::imin(tc, v0, v1)?;
    let r2 = S::raise_s(&mut tc.st.terms, 2);
    let sig = S::cons_s(&mut tc.st.terms, ji, r2);
    let line = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sig, tel);
    let ni = crate::primitive::cubical::base::ineg(tc, v0)?;
    let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi);
    let face = crate::primitive::cubical::base::imax(tc, ni, phi1)?;
    let args1: Vec<TermId> = args
        .iter()
        .map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t))
        .collect();
    transp_tel(tc, &line, face, &args1)
}

/* -------------------------------------------------------------------------- */
/* Records: defineCompKitR                                                    */
/* -------------------------------------------------------------------------- */

/// `CType`, without its payload: what `toCType` said about a field.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldKind {
    /// `LType (LEl l t)`: a field in `Type l`.
    L,
    /// `ClosedType s q`: a field in `SSet` whose type is a closed `Def`.
    Closed,
}

/// `reduce (getSort ty)`, refusing on a blocked sort.
///
/// Upstream decides the kit once, when the record is defined
/// (`addCompositionForRecord`); this port decides it here, at the
/// projection.  The two agree unless the sort was an unsolved meta then and
/// is a solved one now, so a sort still blocked here is refused rather than
/// read either way.
pub(crate) fn field_sort(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> TCM<Sort> {
    match crate::conversion::sorts::reduce_sort(tc, s)? {
        Blocked::Blocked(..) => refuse(
            "the Kan operations of a record whose field sort is an unsolved meta \
             (Rules/Record/Cubical.hs defineCompKitR decides at definition time)",
        ),
        Blocked::NotBlocked(_, s) => Ok(tc.st.terms.view_sort(s)),
    }
}

/// `toCType`, for a field's `Dom Type`.
fn to_ctype(tc: &mut Tc<'_>, dom: DomId) -> TCM<Option<FieldKind>> {
    let d = tc.st.terms.dom(dom).clone();
    let Some(s) = d.sort else {
        return refuse("toCType: a record field without a sort");
    };
    Ok(match field_sort(tc, s)? {
        Sort::Univ(Univ::UType, _) => Some(FieldKind::L),
        Sort::Univ(Univ::USSet, _) => {
            let t = kan_whnf(tc, d.value)?.ignore();
            match tc.st.terms.view(t) {
                Term::Def(_, _) if tc.st.terms.spine(t).is_empty() => Some(FieldKind::Closed),
                _ => None,
            }
        }
        _ => None,
    })
}

/// `lTypeLevel <$> toLType`, for a sort: `Some (Level l)` at `Type l`.
pub(crate) fn ltype_level(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> TCM<Option<TermId>> {
    Ok(match field_sort(tc, s)? {
        Sort::Univ(Univ::UType, l) => Some(tc.st.terms.level_term(Tier::Scratch, l)),
        _ => None,
    })
}

/// `recComp`'s `transp-R` / `hcomp-R` (`Rules/Record/Cubical.hs:78`
/// `defineCompKitR`, `defineKanOperationR`; `Rules/Data.hs:1339`
/// `defineTranspForFields` and `:1505` `defineHCompForFields`), applied to
/// the arguments in hand and to the projection that follows them.
///
/// `None` is "no such kit": some field (or, for `hcomp`, the record type
/// itself) is not of the shape `toCType`/`toLType` accept, and upstream
/// falls back.
///
/// # Deviation from the Haskell original
///
/// Upstream generates two functions per record when the record is defined,
/// with one copattern clause per field plus a `φ = i1` clause:
///
/// ```haskell
/// transp-R δ i1 a0 = a0                          -- conPFallThrough
/// transp-R δ φ  u0 .f = body_f                    -- for every field f
/// ```
///
/// and `primTransHComp` reduces `transp {R δ} φ u0` to `transp-R (λ i → δ) φ
/// u0`.  That term is only ever *reduced* by the projection the `doR` guard
/// waited for, and the `φ = i1` clause never fires there, because
/// `primTransHComp` has already answered at `φ = i1` and the fall-through
/// takes every other `φ` to the field clauses (`CompiledClause/Match.hs:198`).
/// So this port computes `body_f` -- the *same* term, built by the *same*
/// construction over the same generic telescope Γ and then instantiated at
/// the arguments -- at the projection, and drops the projection
/// ([`KanOutcome::YesProj`]).  No `transp-R` is ever named.
///
/// The one place a generated name would be *visible* is `hcomp-R`'s filler,
/// `fillR = λ i → hcomp-R δ (φ ∨ ~ i) … w0`, which sits inside the field
/// types.  It is written here as `primHComp {R δ} (φ ∨ ~ i) … w0`, which
/// reduces to `hcomp-R …` under every projection, i.e. to the same thing.
fn record_kit(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    q: crate::syntax_internal::QNameId,
    r: &crate::monad::state::RecordData,
    as_: &[TermId],
) -> TCM<Option<KanOutcome>> {
    let _site = crate::syntax_internal::subst_stats::site(crate::syntax_internal::subst_stats::Site::RecordKit);
    let m = r.fields.len();
    let n = r.tel.len() - m;
    let fsts: Vec<DomId> = r.tel.entries[n..].iter().map(|e| e.dom).collect();
    match a.cmd {
        Cmd::Transp => {
            // `fsT' <- traverse (traverse (MaybeT . toCType)) fsT`.
            let mut kinds = Vec::with_capacity(m);
            for &d in &fsts {
                match to_ctype(tc, d)? {
                    Some(k) => kinds.push(k),
                    None => return Ok(None),
                }
            }
            // "Optimisation: If the record has no parameters then we can
            // ditch the transport."
            if n == 0 {
                return Ok(Some(KanOutcome::Yes(a.u0)));
            }
            let k = projected_field(r, a.next_proj)?;
            let body = transp_field_body(tc, r, n, &fsts, &kinds, k)?;
            // `Def transpR [] `apply` (map (fmap lam_i) as ++ [phi, u0])`.
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let mut gamma = vec![a.u0, a.phi];
            for &x in as_.iter().rev() {
                gamma.push(
                    tc.st
                        .terms
                        .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("i"), x)),
                );
            }
            let rho = crate::substitute::parallel_s(&mut tc.st.terms, &gamma);
            let v = crate::substitute::defer(&mut tc.st.terms, rho, body);
            Ok(Some(KanOutcome::YesProj(v)))
        }
        Cmd::HComp => {
            // `fsT' <- traverse (traverse (MaybeT . toLType)) fsT;
            //  rect' <- MaybeT $ toLType rect`.
            for &d in &fsts {
                let Some(s) = tc.st.terms.dom(d).sort else {
                    return refuse("toLType: a record field without a sort");
                };
                if ltype_level(tc, s)?.is_none() {
                    return Ok(None);
                }
            }
            let Some(did) = tc.st.def_id(q) else {
                return refuse("hcomp at a record whose definition is not in the signature");
            };
            let Some(def) = tc.st.definition(did) else {
                return refuse("hcomp at a record whose definition is not decoded");
            };
            let dty: Type = def.ty.get();
            let (_, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, dty);
            let rsort = match tc.st.terms.view(target.term) {
                Term::Sort(s) => s,
                _ => return refuse("hcomp at a record whose type does not end in a sort"),
            };
            let Some(rlvl) = ltype_level(tc, rsort)? else {
                return Ok(None);
            };
            let k = projected_field(r, a.next_proj)?;
            let Some(u) = a.u else {
                return crate::monad::base::impossible();
            };
            let body = hcomp_field_body(tc, q, r, n, rlvl, k)?;
            // `Def hCompR [] `apply` (as ++ [phi, u, u0])`.
            let mut gamma = vec![a.u0, u, a.phi];
            gamma.extend(as_.iter().rev().copied());
            let rho = crate::substitute::parallel_s(&mut tc.st.terms, &gamma);
            let v = crate::substitute::defer(&mut tc.st.terms, rho, body);
            Ok(Some(KanOutcome::YesProj(v)))
        }
    }
}

/// The field the elimination after the primitive projects.
fn projected_field(
    r: &crate::monad::state::RecordData,
    p: Option<crate::syntax_internal::QNameId>,
) -> TCM<usize> {
    let Some(p) = p else {
        return refuse("a record Kan operation eliminated by something other than a projection");
    };
    match r.fields.iter().position(|f| f.thing == p) {
        Some(k) => Ok(k),
        None => refuse("a record Kan operation projected by a name that is not one of its fields"),
    }
}

/// `defineTranspForFields` with `pathCons = Nothing`, the body of field `kk`,
/// in Γ = (δ : Δ^I) (φ : I) (u0 : R (δ i0)).
///
/// ```haskell
/// fsT_tel = (liftS 1 (raiseS (size tel - size deltaI)) `composeS` sub params) `applySubst` fsT
/// tau = parallelS $ us ++! (phi `iMax` iNeg (var 0))
///                 : map' (\ d -> Lam defaultArgInfo $ Abs "i" $ raise 1 d `apply` [argN $ (iMin (var 0) (var 1))]) ds
///   where (us, phi:ds) = splitAt' (size tel - size gamma') $ reverse (raise 1 (map' unArg (teleArgs tel)))
/// go acc ((fname,field_ty) : ps) = do
///   let filled_ty = parallelS (tau `applySubst` acc) `applySubst` field_ty
///   b <- mkBody (fname,filled_ty)
///   bs <- go (b : acc) ps
/// mkBody (field, filled_ty') = case unDom filled_ty' of
///   LType (LEl l _) -> transp <#> lam_i (Level l) <@> lam_i (unEl filled_ty) <@> phi <@> field
///   ClosedType{}    -> field
/// ```
///
/// with `the_fields = [var 0 `applyProj` f | f <- fns]` and `the_phi = var 1`.
fn transp_field_body(
    tc: &mut Tc<'_>,
    r: &crate::monad::state::RecordData,
    n: usize,
    fsts: &[DomId],
    kinds: &[FieldKind],
    kk: usize,
) -> TCM<TermId> {
    use crate::substitute as S;
    let t_trans = get_primitive_term_(tc, PrimitiveId::PrimTrans)?;
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let sym_i = agda_utils::intern("i");
    let var = |tc: &mut Tc<'_>, i: u32| tc.st.terms.var(Tier::Scratch, i, &[]);

    // `liftS 1 (raiseS 2) `composeS` expS n`: a Δ variable `d` (from the
    // end) becomes `var (d + 3) @ i` in Ξ, i.
    let v0 = var(tc, 0);
    let mut sig = Vec::with_capacity(n);
    for d in 0..n as u32 {
        let x = var(tc, d + 3);
        sig.push(S::apply_elims(&mut tc.st.terms, Tier::Scratch, x, &[Elim::Apply(info, v0)]));
    }
    let sig = S::parallel_s(&mut tc.st.terms, &sig);

    // `tau`, from Ξ, i to Ξ.
    let mut tau = Vec::with_capacity(n + 2);
    tau.push(var(tc, 1));
    let v2 = var(tc, 2);
    let nv0 = crate::primitive::cubical::base::ineg(tc, v0)?;
    tau.push(crate::primitive::cubical::base::imax(tc, v2, nv0)?);
    for rr in 0..n as u32 {
        let d = var(tc, 4 + rr);
        let (a0, a1) = (var(tc, 0), var(tc, 1));
        let m = crate::primitive::cubical::base::imin(tc, a0, a1)?;
        let body = S::apply_elims(&mut tc.st.terms, Tier::Scratch, d, &[Elim::Apply(info, m)]);
        tau.push(tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, body)));
    }
    let tau = S::parallel_s(&mut tc.st.terms, &tau);

    let mut acc: Vec<TermId> = Vec::with_capacity(kk + 1);
    for k in 0..=kk {
        let rho1 = S::lift_s(&mut tc.st.terms, k as u32, sig);
        let mut taub = Vec::with_capacity(k);
        for &b in acc.iter().rev() {
            taub.push(S::defer(&mut tc.st.terms, tau, b));
        }
        let rho2 = S::parallel_s(&mut tc.st.terms, &taub);
        let d1 = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho1, fsts[k]);
        let d2 = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho2, d1);
        let u0 = var(tc, 0);
        let field = S::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            u0,
            &[Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, r.fields[k].thing)],
        );
        let b = match kinds[k] {
            FieldKind::Closed => field,
            FieldKind::L => {
                let dd = tc.st.terms.dom(d2).clone();
                let Some(s) = dd.sort else {
                    return crate::monad::base::impossible();
                };
                let Some(l) = ltype_level(tc, s)? else {
                    return crate::monad::base::impossible();
                };
                let lvl = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, l));
                let fam = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, dd.value));
                let phi = var(tc, 1);
                let mut b = Build::new(tc);
                let t = b.happ(t_trans, lvl);
                let t = b.app(t, fam);
                let t = b.app(t, phi);
                b.app(t, field)
            }
        };
        acc.push(b);
    }
    Ok(acc[kk])
}

/// `defineHCompForFields`, the body of field `kk`, in Γ = (δ : Δ) (φ : I)
/// (u : (i : I) → Partial φ (R δ)) (u0 : R δ).
///
/// ```haskell
/// fillTerm = lam "i" $ \ i -> do
///   psi  <- pure imax <@> phi <@> (pure ineg <@> i)
///   u <- lam "j" (\ j -> pure por <#> lvl <@> phi <@> (pure ineg <@> i)
///                                 <#> lam "_" (\ o -> rect)
///                                 <@> (w <@> (pure imin <@> i <@> j))
///                                 <@> lam "_" (\ o -> w0))
///   pure $ Def theName [] `apply` (args ++! [argN psi, argN u, argN u0])
/// fsT' = raiseS ((size gamma - size delta) + 1) `applySubst` fsT
/// filled_types = parallelS [raise 1 fillTerm `apply` [argN $ var 0] `applyProj` (unArg fn)
///                          | fn <- reverse fns] `applySubst` flattenTel fsT'
/// mkBody (fname, filled_ty') = do
///   l <- reduce $ lTypeLevel $ unDom filled_ty'
///   comp (lam_i (Level l)) (lam_i (unEl filled_ty')) phi
///        (lam "i" $ \ i -> ilam "o" $ \ o -> proj $ w <@> i <..> o) (proj w0)
/// ```
///
/// `Def theName` is `primHComp {R δ}`; see [`record_kit`].
fn hcomp_field_body(
    tc: &mut Tc<'_>,
    q: crate::syntax_internal::QNameId,
    r: &crate::monad::state::RecordData,
    n: usize,
    rlvl: TermId,
    kk: usize,
) -> TCM<TermId> {
    use crate::substitute as S;
    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let t_por = get_primitive_term_(tc, PrimitiveId::PrimPOr)?;
    let m = r.fields.len();
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let sym_i = agda_utils::intern("i");

    // `rect` and its level in Γ: `raiseS 3`.
    let mut es = Vec::with_capacity(n);
    for (j, e) in r.tel.entries[..n].iter().enumerate() {
        let di = tc.st.terms.dom(e.dom).info;
        let v = tc.st.terms.var(Tier::Scratch, (n - 1 - j + 3) as u32, &[]);
        es.push(Elim::Apply(di, v));
    }
    let rect = tc.st.terms.def(Tier::Scratch, q, &es);
    let lvl = S::raise(&mut tc.st.terms, Tier::Scratch, 3, rlvl);

    // `fillTerm`, in Γ.
    let fill = {
        let mut b = Build::new(tc);
        let lvl_o = b.open(lvl);
        let rect_o = b.open(rect);
        let phi_v = b.tc.st.terms.var(Tier::Scratch, 2, &[]);
        let w_v = b.tc.st.terms.var(Tier::Scratch, 1, &[]);
        let w0_v = b.tc.st.terms.var(Tier::Scratch, 0, &[]);
        let (phi_o, w_o, w0_o) = (b.open(phi_v), b.open(w_v), b.open(w0_v));
        b.lam("i", |b, i| {
            let iv = b.var(i);
            let phiv = b.get(phi_o);
            let ni = b.ineg(iv)?;
            let psi = b.imax(phiv, ni)?;
            let i_o = b.open(iv);
            let uu = b.lam("j", |b, j| {
                let lv = b.get(lvl_o);
                let phiv = b.get(phi_o);
                let iv = b.get(i_o);
                let ni = b.ineg(iv)?;
                let ty = b.lam("_", |b, _| Ok(b.get(rect_o)))?;
                let jv = b.var(j);
                let ij = b.imin(iv, jv)?;
                let wv = b.get(w_o);
                let wij = b.app(wv, ij);
                let base = b.lam("_", |b, _| Ok(b.get(w0_o)))?;
                let t = b.happ(t_por, lv);
                let t = b.app(t, phiv);
                let t = b.app(t, ni);
                let t = b.happ(t, ty);
                let t = b.app(t, wij);
                Ok(b.app(t, base))
            })?;
            let lv = b.get(lvl_o);
            let rv = b.get(rect_o);
            let w0v = b.get(w0_o);
            let t = b.happ(t_hcomp, lv);
            let t = b.happ(t, rv);
            let t = b.happ(t, psi);
            let t = b.app(t, uu);
            Ok(b.app(t, w0v))
        })?
    };

    // `filled_types`: flatten `raiseS 4 fsT`, substitute every field by the
    // filler's projection.
    let fs_tel = crate::syntax_internal::Tele {
        entries: r.tel.entries[n..].to_vec(),
    };
    let raised = crate::telescope::raise_tele(&mut tc.st.terms, Tier::Scratch, 4, &fs_tel);
    let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &raised);
    let fill1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, fill);
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let fill_i = S::apply_elims(&mut tc.st.terms, Tier::Scratch, fill1, &[Elim::Apply(info, v0)]);
    let mut projs = Vec::with_capacity(m);
    for f in r.fields.iter().rev() {
        projs.push(S::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            fill_i,
            &[Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, f.thing)],
        ));
    }
    let rho = S::parallel_s(&mut tc.st.terms, &projs);
    let filled = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, flat[kk]);
    let fd = tc.st.terms.dom(filled).clone();
    let Some(fs) = fd.sort else {
        return crate::monad::base::impossible();
    };
    let Some(l) = ltype_level(tc, fs)? else {
        return crate::monad::base::impossible();
    };
    let lvl_fam = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, l));
    let ty_fam = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, fd.value));
    let fname = r.fields[kk].thing;

    let mut b = Build::new(tc);
    let w_v = b.tc.st.terms.var(Tier::Scratch, 1, &[]);
    let w_o = b.open(w_v);
    let sys = b.lam("i", |b, i| {
        b.ilam("o", |b, o| {
            let wv = b.get(w_o);
            let iv = b.var(i);
            let ov = b.var(o);
            let t = b.app(wv, iv);
            let t = b.iapp(t, ov);
            Ok(S::apply_elims(
                &mut b.tc.st.terms,
                Tier::Scratch,
                t,
                &[Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, fname)],
            ))
        })
    })?;
    let w0_v = b.tc.st.terms.var(Tier::Scratch, 0, &[]);
    let w0f = S::apply_elims(
        &mut b.tc.st.terms,
        Tier::Scratch,
        w0_v,
        &[Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, fname)],
    );
    let phi_v = b.tc.st.terms.var(Tier::Scratch, 2, &[]);
    mk_comp(&mut b, lvl_fam, ty_fam, phi_v, sys, w0f)
}

/* -------------------------------------------------------------------------- */
/* Function types                                                             */
/* -------------------------------------------------------------------------- */

/// How `doPiKanOp` transports along the domain: `trFibrantDomain`.
#[derive(Clone, Copy)]
enum TrA {
    /// `\ iOrNot phi a0 -> transp (λ j → la <@> iOrNot j) (λ j → bA <@> iOrNot j) phi a0`.
    Transp { la: Opened, ba: Opened },
    /// `\ _ _ a0 -> a0`: a lock, or the interval itself.
    Id,
}

/// `doPiKanOp`.
///
/// ```haskell
/// caseMaybeM (toLevel' . absBody . snd . famThing $ ab) (return Nothing) $ \ _ -> do
/// trFibrantDomain <- …
/// caseMaybe trFibrantDomain (return Nothing) $ \trA -> Just <$> do
/// phi <- open . unArg $ ignoreBlocking $ kanOpCofib cmd
/// u0  <- open . unArg $ kanOpBase cmd
/// glam (getArgInfo (fst $ famThing ab)) (absName $ snd $ famThing ab) $ \u1 -> do
///   case (cmd, ab) of
///     (HCompOp _ u _, IsNot (a , b)) -> do
///       bT <- (raise 1 b `absApp`) <$> u1
///       u <- open (raise 1 (unArg u))
///       pure tHComp <#> (Level <$> toLevel bT) <#> pure (unEl bT) <#> phi
///         <@> lam "i" (\ i -> ilam "o" $ \ o -> gApply (getHiding a) (u <@> i <..> o) u1)
///         <@> gApply (getHiding a) u0 u1
///     (TranspOp _ _, IsFam (a , b)) -> do
///       let v i = trA (imax i . ineg) (imax phi i) u1
///           bB v = consS v (liftS 1 $ raiseS 1) `applySubst` (absBody b)
///       bT <- bind "i" $ \ x -> fmap bB . v $ x
///       pure tTrans <#> (tLam <$> traverse (fmap Level . toLevel) bT)
///                   <@> (pure . tLam $ unEl <$> bT) <@> phi
///                   <@> gApply (getHiding a) u0 (v (pure iz))
/// ```
fn do_pi_kan_op(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    dom: DomId,
    cod: Abs<Type>,
) -> TCM<Option<TermId>> {
    let fam = a.cmd == Cmd::Transp;
    // "We must guarantee that the codomain is a fibrant type."
    if type_level(tc, cod.body.sort)?.is_none() {
        return Ok(None);
    }
    let d = tc.st.terms.dom(dom).clone();
    let Some(dsort) = d.sort else {
        return refuse("doPiKanOp: a Pi domain without a sort");
    };
    let dinfo = d.info;
    let hiding = tc.st.terms.arg_info(dinfo).hiding;

    // `trFibrantDomain`.  For a family, `f a = lam "i" (const (pure a))`
    // rebinds the family's own variable (index 0 of `a`): `pure`, not
    // `open`, so nothing is raised.
    let rebind = |tc: &mut Tc<'_>, t: TermId| -> TermId {
        if fam {
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            tc.st
                .terms
                .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("i"), t))
        } else {
            t
        }
    };
    let s = crate::conversion::sorts::reduce_sort(tc, dsort)?.ignore();
    let tra_raw: Option<Option<(TermId, TermId)>> = match tc.st.terms.view_sort(s) {
        // "We're looking at a fibrant Pi with fibrant domain: Transport
        // backwards along the domain."
        Sort::Univ(Univ::UType, lx) => {
            let lt = tc.st.terms.level_term(Tier::Scratch, lx);
            let la = rebind(tc, lt);
            let ba = rebind(tc, d.value);
            Some(Some((la, ba)))
        }
        // "We're looking a fibrant Pi whose domain is a lock: No need to do
        // anything."
        Sort::LockUniv => Some(None),
        // "We're looking at an unmarked path type. Make sure that the domain
        // is actually the interval before continuing without an adjustment,
        // though!"
        Sort::IntervalUniv => {
            let x = kan_whnf(tc, d.value)?.ignore();
            let interval = get_builtin_name(tc.st, BuiltinId::BuiltinInterval);
            match tc.st.terms.view(x) {
                Term::Def(q, _) if Some(q) == interval && tc.st.terms.spine(x).is_empty() => {
                    Some(None)
                }
                _ => None,
            }
        }
        _ => None,
    };
    let Some(tra_raw) = tra_raw else {
        return Ok(None);
    };

    let t_trans = get_primitive_term_(tc, PrimitiveId::PrimTrans)?;
    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;

    let mut b = Build::new(tc);
    let tra = match tra_raw {
        Some((la, ba)) => TrA::Transp {
            la: b.open(la),
            ba: b.open(ba),
        },
        None => TrA::Id,
    };
    let phi = b.open(a.phi);
    let u0 = b.open(a.u0);
    let cod_name = cod.name.as_str().to_owned();

    let v = match a.cmd {
        Cmd::HComp => {
            let Some(u) = a.u else {
                return crate::monad::base::impossible();
            };
            b.glam(dinfo, &cod_name, |b, u1l| {
                let u1 = b.var(u1l);
                // `bT <- (raise 1 b `absApp`) <$> u1`
                // `raise 1` of an abstraction lifts past its binder; a
                // `NoAbs` body is not under one.
                let rho = crate::substitute::raise_s(&mut b.tc.st.terms, 1);
                let rho = match cod.kind {
                    AbsKind::Abs => crate::substitute::lift_s(&mut b.tc.st.terms, 1, rho),
                    AbsKind::NoAbs => rho,
                };
                let cod_up = Abs {
                    name: cod.name,
                    kind: cod.kind,
                    body: crate::substitute::apply_subst_type(
                        &mut b.tc.st.terms,
                        Tier::Scratch,
                        rho,
                        cod.body,
                    ),
                };
                let bt = crate::substitute::abs_app_ty(&mut b.tc.st.terms, Tier::Scratch, cod_up, u1);
                let Some(lvl) = type_level(b.tc, bt.sort)? else {
                    return crate::monad::base::impossible();
                };
                // `u <- open (raise 1 (unArg u))`, opened *here*.
                let u_up = crate::substitute::raise(&mut b.tc.st.terms, Tier::Scratch, 1, u);
                let u_o = b.open(u_up);
                let u1_o = b.open(u1);
                let sys = b.lam("i", |b, i| {
                    b.ilam("o", |b, o| {
                        let uu = b.get(u_o);
                        let iv = b.var(i);
                        let ov = b.var(o);
                        let x = b.app(uu, iv);
                        let x = b.iapp(x, ov);
                        let u1v = b.get(u1_o);
                        Ok(b.happly(hiding, x, u1v))
                    })
                })?;
                let u0v = b.get(u0);
                let base = b.happly(hiding, u0v, u1);
                let phiv = b.get(phi);
                let h = b.happ(t_hcomp, lvl);
                let h = b.happ(h, bt.term);
                let h = b.happ(h, phiv);
                let h = b.app(h, sys);
                Ok(b.app(h, base))
            })?
        }
        Cmd::Transp => {
            // `absBody b`, in Γ, i, x.
            let body = abs_body_ty(b.tc, cod);
            b.glam(dinfo, &cod_name, |b, u1l| {
                let u1v = b.var(u1l);
                let u1_o = b.open(u1v);
                // `bT <- bind "i" $ \ x -> fmap bB . v $ x`
                let bt: Abs<Type> = b.bind("i", |b, il| {
                    let iv = b.var(il);
                    let i_o = b.open(iv);
                    let vv = pi_v(b, tra, t_trans, phi, i_o, u1_o)?;
                    // `consS v (liftS 1 $ raiseS 1)`
                    let r1 = crate::substitute::raise_s(&mut b.tc.st.terms, 1);
                    let l1 = crate::substitute::lift_s(&mut b.tc.st.terms, 1, r1);
                    let rho = crate::substitute::cons_s(&mut b.tc.st.terms, vv, l1);
                    Ok(crate::substitute::apply_subst_type(&mut b.tc.st.terms, Tier::Scratch, rho, body))
                })?;
                let Some(lvl) = type_level(b.tc, bt.body.sort)? else {
                    return crate::monad::base::impossible();
                };
                let info = b
                    .tc
                    .st
                    .terms
                    .intern_arg_info(agda_syntax::common::default_arg_info());
                let lvl_fam = b.tc.st.terms.lam(Tier::Scratch, info, Abs::abs(bt.name, lvl));
                let ty_fam = b
                    .tc
                    .st
                    .terms
                    .lam(Tier::Scratch, info, Abs::abs(bt.name, bt.body.term));
                let iz_o = b.open(iz);
                let v0 = pi_v(b, tra, t_trans, phi, iz_o, u1_o)?;
                let u0v = b.get(u0);
                let base = b.happly(hiding, u0v, v0);
                let phiv = b.get(phi);
                let t = b.happ(t_trans, lvl_fam);
                let t = b.app(t, ty_fam);
                let t = b.app(t, phiv);
                Ok(b.app(t, base))
            })?
        }
    };
    Ok(Some(v))
}

/// `v i = trA (imax i . ineg) (imax phi i) u1`.
fn pi_v(
    b: &mut Build<'_, '_>,
    tra: TrA,
    t_trans: TermId,
    phi: Opened,
    i: Opened,
    u1: Opened,
) -> TCM<TermId> {
    let u1v = b.get(u1);
    match tra {
        TrA::Id => Ok(u1v),
        TrA::Transp { la, ba } => {
            // `iOrNot j = imax i (ineg j)`
            let lam_fam = |b: &mut Build<'_, '_>, f: Opened| -> TCM<TermId> {
                b.lam("j", |b, j| {
                    let fv = b.get(f);
                    let iv = b.get(i);
                    let jv = b.var(j);
                    let nj = b.ineg(jv)?;
                    let x = b.imax(iv, nj)?;
                    Ok(b.app(fv, x))
                })
            };
            let lf = lam_fam(b, la)?;
            let af = lam_fam(b, ba)?;
            let phiv = b.get(phi);
            let iv = b.get(i);
            let phi2 = b.imax(phiv, iv)?;
            let t = b.happ(t_trans, lf);
            let t = b.app(t, af);
            let t = b.app(t, phi2);
            Ok(b.app(t, u1v))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Path types                                                                 */
/* -------------------------------------------------------------------------- */

/// `doPathPKanOp`.
///
/// ```haskell
/// doPathPKanOp (HCompOp phi u u0) (IsNot l) (IsNot (bA,x,y)) = …
///     lam "j" $ \ j ->
///       pure tHComp <#> l <#> (bA <@> j) <#> (phi `imax` (ineg j `imax` j))
///         <@> lam "i'" (\i -> combineSys l (bA <@> i)
///           [ (phi,    ilam "o" (\ o -> u <@> i <..> o <@@> (x, y, j)))
///           , (j,      ilam "o" (const y))
///           , (ineg j, ilam "o" (const x)) ])
///         <@> (u0 <@@> (x, y, j))
///
/// doPathPKanOp (TranspOp phi u0) (IsFam l) (IsFam (bA,x,y)) = …
///     comp <- mkComp $ "transport for path types"
///     let lami = open . runNames [] . lam "i" . const . pure . unArg
///     bA <- lami bA ; x <- lami x ; y <- lami y
///     lam "j" $ \ j ->
///       comp l (lam "i" $ \ i -> bA <@> i <@> j) (phi `imax` (ineg j `imax` j))
///         (lam "i'" $ \i -> combineSys (l <@> i) (bA <@> i <@> j)
///           [ (phi, ilam "o" (\o -> u0 <@@> (x <@> pure iz, y <@> pure iz, j)))
///           , (j,      ilam "_" (const (y <@> i)))
///           , (ineg j, ilam "_" (const (x <@> i)))
///           ])
///         (u0 <@@> (x <@> pure iz, y <@> pure iz, j))
/// ```
///
/// `combineSys l (bA <@> i)` in the `hcomp` case is upstream's as written
/// (the `i` of the system, where `j` might be expected); it is only the type
/// annotation `primPOr` carries, and it is transcribed rather than corrected.
fn do_path_p_kan_op(tc: &mut Tc<'_>, a: &KanArgs, ba: TermId, x: TermId, y: TermId) -> TCM<TermId> {
    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    match a.cmd {
        Cmd::HComp => {
            let Some(u) = a.u else {
                return crate::monad::base::impossible();
            };
            let mut b = Build::new(tc);
            let l = b.open(a.l);
            let u = b.open(u);
            let u0 = b.open(a.u0);
            let phi = b.open(a.phi);
            let ba = b.open(ba);
            let x = b.open(x);
            let y = b.open(y);
            b.lam("j", |b, j| {
                let jv = b.var(j);
                let baj = {
                    let bav = b.get(ba);
                    b.app(bav, jv)
                };
                let nj = b.ineg(jv)?;
                let r = b.imax(nj, jv)?;
                let phiv = b.get(phi);
                let psi = b.imax(phiv, r)?;
                let j_o = b.open(jv);
                let sys = b.lam("i'", |b, i| {
                    let iv = b.var(i);
                    let lv = b.get(l);
                    let bav = b.get(ba);
                    let bai = b.app(bav, iv);
                    let i_o = b.open(iv);
                    let s1 = b.ilam("o", |b, o| {
                        let uv = b.get(u);
                        let iv = b.get(i_o);
                        let ov = b.var(o);
                        let t = b.app(uv, iv);
                        let t = b.iapp(t, ov);
                        let (xv, yv, jv) = (b.get(x), b.get(y), b.get(j_o));
                        Ok(b.papp(t, xv, yv, jv))
                    })?;
                    let s2 = b.ilam("o", |b, _| Ok(b.get(y)))?;
                    let s3 = b.ilam("o", |b, _| Ok(b.get(x)))?;
                    let phiv = b.get(phi);
                    let jv = b.get(j_o);
                    let njv = b.ineg(jv)?;
                    combine_sys(b, lv, bai, &[(phiv, s1), (jv, s2), (njv, s3)])
                })?;
                let u0v = b.get(u0);
                let (xv, yv) = (b.get(x), b.get(y));
                let base = b.papp(u0v, xv, yv, jv);
                let lv = b.get(l);
                let h = b.happ(t_hcomp, lv);
                let h = b.happ(h, baj);
                let h = b.happ(h, psi);
                let h = b.app(h, sys);
                Ok(b.app(h, base))
            })
        }
        Cmd::Transp => {
            // `lami = lam "i" . const . pure`: rebinds the family variable.
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let sym = agda_utils::intern("i");
            let ba = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym, ba));
            let x = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym, x));
            let y = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym, y));
            let mut b = Build::new(tc);
            let l = b.open(a.l);
            let u0 = b.open(a.u0);
            let phi = b.open(a.phi);
            let ba = b.open(ba);
            let x = b.open(x);
            let y = b.open(y);
            let iz = b.open(iz);
            b.lam("j", |b, j| {
                let jv = b.var(j);
                let j_o = b.open(jv);
                let fam = b.lam("i", |b, i| {
                    let bav = b.get(ba);
                    let iv = b.var(i);
                    let t = b.app(bav, iv);
                    let jv = b.get(j_o);
                    Ok(b.app(t, jv))
                })?;
                let nj = b.ineg(jv)?;
                let r = b.imax(nj, jv)?;
                let phiv = b.get(phi);
                let psi = b.imax(phiv, r)?;
                let sys = b.lam("i'", |b, i| {
                    let iv = b.var(i);
                    let i_o = b.open(iv);
                    let lv = b.get(l);
                    let li = b.app(lv, iv);
                    let bav = b.get(ba);
                    let t = b.app(bav, iv);
                    let jv = b.get(j_o);
                    let baij = b.app(t, jv);
                    let s1 = b.ilam("o", |b, _o| {
                        let u0v = b.get(u0);
                        let (xv, yv, izv, jv) = (b.get(x), b.get(y), b.get(iz), b.get(j_o));
                        let x0 = b.app(xv, izv);
                        let y0 = b.app(yv, izv);
                        Ok(b.papp(u0v, x0, y0, jv))
                    })?;
                    let s2 = b.ilam("_", |b, _| {
                        let (yv, iv) = (b.get(y), b.get(i_o));
                        Ok(b.app(yv, iv))
                    })?;
                    let s3 = b.ilam("_", |b, _| {
                        let (xv, iv) = (b.get(x), b.get(i_o));
                        Ok(b.app(xv, iv))
                    })?;
                    let phiv = b.get(phi);
                    let jv = b.get(j_o);
                    let njv = b.ineg(jv)?;
                    combine_sys(b, li, baij, &[(phiv, s1), (jv, s2), (njv, s3)])
                })?;
                let u0v = b.get(u0);
                let (xv, yv, izv) = (b.get(x), b.get(y), b.get(iz));
                let x0 = b.app(xv, izv);
                let y0 = b.app(yv, izv);
                let base = b.papp(u0v, x0, y0, jv);
                let lv = b.get(l);
                mk_comp(b, lv, fam, psi, sys, base)
            })
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Shared term builders                                                       */
/* -------------------------------------------------------------------------- */

/// `combineSys l ty xs`, the partial element only:
///
/// ```haskell
/// pOr l ty phi psi u0 u1 = pure tPOr
///   <#> l <@> phi <@> psi <#> ilam "o" (\ _ -> ty)
///   <@> u0 <@> u1
/// combine [] = (iz,) <$> (pure tEmpty <#> l <#> ilam "o" (\ _ -> ty))
/// combine [(psi, u)] = (,) <$> psi <*> u
/// combine ((psi, u):xs) = do
///   (phi, c) <- combine xs
///   (,) <$> imax psi (pure phi) <*> pOr l ty psi (pure phi) u (pure c)
/// ```
///
/// A right fold, written as a loop over the reversed list.
pub(crate) fn combine_sys(
    b: &mut Build<'_, '_>,
    l: TermId,
    ty: TermId,
    xs: &[(TermId, TermId)],
) -> TCM<TermId> {
    let t_por = get_primitive_term_(b.tc, PrimitiveId::PrimPOr)?;
    let ty_o = b.open(ty);
    let mut acc: Option<(TermId, TermId)> = None;
    for &(psi, u) in xs.iter().rev() {
        acc = Some(match acc {
            None => (psi, u),
            Some((phi, c)) => {
                let phi2 = b.imax(psi, phi)?;
                let tyl = b.ilam("o", |b, _| Ok(b.get(ty_o)))?;
                let t = b.happ(t_por, l);
                let t = b.app(t, psi);
                let t = b.app(t, phi);
                let t = b.happ(t, tyl);
                let t = b.app(t, u);
                (phi2, b.app(t, c))
            }
        });
    }
    match acc {
        Some((_, c)) => Ok(c),
        None => {
            let empty = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOneEmpty)?;
            let tyl = b.ilam("o", |b, _| Ok(b.get(ty_o)))?;
            let t = b.happ(empty, l);
            Ok(b.happ(t, tyl))
        }
    }
}

/// `mkComp`:
///
/// ```haskell
/// forward la bA r u = pure tTrans
///   <#> lam "i" (\i -> la <@> (i `imax` r))
///   <@> lam "i" (\i -> bA <@> (i `imax` r))
///   <@> r
///   <@> u
/// \la bA phi u u0 ->
///   pure tHComp <#> (la <@> pure io) <#> (bA <@> pure io) <#> phi
///               <@> lam "i" (\i -> ilam "o" $ \o ->
///                       forward la bA i (u <@> i <..> o))
///               <@> forward la bA (pure iz) u0
/// ```
///
/// Every argument is a term at the builder's current depth.
pub(crate) fn mk_comp(
    b: &mut Build<'_, '_>,
    la: TermId,
    ba: TermId,
    phi: TermId,
    u: TermId,
    u0: TermId,
) -> TCM<TermId> {
    let t_hcomp = get_primitive_term_(b.tc, PrimitiveId::PrimHComp)?;
    let t_trans = get_primitive_term_(b.tc, PrimitiveId::PrimTrans)?;
    let io = get_builtin_(b.tc.st, BuiltinId::BuiltinIOne)?;
    let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
    let la = b.open(la);
    let ba = b.open(ba);
    let u = b.open(u);

    fn forward(
        b: &mut Build<'_, '_>,
        t_trans: TermId,
        la: Opened,
        ba: Opened,
        r: Opened,
        u: TermId,
    ) -> TCM<TermId> {
        let fam = |b: &mut Build<'_, '_>, f: Opened| -> TCM<TermId> {
            b.lam("i", |b, i| {
                let fv = b.get(f);
                let iv = b.var(i);
                let rv = b.get(r);
                let x = b.imax(iv, rv)?;
                Ok(b.app(fv, x))
            })
        };
        let lf = fam(b, la)?;
        let af = fam(b, ba)?;
        let rv = b.get(r);
        let t = b.happ(t_trans, lf);
        let t = b.app(t, af);
        let t = b.app(t, rv);
        Ok(b.app(t, u))
    }

    let sys = b.lam("i", |b, i| {
        b.ilam("o", |b, o| {
            let iv = b.var(i);
            let ov = b.var(o);
            let uv = b.get(u);
            let t = b.app(uv, iv);
            let t = b.iapp(t, ov);
            let i_o = b.open(iv);
            forward(b, t_trans, la, ba, i_o, t)
        })
    })?;
    let iz_o = b.open(iz);
    let base = forward(b, t_trans, la, ba, iz_o, u0)?;
    let lav = b.get(la);
    let l1 = b.app(lav, io);
    let bav = b.get(ba);
    let a1 = b.app(bav, io);
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, a1);
    let t = b.happ(t, phi);
    let t = b.app(t, sys);
    Ok(b.app(t, base))
}

/// `primComp` below `φ = i1`:
///
/// ```haskell
/// _ -> redReturnNoSimpl <=< runNamesT [] $ do
///   comp <- mkComp (getBuiltinId PrimComp)
///   l <- open . unArg $ l ; c <- open . unArg $ c ; phi <- open . unArg $ phi
///   u <- open . unArg $ u ; a0 <- open . unArg $ a0
///   comp l c phi u a0
/// ```
pub(crate) fn prim_comp(
    tc: &mut Tc<'_>,
    l: TermId,
    c: TermId,
    phi: TermId,
    u: TermId,
    a0: TermId,
) -> TCM<TermId> {
    let mut b = Build::new(tc);
    mk_comp(&mut b, l, c, phi, u, a0)
}
