//! The machine half of `primTransHComp` and `primComp`
//! (`TypeChecking/Primitive/Cubical.hs`): which equation fires, and what a
//! stuck Kan operation looks like.
//!
//! The *terms* an equation produces are built by the pure builders in
//! [`crate::primitive::cubical`] (`doPiKanOp`, `doPathPKanOp`, `mkComp`, …).
//! What lives here is the dispatch that upstream's `primTransHComp` does in
//! `ReduceM`: force `φ`, force the family, look at the family's head, and
//! either `redReturn` a term or give back `NoReduction` with the arguments
//! that were reduced along the way.
//!
//! # Deviations from the Haskell original
//!
//! * **The family's body is reduced by a nested [`whnf`].**  Upstream's
//!   `IsFam (Lam _ t) -> reduceB' (absBody t)` reduces a term that is not an
//!   argument of the primitive, so it has no spine slot for a
//!   [`Frame::PrimArg`] to update.  A type family's body is small and its
//!   head normal form does not recurse into user data the way an argument can,
//!   so this is the same trade [`Machine::iapply_endpoint`] makes.  The same
//!   holds for the components `allComponentsBack` reduces.  Everything that
//!   *is* an argument (`φ`, `A`, `u`, `u0`) is forced through
//!   [`Machine::prim_force`], on this machine's own stack.
//! * **A family's `Sort` is reduced before it is matched.**  Upstream matches
//!   `Sort (Type l)` on the result of `reduceB'`, whose `Term` instance reduces
//!   the sort; this machine's whnf leaves a `Sort` head's sort as it is, so it
//!   is reduced here, to the same effect.
//! * **The Kan kits.**  `recComp` is represented as `RecordData::comp:
//!   Option<QNameId>`, which cannot say which of upstream's two kit names
//!   (`nameOfHComp`, `nameOfTransp`) it is, and `conComp` as
//!   `ConstructorData::comp: Option<(QNameId, QNameId)>`, whose order is not
//!   pinned by anything that writes it — because nothing writes either yet.
//!   Where upstream would *consult* a kit and one is present, this module
//!   therefore refuses with [`TCErr::NotImplemented`] rather than guess; where
//!   the kit is absent it does exactly what upstream does with an absent kit
//!   (go stuck).  Whoever populates the kits wires them here.
//! * **`allComponentsBack` is ported only as far as it can change the
//!   answer.**  With every constructor kit absent, the only equation of the
//!   `hcomp`-on-data case that fires is the literal one ("every face is the
//!   same literal as the base, so return the base"); the rebuilt partial
//!   element upstream threads into its `NoReduction` is definitionally equal
//!   to the original one, so the stuck term keeps the original.  A different
//!   stuck spelling of an equal term can only make a later conversion fail
//!   where upstream's succeeds — an over-rejection, never an over-acceptance.
//!   For the same reason the endpoint substitution is not strengthened (see
//!   [`subst_endpoints`]).

use super::*;
use crate::primitive::cubical as cub;
use crate::primitive::cubical::base::{Command, KanOperation, TermPosition};
use agda_syntax::builtin::PrimitiveId as P;

/// `Blocked` of a spine slot that has been forced.
pub(super) fn slot_blocked(spine: &Spine, idx: usize) -> Blocked<()> {
    spine[idx]
        .reduced
        .clone()
        .unwrap_or(Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, ()))
}

/// `instance Semigroup (Blocked' t a)`:
///
/// ```haskell
/// Blocked x a    <> Blocked y b    = Blocked (unblockOnBoth x y) (a <> b)
/// b@Blocked{}    <> NotBlocked{}   = b
/// NotBlocked{}   <> b@Blocked{}    = b
/// NotBlocked x a <> NotBlocked y b = NotBlocked (x <> y) (a <> b)
/// ```
pub(super) fn join_blocked(a: Blocked<()>, b: Blocked<()>) -> Blocked<()> {
    match (a, b) {
        (Blocked::Blocked(x, ()), Blocked::Blocked(y, ())) => Blocked::Blocked(x.both(y), ()),
        (b @ Blocked::Blocked(..), Blocked::NotBlocked(..))
        | (Blocked::NotBlocked(..), b @ Blocked::Blocked(..)) => b,
        (Blocked::NotBlocked(x, ()), Blocked::NotBlocked(y, ())) => {
            Blocked::NotBlocked(x.join(y), ())
        }
    }
}

pub(super) fn blocked_of<A>(b: &Blocked<A>) -> Blocked<()> {
    match b {
        Blocked::Blocked(x, _) => Blocked::Blocked(x.clone(), ()),
        Blocked::NotBlocked(w, _) => Blocked::NotBlocked(*w, ()),
    }
}

/// `allApplyElims`, keeping each argument's `ArgInfo` — the kits apply the
/// family's arguments with the info they arrived with (`map (fmap lam_i) as`).
fn all_apply_args(es: &[Elim]) -> Option<Vec<(ArgInfoId, TermId)>> {
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        match *e {
            Elim::Apply(i, t) => out.push((i, t)),
            Elim::Proj(..) | Elim::IApply(..) => return None,
        }
    }
    Some(out)
}

/// What `primTransHComp` needs to know about the definition at the head of
/// the family, read in one borrow of the signature.
enum FamDef {
    Record {
        /// `NoEta PatternMatching`.
        no_eta_pattern_matching: bool,
        kit_present: bool,
        no_fields: bool,
    },
    Datatype {
        pars: u32,
        ixs: u32,
        hit: bool,
        transp: Option<QNameId>,
    },
    Axiom {
        const_transp: bool,
    },
    Other,
}

fn fam_def(tc: &Tc<'_>, q: QNameId) -> FamDef {
    use crate::monad::state::EtaEquality;
    let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else {
        return FamDef::Other;
    };
    match &def.the_def {
        Defn::Record(r) => {
            let eta = matches!(
                r.eta_equality,
                EtaEquality::Specified(true) | EtaEquality::Inferred(true)
            );
            FamDef::Record {
                no_eta_pattern_matching: !eta && r.pattern_matching,
                kit_present: r.comp.is_some(),
                no_fields: r.fields.is_empty(),
            }
        }
        Defn::Datatype(d) => FamDef::Datatype {
            pars: d.n_pars,
            ixs: d.n_ixs,
            hit: !d.path_cons.is_empty(),
            transp: d.transp,
        },
        Defn::Axiom { constr_transp } => FamDef::Axiom {
            const_transp: *constr_transp,
        },
        _ => FamDef::Other,
    }
}

/// Does the constructor `c` carry a Kan kit (`conComp`)?
fn con_kit_present(tc: &Tc<'_>, c: ConHeadId) -> bool {
    let name = tc.st.terms.con_head(c).name;
    match tc.st.def_id(name).and_then(|d| tc.st.definition(d)) {
        Some(def) => matches!(&def.the_def, Defn::Constructor(cd) if cd.comp.is_some()),
        None => false,
    }
}

const KIT_UNWIRED: &str = "a Kan operation on a record or constructor with a generated \
     composition kit (recComp/conComp): the kit's representation here does not say which name \
     is nameOfHComp and which nameOfTransp, so this port refuses rather than guess";

/// `listS bs' `applySubst` u` for `bs'` the endpoint assignment of one
/// conjunct: every assigned variable replaced by `i0`/`i1`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `listS` also *strengthens* (every variable above an assigned one
/// moves down), and its `weaken` puts them back before the component is
/// reused.  The only reader here inspects whether a component is a literal,
/// which no renaming of the other variables can change, so the substitution
/// keeps the other variables where they are and needs no `weaken`.
fn subst_endpoints(
    tc: &mut Tc<'_>,
    bm: &std::collections::BTreeMap<u32, bool>,
    u: TermId,
) -> TCM<TermId> {
    let Some((&max, _)) = bm.iter().next_back() else {
        return Ok(u);
    };
    let io = crate::primitive::cubical::base::prim_ione(tc)?;
    let iz = crate::primitive::cubical::base::prim_izero(tc)?;
    let terms = &mut tc.st.terms;
    let mut rho = crate::substitute::raise_s(terms, max + 1);
    for k in (0..=max).rev() {
        let t = match bm.get(&k) {
            Some(true) => io,
            Some(false) => iz,
            None => terms.var(Tier::Scratch, k, &[]),
        };
        rho = cons_s(terms, t, rho);
    }
    Ok(apply_subst_term(terms, Tier::Scratch, rho, u))
}

/// `lam2Abs rel t`, then `absBody`: the body of a lambda, or `t` applied to a
/// fresh variable.  `None` for a head that cannot be applied at all, which a
/// well-typed partial element never has.
fn lam2abs_body(tc: &mut Tc<'_>, t: TermId, irrelevant: bool) -> Option<TermId> {
    match tc.st.terms.term(t) {
        Term::Lam(_, b) => Some(cub::abs_body_term(tc, b)),
        Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) => None,
        _ => {
            let mut i = agda_syntax::common::default_arg_info();
            if irrelevant {
                agda_syntax::common::LensRelevance::set_relevance(
                    &mut i,
                    agda_syntax::common::irrelevant(),
                );
            }
            let info = tc.st.terms.intern_arg_info(i);
            let r = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, t);
            let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            Some(apply_elims(&mut tc.st.terms, Tier::Scratch, r, &[Elim::Apply(info, v0)]))
        }
    }
}

/// `reduce2Lam`: reduce a partial element under its two binders.
fn reduce2lam(tc: &mut Tc<'_>, t: TermId) -> TCM<Option<TermId>> {
    let t = whnf(tc, t)?.ignore();
    let Some(b1) = lam2abs_body(tc, t, false) else {
        return Ok(None);
    };
    let b1 = whnf(tc, b1)?.ignore();
    let Some(b2) = lam2abs_body(tc, b1, true) else {
        return Ok(None);
    };
    Ok(Some(whnf(tc, b2)?.ignore()))
}

/// `allComponentsBack`'s literal half: is every face of `u` over `φ` the
/// literal `a0`?  (`isJust lt && and lit`.)
fn all_components_are_literal(
    tc: &mut Tc<'_>,
    phi: TermId,
    u: TermId,
    lit: crate::syntax_internal::LitId,
) -> TCM<bool> {
    let conjs = crate::primitive::cubical::base::decompose_interval_consistent(tc, phi)?;
    let want = tc.st.terms.literal(lit).clone();
    for (bm, _ts) in conjs {
        let u2 = subst_endpoints(tc, &bm, u)?;
        let Some(t) = reduce2lam(tc, u2)? else {
            return Ok(false);
        };
        match tc.st.terms.term(t) {
            Term::Lit(l) if *tc.st.terms.literal(l) == want => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

impl Machine {
    /// `NoReduction` for `primTransHComp`: the primitive stays stuck, with the
    /// arguments reduced so far, and — for an `hcomp` at `φ = i0` — the
    /// partial element replaced by the tiny `isOneEmpty` system that
    /// tabulating equality for `Partial i0 A` makes it equal to.
    ///
    /// `replace` names further slots to overwrite (with visible `argN`s).
    #[allow(clippy::too_many_arguments)]
    fn kan_stuck(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: &Spine,
        cmd: Command,
        phi_is_zero: bool,
        sc: TermId,
        blk: Blocked<()>,
    ) -> TCM<Focus> {
        let mut es = self.quote_spine(&mut tc.st.terms, spine);
        if cmd == Command::DoHComp && phi_is_zero {
            let l = match es[0] {
                Elim::Apply(_, l) => l,
                _ => return crate::monad::base::impossible(),
            };
            let sys = cub::empty_system(tc, l, sc)?;
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            es[3] = Elim::Apply(info, sys);
        }
        let v = tc.st.terms.def(Tier::Scratch, f, &es);
        let (why, blocker) = match blk {
            Blocked::Blocked(b, ()) => (NotBlocked::ReallyNotBlocked, b),
            Blocked::NotBlocked(w, ()) => (w, Blocker::always()),
        };
        Ok(Focus::Value {
            term: v,
            why,
            blocker,
        })
    }

    /// `primTransHComp cmd ts nelims`.
    ///
    /// `ts` is the first `arity` slots of `spine` and `nelims` the number of
    /// eliminations past them, exactly the two things upstream's
    /// `primFunImplementation` is handed.
    pub(super) fn trans_hcomp(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
    ) -> TCM<Focus> {
        use crate::conversion::cubical::IntervalView as IV;
        let cmd = if p == P::PrimHComp {
            Command::DoHComp
        } else {
            Command::DoTransp
        };
        let nelims = spine.len().saturating_sub(arity as usize);
        let u0_idx = if cmd == Command::DoHComp { 4 } else { 3 };

        // `sphi <- reduceB' phi`.  `phi` is argument 2 under both arities
        // (`[l, bA, phi, u0]` and `[l, bA, phi, u, u0]`).
        if !self.prim_reduced(&spine, 2) {
            return self.prim_force(p, f, arity, spine, 2);
        }
        let phi = self.prim_arg(tc, &spine, 2);
        let vphi = crate::conversion::cubical::interval_view(tc, phi);

        // "When φ = i1, we know what to do!"
        if matches!(vphi, IV::IOne) {
            if cmd == Command::DoTransp {
                // "Otherwise we're in the constant part of the line to
                // transport over, so we must return the argument unchanged."
                let u0 = self.prim_arg_unreduced(tc, &spine, 3);
                return self.prim_return(u0, arity, spine);
            }
            // "If we're composing, then we definitely had a partial element
            // to extend.  But now it's just a total element, so we can just..
            // return it."  `u <@> clP builtinIOne <..> clP builtinItIsOne`.
            let u = self.prim_arg_unreduced(tc, &spine, 3);
            let v = apply_one_is_one(tc, u, true)?;
            return self.prim_return(v, arity, spine);
        }
        let phi_is_zero = matches!(vphi, IV::IZero);

        // `sbA <- reduceB' bA`.
        if !self.prim_reduced(&spine, 1) {
            return self.prim_force(p, f, arity, spine, 1);
        }
        let ba = self.prim_arg(tc, &spine, 1);
        let sphi_b = slot_blocked(&spine, 2);
        let sba_b = slot_blocked(&spine, 1);
        let base_blk = join_blocked(sphi_b, sba_b.clone());

        // ```haskell
        // t <- case unArg <$> ignoreBlocking sbA of
        //   IsFam (Lam _ t) -> Just . fmap IsFam <$> reduceB' (absBody t)
        //   IsFam _         -> pure Nothing
        //   IsNot t         -> pure . Just . fmap IsNot $ (t <$ sbA)
        // ```
        let st: Blocked<TermId> = match cmd {
            Command::DoTransp => match tc.st.terms.term(ba) {
                Term::Lam(_, body) => {
                    let bt = cub::abs_body_term(tc, body);
                    whnf(tc, bt)?
                }
                // "If we don't have a grasp of the Kan operations then at
                // least we can reuse the work we did for reducing the type."
                _ => return self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, base_blk),
            },
            Command::DoHComp => match sba_b.clone() {
                Blocked::Blocked(b, ()) => Blocked::Blocked(b, ba),
                Blocked::NotBlocked(w, ()) => Blocked::NotBlocked(w, ba),
            },
        };
        // `fallback = fallback' (fmap famThing $ st *> sbA)`.
        let fb_blk = join_blocked(base_blk.clone(), blocked_of(&st));
        let t = st.ignore();

        let l = self.prim_arg_unreduced(tc, &spine, 0);
        let u0 = self.prim_arg_unreduced(tc, &spine, u0_idx);
        let op = match cmd {
            Command::DoTransp => KanOperation::TranspOp {
                cofib: phi,
                base: u0,
            },
            Command::DoHComp => KanOperation::HCompOp {
                cofib: phi,
                sides: self.prim_arg_unreduced(tc, &spine, 3),
                base: u0,
            },
        };
        let fam = cmd == Command::DoTransp;

        let m_hcomp = crate::monad::builtin::get_primitive_name(tc.st, P::PrimHComp);
        let m_glue = crate::monad::builtin::get_primitive_name(tc.st, P::PrimGlue);

        match tc.st.terms.term(t) {
            // "Metavariables are stuck."
            Term::MetaV(m, _) => {
                let blk = join_blocked(base_blk, Blocked::Blocked(Blocker::UnblockOnMeta(m), ()));
                self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, blk)
            }

            // "For Π types, we prefer to keep the Kan operations around, so
            // only actually reduce if we applied them to a nonzero positive of
            // eliminations."
            Term::Pi(dom, cod) => {
                if nelims > 0 {
                    if let Some(v) = cub::do_pi_kan_op(tc, op, fam, dom, cod)? {
                        return self.prim_return(v, arity, spine);
                    }
                }
                self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk)
            }

            Term::Sort(s) => {
                let s = crate::conversion::sorts::reduce_sort(tc, s)?.ignore();
                match (tc.st.terms.sort(s), cmd) {
                    // "transp (λ i → Type _) φ is always the identity
                    // function."
                    (Sort::Univ(crate::syntax_internal::Univ::UType, _), Command::DoTransp) => {
                        self.prim_return(u0, arity, spine)
                    }
                    // "hcomp {Type} is actually a normal form!"  And any other
                    // sort is not a `Def`, not a path type, and falls through
                    // to upstream's final `_ -> fallback`.
                    _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
                }
            }

            Term::Def(q, _) => {
                let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                // "Glue types have their own implementation of Kan
                // operations."
                //
                // ```haskell
                // Def q [Apply la, Apply lb, Apply bA, Apply phi', Apply bT, Apply e]
                //   | Just q == mGlue -> do
                //   maybe fallback redReturn =<< doGlueKanOp
                //     operation ((la, lb, bA, phi', bT, e) <$ t) Head
                // ```
                if Some(q) == m_glue && es.len() == 6 && es.iter().all(|e| e.is_proper_apply()) {
                    let mut g = [t; 6];
                    for (k, e) in es.iter().enumerate() {
                        g[k] = e.is_apply().unwrap_or(t);
                    }
                    return match cub::glue::do_glue_kan_op(tc, op, fam, g, TermPosition::Head)? {
                        Some(v) => self.prim_return(v, arity, spine),
                        None => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
                    };
                }
                // "Formal homogeneous compositions in the universe: Our family
                // is @hcomp {A = Type l}@, so we defer to the implementation
                // of Kan operations for HCompU implemented above."
                //
                // ```haskell
                // Def q [Apply _, Apply s, Apply phi', Apply bT, Apply bA]
                //   | Just q == mHComp, Sort (Type la) <- unArg s  -> do
                //   maybe fallback redReturn =<< doHCompUKanOp
                //     operation ((Level la <$ s, phi', bT, bA) <$ t) Head
                // ```
                if Some(q) == m_hcomp && es.len() == 5 && es.iter().all(|e| e.is_proper_apply()) {
                    if let Some(s) = es[1].is_apply() {
                        if let Term::Sort(ss) = tc.st.terms.term(s) {
                            if let Sort::Univ(crate::syntax_internal::Univ::UType, la) =
                                tc.st.terms.sort(ss)
                            {
                                let la = tc.st.terms.level_term(Tier::Scratch, la);
                                let arg = |k: usize| es[k].is_apply().unwrap_or(t);
                                let h = [la, arg(2), arg(3), arg(4)];
                                return match cub::hcompu::do_hcomp_u_kan_op(
                                    tc,
                                    op,
                                    fam,
                                    h,
                                    TermPosition::Head,
                                )? {
                                    Some(v) => self.prim_return(v, arity, spine),
                                    None => {
                                        self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk)
                                    }
                                };
                            }
                        }
                    }
                }
                // "PathP types have the same optimisation as for Pi types."
                let dummy = tc
                    .st
                    .terms
                    .dummy_s(Tier::Scratch, agda_utils::intern("primTransHComp"));
                if let crate::monad::builtin::PathView::PathType { ty, lhs, rhs, .. } =
                    crate::monad::builtin::path_view(tc, crate::syntax_internal::Type {
                        sort: dummy,
                        term: t,
                    })
                {
                    if nelims > 0 {
                        let v = cub::do_path_p_kan_op(tc, op, fam, l, ty.1, lhs.1, rhs.1)?;
                        return self.prim_return(v, arity, spine);
                    }
                    return self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk);
                }

                let as_ = all_apply_args(&es);
                match fam_def(tc, q) {
                    FamDef::Record {
                        no_eta_pattern_matching,
                        kit_present,
                        no_fields,
                    } => {
                        // "When should Kan operations on a record value
                        // reduce?"
                        let do_r = if no_eta_pattern_matching {
                            matches!(tc.st.terms.term(u0), Term::Con(..))
                        } else {
                            nelims > 0
                        };
                        if do_r && as_.is_some() && kit_present {
                            return Err(TCErr::NotImplemented(KIT_UNWIRED));
                        }
                        // "If this is a record with no fields, then compData
                        // will know what to do with it."  A record type has
                        // parameters only, so a fully applied one — which a
                        // family in `Type` is — has `recPars` arguments.
                        match as_ {
                            Some(ps) if no_fields => {
                                let nargs = ps.len() as u32;
                                self.comp_data(
                                    tc, f, arity, spine, p, cmd, None, false, nargs, ps, l, ba,
                                    phi, fb_blk, phi_is_zero,
                                )
                            }
                            _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
                        }
                    }
                    // "For data types, if this data type is indexed and/or a
                    // higher inductive type, then hcomp is normal."
                    FamDef::Datatype {
                        pars,
                        ixs,
                        hit,
                        transp,
                    } => match as_ {
                        Some(ps) if cmd == Command::DoTransp || (!hit && ixs == 0) => self
                            .comp_data(
                                tc,
                                f,
                                arity,
                                spine,
                                p,
                                cmd,
                                transp,
                                hit || ixs > 0,
                                pars + ixs,
                                ps,
                                l,
                                ba,
                                phi,
                                fb_blk,
                                phi_is_zero,
                            ),
                        _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
                    },
                    // "Is this an axiom with constant transport?  Then.  Well.
                    // Transport is constant."
                    FamDef::Axiom { const_transp }
                        if const_transp && es.is_empty() && cmd == Command::DoTransp =>
                    {
                        self.prim_return(u0, arity, spine)
                    }
                    _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
                }
            }

            _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, ba, fb_blk),
        }
    }

    /// `compData mtrD isHITorIx nargs cmd l ps fsc sphi u u0`.
    ///
    /// `sc` is `famThing <$> fsc` — the reduced family argument (`bA`), which
    /// is also what goes back into a stuck term's second slot.
    #[allow(clippy::too_many_arguments)]
    fn comp_data(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        arity: u32,
        spine: Spine,
        p: agda_syntax::builtin::PrimitiveId,
        cmd: Command,
        mtrd: Option<QNameId>,
        is_hit_or_ix: bool,
        nargs: u32,
        ps: Vec<(ArgInfoId, TermId)>,
        l: TermId,
        sc: TermId,
        phi: TermId,
        blk: Blocked<()>,
        phi_is_zero: bool,
    ) -> TCM<Focus> {
        match cmd {
            // The `hcomp` equation (`compData mtrD False _ DoHComp …`).
            Command::DoHComp if !is_hit_or_ix => {
                // `su <- reduceB' u; sa0 <- reduceB' a0`.
                if !self.prim_reduced(&spine, 3) {
                    return self.prim_force(p, f, arity, spine, 3);
                }
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let u = self.prim_arg(tc, &spine, 3);
                let a0 = self.prim_arg(tc, &spine, 4);
                let blk = join_blocked(
                    blk,
                    join_blocked(slot_blocked(&spine, 3), slot_blocked(&spine, 4)),
                );
                match tc.st.terms.term(a0) {
                    // `if isJust lt && and lit then redReturn a0`.
                    Term::Lit(lit) => {
                        if all_components_are_literal(tc, phi, u, lit)? {
                            return self.prim_return(a0, arity, spine);
                        }
                        self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk)
                    }
                    // `k h su`: the constructor's `hcomp` kit, if every face
                    // has the same head.  With no kit that is `noRed' su`
                    // whatever the faces are.
                    Term::Con(h, _, _) => {
                        if con_kit_present(tc, h) {
                            return Err(TCErr::NotImplemented(KIT_UNWIRED));
                        }
                        self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk)
                    }
                    // `sameConHeadBack Nothing Nothing su k = noRed' su`.
                    _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk),
                }
            }
            // `compData mtrD _ 0 DoTransp … a0 = redReturn $ unArg a0`.
            Command::DoTransp if nargs == 0 => {
                let u0 = self.prim_arg_unreduced(tc, &spine, 3);
                self.prim_return(u0, arity, spine)
            }
            // `compData (Just trD) …`:
            // `Def trD [] `apply` (map (fmap lam_i) ps ++ map argN [phi, unArg a0])`.
            Command::DoTransp if mtrd.is_some() => {
                let trd = mtrd.expect("guarded");
                let u0 = self.prim_arg_unreduced(tc, &spine, 3);
                let n = tc
                    .st
                    .terms
                    .intern_arg_info(agda_syntax::common::default_arg_info());
                let mut args: Vec<Elim> = Vec::with_capacity(ps.len() + 2);
                for (i, t) in ps {
                    let li = cub::lam_i(tc, t);
                    args.push(Elim::Apply(i, li));
                }
                args.push(Elim::Apply(n, phi));
                args.push(Elim::Apply(n, u0));
                let v = tc.st.terms.def(Tier::Scratch, trd, &args);
                self.prim_return(v, arity, spine)
            }
            // The generic `transp` equation.
            Command::DoTransp => {
                if !self.prim_reduced(&spine, 3) {
                    return self.prim_force(p, f, arity, spine, 3);
                }
                let a0 = self.prim_arg(tc, &spine, 3);
                let blk = join_blocked(blk, slot_blocked(&spine, 3));
                let cf = crate::monad::builtin::constructor_form(tc, a0);
                match tc.st.terms.term(cf) {
                    Term::Con(h, _, _) => {
                        if con_kit_present(tc, h) {
                            return Err(TCErr::NotImplemented(KIT_UNWIRED));
                        }
                        self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk)
                    }
                    Term::Def(q, _)
                        if is_hit_or_ix
                            && Some(q)
                                == crate::monad::builtin::get_primitive_name(
                                    tc.st,
                                    P::PrimHComp,
                                ) =>
                    {
                        let es: Vec<Elim> = tc.st.terms.spine(cf).to_vec();
                        match super::all_apply_elims(&es).as_deref() {
                            Some(&[_l0, _c0, psi, u, u0]) => {
                                let v = cub::transp_of_hcomp(tc, l, sc, phi, psi, u, u0)?;
                                self.prim_return(v, arity, spine)
                            }
                            _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk),
                        }
                    }
                    _ => self.kan_stuck(tc, f, &spine, cmd, phi_is_zero, sc, blk),
                }
            }
            // `compData`'s `__IMPOSSIBLE__` catch-all.
            _ => crate::monad::base::impossible(),
        }
    }

    /// `primComp`:
    ///
    /// ```haskell
    /// case vphi of
    ///   -- "Though we short-circuit evaluation for the rule
    ///   --    comp A i1 (λ _ .1=1 → u) u ==> u
    ///   --  rather than going through the motions of hcomp and transp."
    ///   IOne -> redReturn (unArg u `apply` [argN io, argN one])
    ///   _    -> redReturnNoSimpl =<< mkComp …
    /// ```
    ///
    /// Note `argN` and not `<..>`: upstream applies `primComp`'s system to
    /// `itIsOne` **relevantly** here, where `primHComp`'s `IOne` case uses
    /// `<..>`.  Transcribed as written, per site.
    pub(super) fn prim_comp(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
    ) -> TCM<Focus> {
        use crate::conversion::cubical::IntervalView as IV;
        if !self.prim_reduced(&spine, 2) {
            return self.prim_force(p, f, arity, spine, 2);
        }
        let phi = self.prim_arg(tc, &spine, 2);
        if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
            let u = self.prim_arg_unreduced(tc, &spine, 3);
            let v = apply_one_is_one(tc, u, false)?;
            return self.prim_return(v, arity, spine);
        }
        let l = self.prim_arg_unreduced(tc, &spine, 0);
        let c = self.prim_arg_unreduced(tc, &spine, 1);
        let u = self.prim_arg_unreduced(tc, &spine, 3);
        let a0 = self.prim_arg_unreduced(tc, &spine, 4);
        let v = cub::prim_comp_value(tc, l, c, phi, u, a0)?;
        self.prim_return(v, arity, spine)
    }
}

#[cfg(test)]
mod tests {
    //! The machine half of the Kan operations, run over real arena terms with
    //! the cubical builtins bound the way `Agda.Primitive.Cubical` binds them.
    //!
    //! The invariants pinned here are the ones a wrong port gets wrong
    //! *silently*: which face a `transp` lands on, that an `hcomp` whose base
    //! is neutral stays stuck (it is never its base), that a `Π` Kan operation
    //! waits for an argument, and that the `φ = i0` fallback shrinks the
    //! partial element rather than dropping it.
    use super::*;
    use crate::monad::builtin::{bind_builtin_name, bind_primitive, PrimFun};
    use crate::monad::state::{
        DatatypeData, Definition, IsAbstract, IsOpaque, Language, PrimitiveData, TCState,
    };
    use crate::syntax_internal::{ConHead, Dom, NamedNameId, Type, Univ};
    use agda_syntax::common::{default_arg_info, ConOrigin, DataOrRecord, Induction};
    use agda_utils::intern;

    const TRANSP: u32 = 1;
    const HCOMP: u32 = 2;
    const IMIN: u32 = 3;
    const IMAX: u32 = 4;
    const INEG: u32 = 5;
    const IZERO: u32 = 6;
    const IONE: u32 = 7;
    const INTERVAL: u32 = 8;
    const NAT: u32 = 9;
    const LIST: u32 = 10;
    const EMPTY: u32 = 11;
    const COMP: u32 = 12;

    struct Fix {
        st: TCState,
        info: ArgInfoId,
        set0: Type,
    }

    impl Fix {
        fn add(&mut self, name: u32, the_def: Defn) {
            let ty = self.st.terms.promote_ty(self.set0);
            self.st.add_definition(Definition {
                name: QNameId(name),
                ty,
                modality: agda_syntax::common::default_modality(),
                polarity: Box::new([]),
                arg_occurrences: Vec::new(),
                generalized_params: Box::new([]),
                display: Box::new([]),
                mutual: crate::monad::state::MutualId(0),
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
        fn prim(&mut self, name: u32, p: agda_syntax::builtin::PrimitiveId, arity: u32) {
            self.add(
                name,
                Defn::Primitive(Box::new(PrimitiveData {
                    abstr: IsAbstract::ConcreteDef,
                    name: intern(p.as_str()),
                    clauses: Box::new([]),
                    inv: None,
                    compiled: None,
                    opaque: IsOpaque::TransparentDef,
                    covered: false,
                    terminates: true,
                })),
            );
            let mut tc = Tc::new(&mut self.st);
            bind_primitive(&mut tc, p, PrimFun::new(QNameId(name), arity)).expect("bind");
        }
        fn data(&mut self, name: u32, pars: u32) {
            let sort = self.st.terms.promote_ty(self.set0);
            self.add(
                name,
                Defn::Datatype(Box::new(DatatypeData {
                    n_pars: pars,
                    n_ixs: 0,
                    clause: None,
                    cons: Box::new([]),
                    sort,
                    mutual: None,
                    abstr: IsAbstract::ConcreteDef,
                    path_cons: Box::new([]),
                    positivity_checked: true,
                    transp: None,
                })),
            );
        }
        fn con0(&mut self, name: u32) -> TermId {
            let h = self.st.terms.intern_con_head(ConHead {
                name: QNameId(name),
                data_record: DataOrRecord::IsData,
                inductive: Induction::Inductive,
                fields: Box::new([]),
            });
            self.st.terms.con(Tier::Persistent, h, ConOrigin::ConOSystem, &[])
        }
        fn def(&mut self, f: u32, args: &[TermId]) -> TermId {
            let es: Vec<Elim> = args.iter().map(|&a| Elim::Apply(self.info, a)).collect();
            self.st.terms.def(Tier::Scratch, QNameId(f), &es)
        }
        fn var(&mut self, i: u32) -> TermId {
            self.st.terms.var(Tier::Scratch, i, &[])
        }
        fn lam(&mut self, body: TermId) -> TermId {
            self.st
                .terms
                .lam(Tier::Scratch, self.info, Abs::abs(intern("i"), body))
        }
        fn i0(&mut self) -> TermId {
            let t = crate::monad::builtin::get_builtin(&self.st, BuiltinId::BuiltinIZero);
            t.expect("bound")
        }
        fn level0(&mut self) -> TermId {
            let l = self.st.terms.closed_level(Tier::Scratch, 0);
            self.st.terms.level_term(Tier::Scratch, l)
        }
        fn nat_ty(&mut self) -> Type {
            let term = self.def(NAT, &[]);
            Type {
                sort: self.set0.sort,
                term,
            }
        }
        /// `A → B` at `Set₀`.
        fn arrow(&mut self, a: Type, b: Type) -> TermId {
            let dom = self.st.terms.alloc_dom(
                Tier::Scratch,
                Dom {
                    info: self.info,
                    name: NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(a.sort),
                    value: a.term,
                },
            );
            self.st.terms.pi(Tier::Scratch, dom, Abs::no_abs(intern("_"), b))
        }
        fn whnf(&mut self, t: TermId) -> TermId {
            let mut tc = Tc::new(&mut self.st);
            whnf(&mut tc, t).expect("reduction").ignore()
        }
        fn normalise(&mut self, t: TermId) -> TermId {
            let mut tc = Tc::new(&mut self.st);
            normalise(&mut tc, t).expect("reduction")
        }
    }

    use agda_syntax::builtin::{BuiltinId, PrimitiveId as PI};

    fn fix() -> Fix {
        let mut st = TCState::new();
        let info = st.terms.intern_arg_info(default_arg_info());
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let term = st.terms.sort_term(Tier::Persistent, s);
        // Only two things are read off `set0`: its *term*, the universe
        // `Set₀` used as a family body, and its *sort*, `Set₀`, which is the
        // sort of `Nat` and of the function types built below.  Nothing in
        // the evaluator reads a definition's type, so the pairing is not
        // otherwise checked.
        let mut fx = Fix {
            st,
            info,
            set0: Type { sort: s, term },
        };
        fx.add(INTERVAL, Defn::Axiom { constr_transp: false });
        fx.add(EMPTY, Defn::Axiom { constr_transp: false });
        fx.data(NAT, 0);
        fx.data(LIST, 1);
        let i0 = fx.con0(IZERO);
        let i1 = fx.con0(IONE);
        let interval = fx.st.terms.def(Tier::Persistent, QNameId(INTERVAL), &[]);
        let empty = fx.st.terms.def(Tier::Persistent, QNameId(EMPTY), &[]);
        {
            let mut tc = Tc::new(&mut fx.st);
            bind_builtin_name(&mut tc, BuiltinId::BuiltinInterval, interval).unwrap();
            bind_builtin_name(&mut tc, BuiltinId::BuiltinIZero, i0).unwrap();
            bind_builtin_name(&mut tc, BuiltinId::BuiltinIOne, i1).unwrap();
            bind_builtin_name(&mut tc, BuiltinId::BuiltinIsOneEmpty, empty).unwrap();
        }
        fx.prim(IMIN, PI::PrimIMin, 2);
        fx.prim(IMAX, PI::PrimIMax, 2);
        fx.prim(INEG, PI::PrimINeg, 1);
        fx.prim(TRANSP, PI::PrimTrans, 4);
        fx.prim(HCOMP, PI::PrimHComp, 5);
        fx.prim(COMP, PI::PrimComp, 5);
        fx
    }

    /// Scratch terms are not hash-consed, so equality is structural.
    fn show(fx: &Fix, t: TermId) -> String {
        crate::reduce::tests::show_term(&fx.st.terms, t)
    }

    fn assert_same(fx: &Fix, a: TermId, b: TermId) {
        assert_eq!(show(fx, a), show(fx, b));
    }

    fn head(fx: &Fix, t: TermId) -> Option<u32> {
        match fx.st.terms.term(t) {
            Term::Def(q, _) => Some(q.0),
            _ => None,
        }
    }

    #[test]
    fn join_blocked_is_upstreams_semigroup() {
        let nb = || Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, ());
        // Any blocker that is not `always()` stands for "blocked" here.
        let b = || Blocked::Blocked(Blocker::never(), ());
        assert!(matches!(join_blocked(nb(), nb()), Blocked::NotBlocked(..)));
        assert!(matches!(join_blocked(b(), nb()), Blocked::Blocked(..)));
        assert!(matches!(join_blocked(nb(), b()), Blocked::Blocked(..)));
        assert!(matches!(join_blocked(b(), b()), Blocked::Blocked(..)));
    }

    /// `transp (λ i → Nat) φ x = x` for *any* `φ`: a data type with no
    /// parameters has constant transport (`compData _ _ 0 DoTransp`).
    #[test]
    fn transport_in_a_parameterless_data_type_is_the_identity() {
        let mut fx = fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let nat = fx.def(NAT, &[]);
        let fam = fx.lam(nat);
        let phi = fx.var(1);
        let x = fx.var(0);
        let t = fx.def(TRANSP, &[ll, fam, phi, x]);
        let r = fx.whnf(t);
        assert_same(&fx, r, x);
    }

    /// With a parameter the kit is needed, and with no kit (this port today)
    /// a neutral base leaves the transport **stuck** — it must never come out
    /// as its base.
    #[test]
    fn transport_in_a_parameterised_data_type_without_a_kit_is_stuck() {
        let mut fx = fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let nat = fx.def(NAT, &[]);
        let list = fx.def(LIST, &[nat]);
        let fam = fx.lam(list);
        let i0 = fx.i0();
        let x = fx.var(0);
        let t = fx.def(TRANSP, &[ll, fam, i0, x]);
        let r = fx.whnf(t);
        assert_ne!(show(&fx, r), show(&fx, x));
        assert_eq!(head(&fx, r), Some(TRANSP));
    }

    /// `transp (λ i → Set) φ A = A`; `hcomp {Set}` is a normal form.
    #[test]
    fn the_universe_transports_trivially_and_hcomp_in_it_is_stuck() {
        let mut fx = fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let set = fx.set0.term;
        let fam = fx.lam(set);
        let phi = fx.var(1);
        let a = fx.var(0);
        let t = fx.def(TRANSP, &[ll, fam, phi, a]);
        let r = fx.whnf(t);
        assert_same(&fx, r, a);

        let u = fx.var(2);
        let h = fx.def(HCOMP, &[l, set, phi, u, a]);
        let r = fx.whnf(h);
        assert_eq!(head(&fx, r), Some(HCOMP));
    }

    /// The `Π` rule fires only under an elimination, and then computes all
    /// the way: `transp (λ i → Nat → Nat) i0 f x` normalises to `f x`.
    #[test]
    fn transport_in_a_function_type_waits_for_an_argument() {
        let mut fx = fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let (n1, n2) = (fx.nat_ty(), fx.nat_ty());
        let arr = fx.arrow(n1, n2);
        let fam = fx.lam(arr);
        let i0 = fx.i0();
        let f = fx.var(1);
        let t = fx.def(TRANSP, &[ll, fam, i0, f]);
        // No elimination: kept as it is.
        let r = fx.whnf(t);
        assert_eq!(head(&fx, r), Some(TRANSP));
        // One elimination: the rule fires.
        let x = fx.var(0);
        let tx = fx.def(TRANSP, &[ll, fam, i0, f, x]);
        let r = fx.normalise(tx);
        let fx_ = fx.st.terms.var(Tier::Scratch, 1, &[Elim::Apply(fx.info, x)]);
        assert_same(&fx, r, fx_);
    }

    /// `hcomp {Nat} {i0} u 5 = 5`: every face (there are none) is the literal
    /// `5`, so upstream's `allComponentsBack` returns the base.
    #[test]
    fn hcomp_of_a_literal_with_an_empty_system_is_the_literal() {
        let mut fx = fix();
        let l = fx.level0();
        let nat = fx.def(NAT, &[]);
        let i0 = fx.i0();
        let u = fx.var(0);
        let five = fx.st.terms.intern_literal(Literal::LitNat(BigInt::from(5u32)));
        let five = fx.st.terms.lit(Tier::Scratch, five);
        let t = fx.def(HCOMP, &[l, nat, i0, u, five]);
        let r = fx.whnf(t);
        assert_same(&fx, r, five);
    }

    /// `hcomp {Nat} {i0} u x` for a *neutral* `x` is stuck, never `x`
    /// (`RejHCompEmpty`'s wrong face), and its partial element is replaced by
    /// `λ i → isOneEmpty {l} {λ o → Nat}`.
    #[test]
    fn hcomp_with_an_empty_system_and_a_neutral_base_is_stuck_and_shrunk() {
        let mut fx = fix();
        let l = fx.level0();
        let nat = fx.def(NAT, &[]);
        let i0 = fx.i0();
        let u = fx.var(1);
        let x = fx.var(0);
        let t = fx.def(HCOMP, &[l, nat, i0, u, x]);
        let r = fx.whnf(t);
        assert_ne!(show(&fx, r), show(&fx, x));
        assert_eq!(head(&fx, r), Some(HCOMP));
        let es = fx.st.terms.spine(r).to_vec();
        let sys = es[3].is_apply().expect("an application");
        let Term::Lam(_, b) = fx.st.terms.term(sys) else {
            panic!("the system is a lambda");
        };
        assert_eq!(head(&fx, b.body), Some(EMPTY));
    }

    /// `hcomp` in a function type pushes the argument inside:
    /// `hcomp {Nat → Nat} u f x` becomes an `hcomp` in `Nat` whose base is
    /// `f x`.
    #[test]
    fn hcomp_in_a_function_type_applies_base_and_sides() {
        let mut fx = fix();
        let l = fx.level0();
        let (n1, n2) = (fx.nat_ty(), fx.nat_ty());
        let arr = fx.arrow(n1, n2);
        let phi = fx.var(3);
        let u = fx.var(2);
        let f = fx.var(1);
        let x = fx.var(0);
        let t = fx.def(HCOMP, &[l, arr, phi, u, f, x]);
        let r = fx.whnf(t);
        assert_eq!(head(&fx, r), Some(HCOMP));
        let es = fx.st.terms.spine(r).to_vec();
        assert_eq!(es.len(), 5);
        let a = es[1].is_apply().unwrap();
        assert_eq!(head(&fx, a), Some(NAT), "the new hcomp is in the codomain");
        let base = es[4].is_apply().unwrap();
        let fx_ = fx.st.terms.var(Tier::Scratch, 1, &[Elim::Apply(fx.info, x)]);
        let r = fx.normalise(base);
        assert_same(&fx, r, fx_);
    }

    /// `comp` at `φ = i0` in a parameterless data type with a literal base is
    /// the literal: `mkComp` builds `hcomp` of `transp`s, both of which
    /// compute here.
    #[test]
    fn comp_is_hcomp_of_transports() {
        let mut fx = fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let nat = fx.def(NAT, &[]);
        let fam = fx.lam(nat);
        let i0 = fx.i0();
        let u = fx.var(0);
        let seven = fx.st.terms.intern_literal(Literal::LitNat(BigInt::from(7u32)));
        let seven = fx.st.terms.lit(Tier::Scratch, seven);
        let t = fx.def(COMP, &[ll, fam, i0, u, seven]);
        let r = fx.whnf(t);
        assert_same(&fx, r, seven);
        // And with a neutral base it is stuck on the `hcomp`, not the base.
        let x = fx.var(1);
        let t = fx.def(COMP, &[ll, fam, i0, u, x]);
        let r = fx.whnf(t);
        assert_ne!(show(&fx, r), show(&fx, x));
        assert_eq!(head(&fx, r), Some(HCOMP));
    }

    /// `subst_endpoints` replaces exactly the assigned variables and leaves
    /// every other one where it was.
    #[test]
    fn subst_endpoints_keeps_the_other_variables() {
        let mut fx = fix();
        let (v0, v1, v2) = (fx.var(0), fx.var(1), fx.var(2));
        let t = fx.def(NAT, &[v0, v1, v2]);
        let mut bm = std::collections::BTreeMap::new();
        bm.insert(1u32, true);
        let r = {
            let mut tc = Tc::new(&mut fx.st);
            subst_endpoints(&mut tc, &bm, t).unwrap()
        };
        let i1 = crate::monad::builtin::get_builtin(&fx.st, BuiltinId::BuiltinIOne).unwrap();
        let want = fx.def(NAT, &[v0, i1, v2]);
        assert_same(&fx, r, want);
    }

    /* ---------------------------------------------------------------- */
    /* Glue and hcomp in the universe                                   */
    /* ---------------------------------------------------------------- */

    const GLUE: u32 = 13;
    const UNGLUE: u32 = 14;
    const UNGLUEU: u32 = 15;
    const POR: u32 = 16;
    const SUBOUT: u32 = 17;
    const FORALL: u32 = 18;
    const EQUIVFUN: u32 = 19;
    const EQUIVPROOF: u32 = 20;
    const TRANSPPROOF: u32 = 21;
    const SUBIN: u32 = 22;
    const ITISONE: u32 = 23;
    const LMAX: u32 = 24;
    const LSUC: u32 = 25;
    const PATH: u32 = 26;
    const SIGMA: u32 = 27;
    const SIGMACON: u32 = 28;
    const FST: u32 = 29;
    const SND: u32 = 30;

    /// [`fix`] plus everything `doGlueKanOp`/`doHCompUKanOp` fetch: the
    /// primitives at their upstream arities, the postulated builtins as
    /// axioms, and `BUILTIN SIGMA` as a two-field record (the shape
    /// `getSigmaKit` reads).
    fn glue_fix() -> Fix {
        let mut fx = fix();
        fx.prim(POR, PI::PrimPOr, 6);
        fx.prim(SUBOUT, PI::PrimSubOut, 5);
        fx.prim(FORALL, PI::PrimFaceForall, 1);
        fx.prim(GLUE, PI::PrimGlue, 6);
        fx.prim(UNGLUE, PI::Prim_unglue, 7);
        fx.prim(UNGLUEU, PI::Prim_unglueU, 5);
        for (q, b) in [
            (EQUIVFUN, BuiltinId::BuiltinEquivFun),
            (EQUIVPROOF, BuiltinId::BuiltinEquivProof),
            (TRANSPPROOF, BuiltinId::BuiltinTranspProof),
            (SUBIN, BuiltinId::BuiltinSubIn),
            (ITISONE, BuiltinId::BuiltinItIsOne),
            (LMAX, BuiltinId::BuiltinLevelMax),
            (LSUC, BuiltinId::BuiltinLevelSuc),
            (PATH, BuiltinId::BuiltinPath),
        ] {
            fx.add(q, Defn::Axiom { constr_transp: false });
            let t = fx.st.terms.def(Tier::Persistent, QNameId(q), &[]);
            let mut tc = Tc::new(&mut fx.st);
            bind_builtin_name(&mut tc, b, t).unwrap();
        }
        let fields: Box<[agda_syntax::common::Arg<QNameId>]> = Box::new([
            agda_syntax::common::Arg::new(default_arg_info(), QNameId(FST)),
            agda_syntax::common::Arg::new(default_arg_info(), QNameId(SND)),
        ]);
        let ch = fx.st.terms.intern_con_head(ConHead {
            name: QNameId(SIGMACON),
            data_record: DataOrRecord::IsRecord(
                agda_syntax::common::PatternOrCopattern::CopatternMatching,
            ),
            inductive: Induction::Inductive,
            fields: fields.clone(),
        });
        fx.add(
            SIGMA,
            Defn::Record(Box::new(crate::monad::state::RecordData {
                clause: None,
                con_head: ch,
                named_con: true,
                fields,
                tel: crate::syntax_internal::Tele::empty(),
                mutual: None,
                eta_equality: crate::monad::state::EtaEquality::Specified(true),
                pattern_matching: false,
                induction: Some(Induction::Inductive),
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                positivity_checked: true,
                comp: None,
            })),
        );
        let sigma = fx.st.terms.def(Tier::Persistent, QNameId(SIGMA), &[]);
        let mut tc = Tc::new(&mut fx.st);
        bind_builtin_name(&mut tc, BuiltinId::BuiltinSigma, sigma).unwrap();
        fx
    }

    /// Does `t` mention the definition `q` anywhere?  `show_term` prints a
    /// definition as `d<number>`; the number must not run on into another.
    fn mentions(fx: &Fix, t: TermId, q: u32) -> bool {
        let s = show(fx, t);
        let pat = format!("d{q}");
        s.match_indices(&pat).any(|(k, _)| {
            !s[k + pat.len()..]
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_digit())
        })
    }

    /// `Glue {l0} {l0} Nat {φ} T e`, with every argument but `Nat` a variable
    /// of Γ (`φ`, `T`, `e` = `var phi`, `var t`, `var e`).
    fn glue_ty(fx: &mut Fix, phi: TermId, t: TermId, e: TermId) -> TermId {
        let l = fx.level0();
        let nat = fx.def(NAT, &[]);
        fx.def(GLUE, &[l, l, nat, phi, t, e])
    }

    /// `hcomp` in a `Glue` type whose extent is neutral stays stuck at the
    /// head (upstream's `headStop`), and is *not* an error any more.
    #[test]
    fn hcomp_in_a_glue_type_is_stuck_at_the_head() {
        let mut fx = glue_fix();
        let (phi, t, e) = (fx.var(5), fx.var(4), fx.var(3));
        let g = glue_ty(&mut fx, phi, t, e);
        let (psi, u, u0) = (fx.var(2), fx.var(1), fx.var(0));
        let l = fx.level0();
        let h = fx.def(HCOMP, &[l, g, psi, u, u0]);
        let r = fx.whnf(h);
        assert_eq!(head(&fx, r), Some(HCOMP));
        assert_ne!(show(&fx, r), show(&fx, u0));
    }

    /// `unglue (hcomp {Glue …} u u0)` computes (`doGlueKanOp … Eliminated`)
    /// to an `hcomp` in the *base* type `A`, over `ψ ∨ φ`, whose base is
    /// `unglue u0` and whose `φ` face goes through `equivFun`.
    #[test]
    fn unglue_of_hcomp_in_glue_is_hcomp_in_the_base() {
        let mut fx = glue_fix();
        let (phi, t, e) = (fx.var(5), fx.var(4), fx.var(3));
        let g = glue_ty(&mut fx, phi, t, e);
        let (psi, u, u0) = (fx.var(2), fx.var(1), fx.var(0));
        let l = fx.level0();
        let nat = fx.def(NAT, &[]);
        let h = fx.def(HCOMP, &[l, g, psi, u, u0]);
        let ug = fx.def(UNGLUE, &[l, l, nat, phi, t, e, h]);
        let r = fx.whnf(ug);
        assert_eq!(head(&fx, r), Some(HCOMP), "{}", show(&fx, r));
        let es = fx.st.terms.spine(r).to_vec();
        assert_eq!(es.len(), 5);
        let ty = es[1].is_apply().unwrap();
        assert_same(&fx, ty, nat);
        let base = es[4].is_apply().unwrap();
        let want = fx.def(UNGLUE, &[l, l, nat, phi, t, e, u0]);
        assert_same(&fx, base, want);
        let ext = es[2].is_apply().unwrap();
        let want = fx.def(IMAX, &[psi, phi]);
        assert_same(&fx, ext, want);
        let sides = es[3].is_apply().unwrap();
        // The ψ face, under `λ i` and `λ o`: `unglue … (u i o)`, with Γ's
        // variables raised by exactly the two binders.
        assert!(
            show(&fx, sides).contains(&format!(
                "\\.d{UNGLUE} (lvl) (lvl) (d{NAT}) (@7) (@6) (@5) (@3 (@1) (@0))"
            )),
            "{}",
            show(&fx, sides)
        );
        assert!(mentions(&fx, sides, EQUIVFUN), "the φ face is equivFun of a filler");
        assert!(mentions(&fx, sides, UNGLUE), "the ψ face is unglue of the side");
    }

    /// `transp` over a `Glue` family whose extent at `i1` is neutral is stuck
    /// at the head, and `unglue` of it computes to an `hcomp` in `A i1`
    /// (`a1'`), which does not mention the `transp` it came from.
    #[test]
    fn transp_in_glue_is_stuck_but_unglue_of_it_computes() {
        let mut fx = glue_fix();
        // In `Γ, i`: φ = var 5, T = var 4, e = var 3 (Γ's 4, 3, 2).
        let (phi, t, e) = (fx.var(5), fx.var(4), fx.var(3));
        let body = glue_ty(&mut fx, phi, t, e);
        let fam = fx.lam(body);
        let l = fx.level0();
        let ll = fx.lam(l);
        let (r, u0) = (fx.var(1), fx.var(0));
        let tr = fx.def(TRANSP, &[ll, fam, r, u0]);
        let w = fx.whnf(tr);
        assert_eq!(head(&fx, w), Some(TRANSP));

        let (phi_g, t_g, e_g) = (fx.var(4), fx.var(3), fx.var(2));
        let nat = fx.def(NAT, &[]);
        let ug = fx.def(UNGLUE, &[l, l, nat, phi_g, t_g, e_g, tr]);
        let v = fx.whnf(ug);
        assert_eq!(head(&fx, v), Some(HCOMP), "{}", show(&fx, v));
        let es = fx.st.terms.spine(v).to_vec();
        let ty = es[1].is_apply().unwrap();
        assert_same(&fx, ty, nat);
        assert!(mentions(&fx, v, EQUIVPROOF), "a1' extends a fibre with equivProof");
        assert!(mentions(&fx, v, SUBOUT));
    }

    /// At the head, `transp (λ i → Glue A {i} T e)` *does* compute — the
    /// extent is `i1` at the end — to `t1' 1=1`, the first projection of the
    /// fibre `equivProof` extends.  (`transp` is the identity only where `r`
    /// holds; with `r` neutral this is the one non-trivial head equation.)
    #[test]
    fn transp_in_glue_with_full_extent_at_the_end_computes() {
        let mut fx = glue_fix();
        let (phi, t, e) = (fx.var(0), fx.var(4), fx.var(3));
        let body = glue_ty(&mut fx, phi, t, e);
        let fam = fx.lam(body);
        let l = fx.level0();
        let ll = fx.lam(l);
        let (r, u0) = (fx.var(1), fx.var(0));
        let tr = fx.def(TRANSP, &[ll, fam, r, u0]);
        let w = fx.whnf(tr);
        assert_ne!(head(&fx, w), Some(TRANSP), "{}", show(&fx, w));
        assert_eq!(head(&fx, w), Some(SUBOUT), "{}", show(&fx, w));
        let es = fx.st.terms.spine(w).to_vec();
        assert!(
            matches!(es.last(), Some(Elim::Proj(_, q)) if q.0 == FST),
            "t1' is the first projection"
        );
    }

    /// `hcomp {lsuc l} {Set l} {φ} T A`, the formal composition in the
    /// universe, with its level taken from the sort.
    fn hcomp_u(fx: &mut Fix, phi: TermId, t: TermId, a: TermId) -> TermId {
        let l = fx.level0();
        let set = fx.set0.term;
        fx.def(HCOMP, &[l, set, phi, t, a])
    }

    /// `transp` over an `hcomp` in the universe with a neutral extent is
    /// stuck at the head — the cubical Prelude's `fill` over
    /// `compPath-filler`, which used to be a refusal.
    #[test]
    fn transp_over_hcomp_in_the_universe_is_stuck_at_the_head() {
        let mut fx = glue_fix();
        let (phi, t) = (fx.var(4), fx.var(3));
        let nat = fx.def(NAT, &[]);
        let body = hcomp_u(&mut fx, phi, t, nat);
        let fam = fx.lam(body);
        let l = fx.level0();
        let ll = fx.lam(l);
        let (r, u0) = (fx.var(1), fx.var(0));
        let tr = fx.def(TRANSP, &[ll, fam, r, u0]);
        let w = fx.whnf(tr);
        assert_eq!(head(&fx, w), Some(TRANSP));
        assert_ne!(show(&fx, w), show(&fx, u0));
    }

    /// `unglueU (hcomp {hcomp {Set} T A} u u0)` is an `hcomp` in `A` whose
    /// base is `unglueU u0`; `unglueU (transp …)` is an `hcomp` in `A i1`
    /// extended by `transpProof`.
    #[test]
    fn unglue_u_of_kan_operations_computes() {
        let mut fx = glue_fix();
        let (phi, t) = (fx.var(5), fx.var(4));
        let nat = fx.def(NAT, &[]);
        let ty = hcomp_u(&mut fx, phi, t, nat);
        let (psi, u, u0) = (fx.var(2), fx.var(1), fx.var(0));
        let l = fx.level0();
        let bas = fx.var(3);
        let h = fx.def(HCOMP, &[l, ty, psi, u, u0]);
        let w = fx.whnf(h);
        assert_eq!(head(&fx, w), Some(HCOMP), "hcomp over hcomp {{Set}} is stuck at the head");
        let ug = fx.def(UNGLUEU, &[l, phi, t, bas, h]);
        let v = fx.whnf(ug);
        assert_eq!(head(&fx, v), Some(HCOMP), "{}", show(&fx, v));
        let es = fx.st.terms.spine(v).to_vec();
        assert_same(&fx, es[1].is_apply().unwrap(), nat);
        let base = es[4].is_apply().unwrap();
        assert_eq!(head(&fx, base), Some(UNGLUEU));
        assert!(mentions(&fx, es[3].is_apply().unwrap(), TRANSP), "φ face transports back");

        // In `Γ, i`, the same family, constant in `i`.
        let (phi_i, t_i) = (fx.var(6), fx.var(5));
        let body = hcomp_u(&mut fx, phi_i, t_i, nat);
        let fam = fx.lam(body);
        let ll = fx.lam(l);
        let (r, u0) = (fx.var(1), fx.var(0));
        let tr = fx.def(TRANSP, &[ll, fam, r, u0]);
        let ug = fx.def(UNGLUEU, &[l, phi, t, bas, tr]);
        let v = fx.whnf(ug);
        assert_eq!(head(&fx, v), Some(HCOMP), "{}", show(&fx, v));
        assert_same(&fx, fx.st.terms.spine(v)[1].is_apply().unwrap(), nat);
        assert!(mentions(&fx, v, TRANSPPROOF));
    }

    /// `unglue` of a `transp` over a family that is *not* a `Glue` stays
    /// stuck (upstream's `fallback`), rather than refusing or computing.
    #[test]
    fn unglue_of_transp_over_a_non_glue_family_is_stuck() {
        let mut fx = glue_fix();
        let l = fx.level0();
        let ll = fx.lam(l);
        let nat = fx.def(NAT, &[]);
        let list = fx.def(LIST, &[nat]);
        let fam = fx.lam(list);
        let (r, u0) = (fx.var(1), fx.var(0));
        let tr = fx.def(TRANSP, &[ll, fam, r, u0]);
        let (phi, t, e) = (fx.var(4), fx.var(3), fx.var(2));
        let ug = fx.def(UNGLUE, &[l, l, nat, phi, t, e, tr]);
        let v = fx.whnf(ug);
        assert_eq!(head(&fx, v), Some(UNGLUE));
    }
}
