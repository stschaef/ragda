//! `Agda.TypeChecking.Telescope.Path`.
//!
//! The half of upstream's module that the ported checker reads:
//! [`i_apply_vars`] (`IApplyVars`), which `checkIApplyConfluence` iterates
//! over.  `telePiPath`/`telePiPath_`, which rebuild a `PathP`-typed
//! with-function type from a telescope and a boundary, are ported below as
//! [`tele_pi_path_`].

use agda_syntax::common::NamedArg;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::syntax_internal::{
    Abs, DeBruijnPattern, Elim, Pattern, Sort, Tele, Telescope, Tier, Type, Univ,
};

use super::Boundary;

/// `telePiPath_ Δ t [(i,u)]`: quantify `t` over `Δ`, but where the boundary
/// names a variable `i` of `Δ`, build a `PathP` with the boundary's endpoints
/// instead of a `Π` over `i`.
///
/// ```haskell
/// -- | @telePiPath_ Δ t [(i,u)]@
/// --   Δ ⊢ t
/// --   i ∈ Δ
/// --   Δ ⊢ u_b : t  for  b ∈ {0,1}
/// telePiPath_ tel t bndry = telePiPath id argsLam tel t bndry
///  where
///    argsLam args tm = strengthenS impossible 1 `applySubst`
///      foldr (\ Arg{argInfo = ai, unArg = x} -> Lam ai . Abs x) tm args
///
/// telePiPath = \ reAbs lams tel t (Boundary bs) -> do
///   pathP <- fromMaybe __IMPOSSIBLE__ <$> getTerm' builtinPathP
///   let
///     loop []     EmptyTel          = return t
///     loop (x:xs) (ExtendTel a tel) = do
///         b <- traverse (loop xs) tel
///         case List.find ((x ==) . fst) bs of
///           Just (_,(u0,u1)) -> do
///             let names = teleArgNames $ unAbs tel
///             l <- getLevel b
///             return $ El (Type l) $
///               pathP `apply` [ argH (Level l), argN (Lam defaultArgInfo (unEl <$> b))
///                             , argN $ lams names u0, argN $ lams names u1 ]
///           Nothing    -> return $ El (mkPiSort a b) (Pi a (reAbs b))
///   loop (downFrom (size tel)) tel
///   where
///     getLevel b = do
///       s <- reduce $ getSort <$> b
///       case reAbs s of
///         NoAbs _ (Type l) -> return l
///         _ -> typeError $ PathAbstractionFailed b
/// ```
///
/// This is how a with-function whose parent clause bound an interval
/// copattern gets a `PathP` in its type, so that the with-clauses bind the
/// same interval variable as an `IApplyP` and inherit the parent's boundary —
/// `test/Fail/PathWithBoundary` is the case that shows the boundary is not
/// optional.
///
/// # Deviation from the Haskell original
///
/// * **A loop, innermost binder first**, rather than `loop` recursing over the
///   telescope (user-sized).  Entry `j` of an `n`-entry telescope is de Bruijn
///   index `n - 1 - j`, which is `downFrom (size tel)` read in order.
/// * **`getLevel`'s `NoAbs` test is a free-variable test.**  Upstream reads
///   the `Abs`/`NoAbs` tag of the reduced sort; this port's telescopes carry no
///   such tag, so the question "does the sort mention the interval variable"
///   is asked of the reduced sort directly, which is what the tag stands for.
/// * `PathAbstractionFailed` has no `TypeError` constructor in this port; it
///   is raised as a [`crate::rules::generic_error`] with upstream's text, a
///   rejection either way.
/// * Upstream's `lams` wraps the endpoint in `Lam`s over the binders *after*
///   `i` and then strengthens away `i` with `strengthenS impossible`.  An
///   endpoint that does mention `i` is upstream's `__IMPOSSIBLE__`; here it is
///   refused with [`TCErr::NotImplemented`] rather than panicking.
pub fn tele_pi_path_(tc: &mut Tc<'_>, tel: &Telescope, t: Type, bs: &Boundary) -> TCM<Type> {
    if bs.is_empty() {
        return Ok(super::tele_pi(&mut tc.st.terms, Tier::Scratch, tel, t));
    }
    let Some(path_p) =
        crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinPathP)
    else {
        // `fromMaybe __IMPOSSIBLE__`: a boundary only arises from a `PathP`.
        return crate::monad::base::impossible();
    };
    let n = tel.len();
    let mut cur = t;
    for j in (0..n).rev() {
        let e = tel.entries[j];
        let x = (n - 1 - j) as u32;
        match bs.lookup(x) {
            None => {
                let one = Tele {
                    entries: vec![e],
                };
                cur = super::tele_pi(&mut tc.st.terms, Tier::Scratch, &one, cur);
            }
            Some((u0, u1)) => {
                // `l <- getLevel b`, under the binder: `b` lives in entries
                // `0 ..= j`.
                let prefix = Tele {
                    entries: tel.entries[..=j].to_vec(),
                };
                let s = tc.add_context_tele(&prefix, |tc| {
                    crate::conversion::sorts::reduce_sort(tc, cur.sort)
                })?;
                let s = s.ignore();
                let l = match tc.st.terms.sort(s) {
                    Sort::Univ(Univ::UType, l)
                        if !crate::free::free_in(&tc.st.terms, 0, &l) =>
                    {
                        l
                    }
                    _ => {
                        return crate::rules::generic_error(
                            tc,
                            "PathAbstractionFailed: Path abstraction failed. The type may be \
                             non-fibrant or its sort depends on an interval variable",
                        )
                    }
                };
                let str1 = crate::substitute::strengthen_s(
                    &mut tc.st.terms,
                    1,
                    crate::substitute::id_s(),
                );
                let l = crate::substitute::apply_subst_level(&mut tc.st.terms, Tier::Scratch, str1, l);
                // `lams names u`: abstract over the binders after `i`, then
                // strengthen `i` away.
                let rest = Tele {
                    entries: tel.entries[j + 1..].to_vec(),
                };
                let mut lam_ends = [u0, u1];
                for u in lam_ends.iter_mut() {
                    let v = super::tele_lam(&mut tc.st.terms, Tier::Scratch, &rest, *u);
                    if crate::free::free_in(&tc.st.terms, 0, &v) {
                        return Err(TCErr::NotImplemented(
                            "telePiPath: a boundary endpoint that mentions its own interval \
                             variable (upstream's strengthenS impossible)",
                        ));
                    }
                    *u = crate::substitute::apply_subst_term(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        str1,
                        v,
                    );
                }
                let hidden = {
                    let mut ai = agda_syntax::common::default_arg_info();
                    ai.hiding = agda_syntax::common::Hiding::Hidden;
                    tc.st.terms.intern_arg_info(ai)
                };
                let vis = tc
                    .st
                    .terms
                    .intern_arg_info(agda_syntax::common::default_arg_info());
                let lt = tc.st.terms.level_term(Tier::Scratch, l);
                let line = tc.st.terms.lam(
                    Tier::Scratch,
                    vis,
                    Abs::abs(e.name, cur.term),
                );
                let term = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    path_p,
                    &[
                        Elim::Apply(hidden, lt),
                        Elim::Apply(vis, line),
                        Elim::Apply(vis, lam_ends[0]),
                        Elim::Apply(vis, lam_ends[1]),
                    ],
                );
                let sort = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l);
                cur = Type { sort, term };
            }
        }
    }
    Ok(cur)
}

/// `iApplyVars`: the interval copattern variables of a pattern list, as de
/// Bruijn indices, in left-to-right (pre-order) position.
///
/// ```haskell
/// instance DeBruijn a => IApplyVars (Pattern' a) where
///   iApplyVars = \case
///     IApplyP _ t u x -> [ fromMaybe __IMPOSSIBLE__ $ deBruijnView x ]
///     VarP{}          -> []
///     ProjP{}         -> []
///     LitP{}          -> []
///     DotP{}          -> []
///     DefP _ _ ps     -> iApplyVars ps
///     ConP _ _ ps     -> iApplyVars ps
/// ```
///
/// Iterative: a pattern nests as deep as the source text.
#[must_use]
pub fn i_apply_vars(ps: &[NamedArg<DeBruijnPattern>]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut work: Vec<&DeBruijnPattern> = ps.iter().rev().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::IApplyP(_, _, _, x) => out.push(x.index),
            Pattern::VarP(..) | Pattern::ProjP(..) | Pattern::LitP(..) | Pattern::DotP(..) => {}
            Pattern::DefP(_, _, qs) | Pattern::ConP(_, _, qs) => {
                work.extend(qs.iter().rev().map(|q| &q.thing.thing));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax_internal::{DBPatVar, PatternInfoId, Terms, Tier};
    use agda_syntax::common::{default_arg_info, unnamed, Arg};

    fn var(i: u32) -> DBPatVar {
        DBPatVar {
            name: agda_utils::intern("x"),
            index: i,
        }
    }

    /// Only `IApplyP` contributes, in pattern order.
    #[test]
    fn collects_interval_variables_in_order() {
        let mut terms = Terms::new();
        let t = terms.var(Tier::Scratch, 9, &[]);
        let ps: Vec<NamedArg<DeBruijnPattern>> = vec![
            Arg::new(default_arg_info(), unnamed(Pattern::VarP(PatternInfoId(0), var(3)))),
            Arg::new(
                default_arg_info(),
                unnamed(Pattern::IApplyP(PatternInfoId(0), t, t, var(1))),
            ),
            Arg::new(
                default_arg_info(),
                unnamed(Pattern::IApplyP(PatternInfoId(0), t, t, var(0))),
            ),
        ];
        assert_eq!(i_apply_vars(&ps), vec![1, 0]);
    }
}
