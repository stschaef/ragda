//! `Conversion.hs`'s syntax-directed step: `compareAtom`, `compareMetas`,
//! `compareDom`, `bothAbsurd`, plus the record eta-expansion `compareTerm'`
//! needs.

use crate::conversion::{opts, CompareAs, CompareDirection};
use crate::monad::base::{pattern_violation, Comparison, Tc, TCM};
use crate::monad::state::{Defn, IsForced, Polarity};
use crate::syntax_internal::{
    Blocked, Blocker, ConHeadId, Elim, QNameId, Telescope, Term, TermId, Tier, Type,
};
use agda_syntax::common::{MetaId, ProjOrigin};
use agda_syntax::literal::Literal;
use num_bigint::BigInt;

/* -------------------------------------------------------------------------- */
/* Head types                                                                 */
/* -------------------------------------------------------------------------- */

/// `computeDefType f`, for a non-projection-like head: the declared type.
pub fn compute_def_head_type(tc: &mut Tc<'_>, f: QNameId) -> TCM<Type> {
    match tc.st.def_id(f).and_then(|i| tc.st.definition(i)) {
        Some(d) => Ok(d.ty.get()),
        None => {
            // The name is not in the signature.  Upstream would have failed in
            // `getConstInfo`; here it is a blocked comparison, which is the
            // gentler of the two and matches `Blocker::UnblockOnDef`.
            pattern_violation(Blocker::UnblockOnDef(f))
        }
    }
}

/// `computeElimHeadType f es es'`: for a projection-like head the parameters
/// have to be recovered from the principal argument.
pub fn compute_elim_head_type(
    tc: &mut Tc<'_>,
    f: QNameId,
    es: &[Elim],
    es2: &[Elim],
) -> TCM<Type> {
    let _ = if es.is_empty() { es2 } else { es };
    // `computeDefType` only differs from `defType` for projection-like
    // functions, and then only in that it *instantiates* the parameters, which
    // `compare_elims` does anyway as it walks the spine.  Handing back the
    // declared type is therefore correct here and is what upstream does for
    // every non-projection-like name.
    compute_def_head_type(tc, f)
}

/// `getFullyAppliedConType c t`: the type of constructor `c` at the data type
/// `t`, i.e. with the datatype parameters substituted in.
pub fn con_type(tc: &mut Tc<'_>, c: ConHeadId, t: Type) -> TCM<Type> {
    let name = tc.st.terms.con_head(c).name;
    let Some(d) = tc.st.def_id(name).and_then(|i| tc.st.definition(i)) else {
        return pattern_violation(Blocker::UnblockOnDef(name));
    };
    let cty = d.ty.get();
    let n_pars = match &d.the_def {
        Defn::Constructor(cd) => cd.n_pars as usize,
        _ => 0,
    };
    if n_pars == 0 {
        return Ok(cty);
    }
    let t = crate::conversion::elims::abort_if_blocked(tc, t)?;
    let Term::Def(_, _) = tc.st.terms.term(t.term) else {
        // Agda #921: this can happen when termination checking failed, so give
        // up gracefully rather than crash.
        return pattern_violation(Blocker::never());
    };
    let es: Vec<Elim> = tc.st.terms.spine(t.term).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return pattern_violation(Blocker::never());
    };
    if args.len() < n_pars {
        return pattern_violation(Blocker::never());
    }
    let vs: Vec<TermId> = args[..n_pars].iter().map(|(_, x)| *x).collect();
    match crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, &vs) {
        Some(r) => Ok(r),
        None => pattern_violation(Blocker::never()),
    }
}

/* -------------------------------------------------------------------------- */
/* Record eta-expansion                                                       */
/* -------------------------------------------------------------------------- */

/// An `Args`: a spine that is applications only, as info/term pairs.
pub type Args = Vec<(crate::syntax_internal::ArgInfoId, TermId)>;

/// The result of eta-expanding a record: its telescope at the given
/// parameters, and its field values.
pub type EtaExpansion = Option<(Telescope, Args)>;

/// `etaExpandRecord r pars u`: the record telescope at `pars`, and the field
/// values of `u`.
///
/// `None` means `u` is a constructor of a *different* record type, which
/// Agda #8636 records as a real possibility; the caller falls back to atomic
/// comparison so that the user sees a conversion error rather than an internal
/// one.
pub fn eta_expand_record(
    tc: &mut Tc<'_>,
    r: QNameId,
    pars: &[Elim],
    u: TermId,
) -> TCM<EtaExpansion> {
    let Some(d) = tc.st.def_id(r).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let Defn::Record(rd) = &d.the_def else {
        return Ok(None);
    };
    let (con, fields, tel) = (rd.con_head, rd.fields.clone(), rd.tel.clone());
    let Some(par_args) = crate::conversion::all_apply_elims(pars) else {
        return Ok(None);
    };
    let vs: Vec<TermId> = par_args.iter().map(|(_, t)| *t).collect();
    let tel = if vs.is_empty() {
        tel
    } else {
        let n = std::cmp::min(vs.len(), tel.len());
        crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel, &vs[..n])
    };

    match tc.st.terms.term(u) {
        Term::Con(c, _, _) => {
            if c != con {
                return Ok(None);
            }
            let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            match crate::conversion::all_apply_elims(&es) {
                Some(args) => Ok(Some((tel, args))),
                None => Ok(None),
            }
        }
        _ => {
            let mut args = Vec::with_capacity(fields.len());
            for f in fields.iter() {
                let e = [Elim::Proj(ProjOrigin::ProjSystem, f.thing)];
                let v =
                    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, u, &e);
                let info = tc.st.terms.intern_arg_info(f.info.clone());
                args.push((info, v));
            }
            Ok(Some((tel, args)))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* constructorForm                                                            */
/* -------------------------------------------------------------------------- */

/// `constructorForm`: turn a natural-number literal into `zero`/`suc _`.
///
/// Only needed when the *other* side is not a literal, which is why
/// `compareAtom` guards the call.  Inert until
/// [`crate::monad::state::TCState::set_nat_constructors`] has been told the
/// names, exactly as in `reduce.rs`.
fn constructor_form(tc: &mut Tc<'_>, t: TermId) -> TermId {
    let Term::Lit(l) = tc.st.terms.term(t) else {
        return t;
    };
    let Some((zero, suc)) = tc.st.reduce_cache_mut().nat_constructors() else {
        return t;
    };
    let Literal::LitNat(k) = tc.st.terms.literal(l).clone() else {
        return t;
    };
    if k == BigInt::from(0u32) {
        let Some(c) = tc.st.terms.lookup_con_head(zero) else {
            return t;
        };
        tc.st
            .terms
            .con(Tier::Scratch, c, agda_syntax::common::ConOrigin::ConOSystem, &[])
    } else {
        let Some(c) = tc.st.terms.lookup_con_head(suc) else {
            return t;
        };
        let lid = tc
            .st
            .terms
            .intern_literal(Literal::LitNat(k - BigInt::from(1u32)));
        let arg = tc.st.terms.lit(Tier::Scratch, lid);
        let info = tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        tc.st.terms.con(
            Tier::Scratch,
            c,
            agda_syntax::common::ConOrigin::ConOSystem,
            &[Elim::Apply(info, arg)],
        )
    }
}

/* -------------------------------------------------------------------------- */
/* compareAtom                                                                */
/* -------------------------------------------------------------------------- */

/// `compareAtomDir`.
pub fn compare_atom_dir(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    a: CompareAs,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    match dir {
        CompareDirection::DirEq => compare_atom(tc, Comparison::CmpEq, a, u, v),
        CompareDirection::DirLeq => compare_atom(tc, Comparison::CmpLeq, a, u, v),
        CompareDirection::DirGeq => compare_atom(tc, Comparison::CmpLeq, a, v, u),
    }
}

/// `compareAtom`: syntax-directed equality on atomic values.
pub fn compare_atom(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    crate::conversion::deeper(tc, "compareAtom", |tc| {
        // If a `PatternErr` comes out, rebuild the constraint.
        crate::constraints::catch_value_constraint(tc, cmp, t, m, n, |tc| {
            compare_atom_go(tc, cmp, t, m, n)
        })
    })
}

fn compare_atom_go(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    m0: TermId,
    n0: TermId,
) -> TCM<()> {
    let mb = crate::reduce::whnf(tc, m0)?;
    let mb = crate::meta_vars::eta_expand_blocked(tc, mb)?;
    let nb = crate::reduce::whnf(tc, n0)?;
    let nb = crate::meta_vars::eta_expand_blocked(tc, nb)?;

    let blocker = mb.blocker().either(nb.blocker());

    // `constructorForm` changes a literal to constructors, but only when the
    // other side is not itself a literal.
    let (mv, nv) = (*mb.value(), *nb.value());
    let both_lits = matches!(tc.st.terms.term(mv), Term::Lit(_))
        && matches!(tc.st.terms.term(nv), Term::Lit(_));
    let (mv, nv) = if both_lits {
        (mv, nv)
    } else {
        (constructor_form(tc, mv), constructor_form(tc, nv))
    };
    // `unLevel`: see `levels::un_level`.
    let m = crate::conversion::levels::un_level(&tc.st.terms, mv);
    let n = crate::conversion::levels::un_level(&tc.st.terms, nv);

    if crate::conversion::syntactically_equal(m, n) {
        return Ok(());
    }

    let cmp_blocked = tc.env.flags.compare_blocked();
    let dir = CompareDirection::from_cmp(cmp);
    let rid = dir.flip();

    // Two metas.
    if let (Term::MetaV(x, _), Term::MetaV(y, _)) = (tc.st.terms.term(m), tc.st.terms.term(n)) {
        let xs: Vec<Elim> = tc.st.terms.spine(m).to_vec();
        let ys: Vec<Elim> = tc.st.terms.spine(n).to_vec();
        return compare_metas(tc, cmp, t, x, &xs, y, &ys);
    }
    // One side a meta.
    if let Term::MetaV(x, _) = tc.st.terms.term(m) {
        let es: Vec<Elim> = tc.st.terms.spine(m).to_vec();
        return assign_here(tc, dir, x, &es, n, t);
    }
    if let Term::MetaV(x, _) = tc.st.terms.term(n) {
        let es: Vec<Elim> = tc.st.terms.spine(n).to_vec();
        return assign_here(tc, rid, x, &es, m, t);
    }

    let m_blocked = matches!(mb, Blocked::Blocked(..));
    let n_blocked = matches!(nb, Blocked::Blocked(..));
    // `(Blocked{}, Blocked{}) | not cmpBlocked -> checkDefinitionalEquality`,
    // where `checkDefinitionalEquality = unlessM (pureCompareAs CmpEq t m n)
    // notEqual`: two blocked terms are compared *purely* — structurally,
    // without assigning a meta or leaving a constraint — and a rigid failure
    // is a failure, not a postponement.  This is what lets `(p ∙ q) i` and
    // `compPath-filler p q i1 i` be seen equal while their `hcomp`s are both
    // stuck on the type `A` that generalisation has yet to abstract
    // (`Cubical.Foundations.Prelude`'s `compPathP'-filler`).
    if !cmp_blocked && m_blocked && n_blocked {
        return if crate::conversion::pure_compare_as(tc, Comparison::CmpEq, t, m, n, &blocker)? {
            Ok(())
        } else {
            crate::conversion::fail_conversion(tc, cmp, m, n, t)
        };
    }
    if !cmp_blocked && (m_blocked || n_blocked) {
        // Upstream would try `useInjectivity` when exactly one side is
        // blocked; `TypeChecking/Injectivity.hs` is not in this wave, and its
        // fallback is exactly this: postpone on the blocker.
        return pattern_violation(blocker);
    }

    crate::constraints::block_on_error(tc, blocker, move |tc| {
        compare_atom_heads(tc, cmp, t, m, n)
    })
}

fn assign_here(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    es: &[Elim],
    v: TermId,
    t: CompareAs,
) -> TCM<()> {
    crate::conversion::assign_e(tc, dir, x, es, v, t, move |tc, u, w| {
        crate::conversion::compare_as_dir(tc, dir, t, u, w)
    })
}

fn compare_atom_heads(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let not_equal = |tc: &mut Tc<'_>| crate::conversion::fail_conversion(tc, cmp, m, n, t);
    match (tc.st.terms.term(m), tc.st.terms.term(n)) {
        (Term::Pi(..), Term::Pi(..)) => equal_fun_ty(tc, cmp, m, n),

        (Term::Sort(s1), Term::Sort(s2)) => {
            if opts(tc).cumulativity {
                crate::conversion::sorts::compare_sort(tc, cmp, s1, s2)
            } else {
                crate::conversion::sorts::equal_sort(tc, s1, s2)
            }
        }

        (Term::Lit(l1), Term::Lit(l2)) => {
            if l1 == l2 || tc.st.terms.literal(l1) == tc.st.terms.literal(l2) {
                Ok(())
            } else {
                not_equal(tc)
            }
        }

        (Term::Var(i, _), Term::Var(j, _)) if i == j => {
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return crate::monad::base::impossible();
            };
            let es1: Vec<Elim> = tc.st.terms.spine(m).to_vec();
            let es2: Vec<Elim> = tc.st.terms.spine(n).to_vec();
            let head = tc.st.terms.var(Tier::Scratch, i, &[]);
            // Variables are invariant in their arguments.
            crate::conversion::elims::compare_elims(tc, &[], &[], a, head, &es1, &es2)
        }

        (Term::Def(f, _), Term::Def(f2, _)) => {
            // 1. All absurd lambdas are equal.
            if both_absurd(tc, f, f2) {
                return Ok(());
            }
            // 2. Unequal heads: the only chance would be SIZE/SIZELT
            //    subtyping, which needs the sized-types module.
            if f != f2 {
                return not_equal(tc);
            }
            let es1: Vec<Elim> = tc.st.terms.spine(m).to_vec();
            let es2: Vec<Elim> = tc.st.terms.spine(n).to_vec();
            // 3a. No arguments: done.
            if es1.is_empty() && es2.is_empty() {
                return Ok(());
            }
            // 3b. The cubical `unglue`/`unglueU`/`subOut` shortcuts need the
            //     builtin table; see `cubical`'s header.
            let a = compute_elim_head_type(tc, f, &es1, &es2)?;
            let pol = polarity_of(tc, cmp, f);
            let head = tc.st.terms.def(Tier::Scratch, f, &[]);
            crate::conversion::elims::compare_elims(tc, &pol, &[], a, head, &es1, &es2)
        }

        (Term::Con(x, ci, _), Term::Con(y, _, _)) if x == y => {
            let Some(a) = t.ty() else {
                return crate::monad::base::impossible();
            };
            let a2 = con_type(tc, x, a)?;
            let forced = forced_args(tc, x);
            let es1: Vec<Elim> = tc.st.terms.spine(m).to_vec();
            let es2: Vec<Elim> = tc.st.terms.spine(n).to_vec();
            let head = tc.st.terms.con(
                Tier::Scratch,
                x,
                ci,
                &[],
            );
            // Constructors are covariant in their arguments
            // (test/succeed/CovariantConstructors).
            let pol = vec![
                crate::conversion::elims::pol_from_cmp(cmp);
                std::cmp::max(es1.len(), es2.len())
            ];
            crate::conversion::elims::compare_elims(tc, &pol, &forced, a2, head, &es1, &es2)
        }

        _ => not_equal(tc),
    }
}

/// `getPolarity' cmp f`.
pub(crate) fn polarity_of(tc: &Tc<'_>, cmp: Comparison, f: QNameId) -> Vec<Polarity> {
    let Some(d) = tc.st.def_id(f).and_then(|i| tc.st.definition(i)) else {
        return Vec::new();
    };
    if cmp == Comparison::CmpEq {
        // At `CmpEq` every argument is invariant, so the polarity vector is
        // only useful for `Nonvariant`, which upstream keeps.
        return d
            .polarity
            .iter()
            .map(|p| match p {
                Polarity::Nonvariant => Polarity::Nonvariant,
                _ => Polarity::Invariant,
            })
            .collect();
    }
    d.polarity.to_vec()
}

fn forced_args(tc: &Tc<'_>, c: ConHeadId) -> Vec<IsForced> {
    let name = tc.st.terms.con_head(c).name;
    match tc.st.def_id(name).and_then(|i| tc.st.definition(i)) {
        Some(d) => match &d.the_def {
            Defn::Constructor(cd) => cd.forced.to_vec(),
            _ => Vec::new(),
        },
        None => Vec::new(),
    }
}

/// `compareAtom`'s function-type case.
fn equal_fun_ty(tc: &mut Tc<'_>, cmp: Comparison, t1: TermId, t2: TermId) -> TCM<()> {
    let (Term::Pi(d1, b1), Term::Pi(d2, b2)) = (tc.st.terms.term(t1), tc.st.terms.term(t2))
    else {
        return crate::monad::base::impossible();
    };
    compare_dom(
        tc,
        cmp,
        d2,
        d1,
        b1,
        b2,
        |tc| crate::conversion::fail_conversion(tc, cmp, t1, t2, CompareAs::AsTypes),
        // `compareType cmp (absBody b1) (absBody b2)` (`Conversion.hs`,
        // `equalFun`).  `absBody`, not `unAbs`: `compare_dom` runs this
        // continuation *inside* the binder, and a `NoAbs` body still lives
        // outside it.  See [`crate::conversion::open_abs_type`] for the bug
        // this caused.
        |tc| {
            let c1 = crate::conversion::open_abs_type(tc, b1);
            let c2 = crate::conversion::open_abs_type(tc, b2);
            crate::conversion::compare_type(tc, cmp, c1, c2)
        },
    )
}

/// `compareDom`: check `a1 cmp a2` and continue in the extended context.
#[allow(clippy::too_many_arguments)]
pub fn compare_dom(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    dom1: crate::syntax_internal::DomId,
    dom2: crate::syntax_internal::DomId,
    b1: crate::syntax_internal::Abs<Type>,
    b2: crate::syntax_internal::Abs<Type>,
    err: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
    cont: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    let (d1, d2) = (
        *tc.st.terms.dom(dom1),
        *tc.st.terms.dom(dom2),
    );
    let (i1, i2) = (
        tc.st.terms.arg_info(d1.info).clone(),
        tc.st.terms.arg_info(d2.info).clone(),
    );
    use agda_syntax::common as c;
    let compatible = c::same_hiding(&i1, &i2)
        && c::same_relevance(&i1.modality.relevance, &i2.modality.relevance)
        && c::same_quantity(&i1.modality.quantity, &i2.modality.quantity)
        && i1.modality.cohesion == i2.modality.cohesion
        && i1.modality.polarity == i2.modality.polarity
        && d1.is_finite == d2.is_finite
        && tc.st.terms.dom_rew(dom1).is_some() == tc.st.terms.dom_rew(dom2).is_some();
    if !compatible {
        return err(tc);
    }
    let a1 = d1.as_type();
    let a2 = d2.as_type();
    let dependent = !c::is_irrelevant(&i1.modality)
        && b2.kind == crate::syntax_internal::AbsKind::Abs
        && crate::free::is_binder_used(&tc.st.terms, &b2);

    let pid = crate::constraints::new_problem(tc, |tc| {
        crate::conversion::compare_type(tc, cmp, a1, a2)
    })?;
    let dom = if dependent {
        // Block the domain type on the problem so that the codomain does not
        // silently use an unconfirmed domain.
        let blocked = crate::meta_vars::block_type_on_problem(tc, a1, pid)?;
        tc.st.terms.alloc_dom(
            Tier::Scratch,
            crate::syntax_internal::Dom {
                sort: Some(blocked.sort),
                value: blocked.term,
                ..d1
            },
        )
    } else {
        dom1
    };
    let entry = crate::monad::context::CxEntry {
        name: b1.name,
        dom,
    };
    tc.add_context(entry, cont)?;
    // Agda #1258: the codomain comparison is *not* blocked by getting stuck on
    // the domain; only the domain type in the context is.
    crate::constraints::steal_constraints(tc, pid);
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* compareMetas                                                               */
/* -------------------------------------------------------------------------- */

/// `compareMetas`: `x xArgs cmp y yArgs`.
#[allow(clippy::too_many_arguments)]
pub fn compare_metas(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    x: MetaId,
    x_args: &[Elim],
    y: MetaId,
    y_args: &[Elim],
) -> TCM<()> {
    if x == y {
        let b = Blocker::UnblockOnMeta(x);
        return crate::constraints::block_on_error(tc, b, |tc| {
            compare_same_meta(tc, t, x, x_args, y_args)
        });
    }
    let p1 = tc.st.meta(x).priority;
    let p2 = tc.st.meta(y).priority;
    let dir = CompareDirection::from_cmp(cmp);
    let rid = dir.flip();

    // Try the higher priority meta first; ties break on the id.
    let x_first = (p1, x) > (p2, y);

    /// One of the two assignment attempts `compareMetas` makes.
    type Attempt<'b> = Box<dyn FnOnce(&mut Tc<'_>) -> TCM<()> + 'b>;

    // `retry`: a pattern violation on `alwaysUnblock` means "start over", and
    // is how upstream signals that the first attempt has already changed the
    // state (pruning) in a way the second attempt must see.
    let solve_x = |tc: &mut Tc<'_>| {
        let v = tc.st.terms.meta_v(Tier::Scratch, y, y_args);
        crate::conversion::assign_e(tc, dir, x, x_args, v, t, |_tc, _u, _w| {
            pattern_violation(Blocker::always())
        })
    };
    let solve_y = |tc: &mut Tc<'_>| {
        let v = tc.st.terms.meta_v(Tier::Scratch, x, x_args);
        crate::conversion::assign_e(tc, rid, y, y_args, v, t, |_tc, _u, _w| {
            pattern_violation(Blocker::always())
        })
    };

    // Agda #2978: the first attempt might have *pruned* the low-priority meta,
    // so the second attempt re-checks whether it is still open.
    let (first, second): (Attempt<'_>, Attempt<'_>) = if x_first {
        (
            Box::new(solve_x),
            Box::new(move |tc: &mut Tc<'_>| {
                if !tc.st.is_open_meta(y) {
                    return pattern_violation(Blocker::always());
                }
                solve_y(tc)
            }),
        )
    } else {
        (
            Box::new(solve_y),
            Box::new(move |tc: &mut Tc<'_>| {
                if !tc.st.is_open_meta(x) {
                    return pattern_violation(Blocker::always());
                }
                solve_x(tc)
            }),
        )
    };

    // Unblock on *either* unblocker: if the first attempt blocks, the second
    // may still succeed later.
    crate::monad::base::catch_pattern_err(
        tc,
        first,
        move |tc, b| crate::constraints::add_or_unblocker(tc, b, second),
    )
}

/// `compareMetas` when both sides are the same meta.
fn compare_same_meta(
    tc: &mut Tc<'_>,
    t: CompareAs,
    x: MetaId,
    x_args: &[Elim],
    y_args: &[Elim],
) -> TCM<()> {
    let fallback = |tc: &mut Tc<'_>| {
        let a = crate::meta_vars::meta_type(tc, x)?;
        let head = tc.st.terms.meta_v(Tier::Scratch, x, &[]);
        // A "pure" comparison: definitional equality only, no meta solving.
        tc.scoped(
            |e| e.flags.set_assign_metas(false),
            |tc| {
                crate::conversion::elims::compare_elims(tc, &[], &[], a, head, x_args, y_args)
            },
        )
    };
    if tc.env.flags.compare_blocked() {
        let a = crate::meta_vars::meta_type(tc, x)?;
        let head = tc.st.terms.meta_v(Tier::Scratch, x, &[]);
        return crate::conversion::elims::compare_elims(tc, &[], &[], a, head, x_args, y_args);
    }
    let _ = t;
    match crate::conversion::intersect_vars(&tc.st.terms, x_args, y_args) {
        // All relevant arguments are variables: prune the ones that differ.
        Some(kills) => {
            use crate::meta_vars::occurs::PruneResult::*;
            match crate::meta_vars::occurs::kill_args(tc, &kills, x)? {
                NothingToPrune | PrunedEverything => Ok(()),
                PrunedNothing | PrunedSomething => fallback(tc),
            }
        }
        None => fallback(tc),
    }
}

/* -------------------------------------------------------------------------- */
/* bothAbsurd                                                                 */
/* -------------------------------------------------------------------------- */

/// `bothAbsurd`: two **absurd lambdas** are always equal.
///
/// ```haskell
/// bothAbsurd f f'
///   | isAbsurdLambdaName f, isAbsurdLambdaName f' = do
///       -- Double check we are really dealing with absurd lambdas:
///       -- Their functions should not have bodies.
///       case (theDef def, theDef def') of
///         (Function{ funClauses = [Clause{ clauseBody = Nothing }] },
///          Function{ funClauses = [Clause{ clauseBody = Nothing }] }) -> return True
///         _ -> return False
///   | otherwise = return False
/// ```
///
/// # The guard is the rule; the body test is only the double check
///
/// This used to be the body test **alone**, with the note "the name test is a
/// concrete-syntax property that `QNameId` does not expose here … a function
/// whose only clause has no body is an absurd lambda whatever it is called".
/// Both halves of that were wrong: the name is reachable through
/// `Terms::qname`, and a bodiless single clause is *not* an absurd lambda —
/// it is any function defined by an absurd match. So
///
/// ```agda
/// abort : (A : Set) {_ : ⊥} → A
/// abort A {}
/// test : (x y : ⊥) → abort Bool {x} ≡ abort Bool {y}
/// test x y = refl
/// ```
///
/// (`~/agda/test/Fail/Issue2580`, whose golden is `[UnequalTerms]`) took this
/// arm and **returned `Ok(())` without comparing the spines at all** — a
/// wrong accept for every user-written absurd match, which is a very common
/// shape. `scripts/sweep-corpora.sh` could not see it because the case opens
/// `import Agda.Builtin.Bool`, which did not certify until the `COMPILE`
/// pragma landed in this same commit.
///
/// Upstream's rule is about the *generated* name `.absurdlambda`, which is
/// what `\ ()` elaborates to and which nothing user-written can be called.
/// This build does not generate absurd lambdas at all yet
/// (`rules::term::check_expr` refuses `A.AbsurdLam`), so the guard makes this
/// function constantly `false` today — which is the honest answer, and it
/// becomes live, correctly, the day absurd lambdas land.
#[must_use]
pub fn both_absurd(tc: &Tc<'_>, f: QNameId, g: QNameId) -> bool {
    /// `absurdLambdaName` (`Monad/Base.hs:7233`).
    const ABSURD_LAMBDA_NAME: &str = ".absurdlambda";
    let absurd_lambda = |q: QNameId| {
        // `isAbsurdLambdaName = (absurdLambdaName ==) . prettyShow . qnameName`.
        //
        // `Terms::qname` panics on a handle its table did not produce, and the
        // `conversion` unit tests build `QNameId`s by hand, so the length is
        // checked rather than trusted.  The handle *is* the index.
        let names = tc.st.terms.qnames();
        (q.0 as usize) < names.len()
            && names.qname(q).name.canonical.to_raw_name() == ABSURD_LAMBDA_NAME
    };
    let body_less = |q: QNameId| {
        tc.st
            .def_id(q)
            .and_then(|i| tc.st.definition(i))
            .is_some_and(|d| match &d.the_def {
                Defn::Function(fd) => {
                    fd.clauses.len() == 1 && fd.clauses[0].body.is_none()
                }
                _ => false,
            })
    };
    absurd_lambda(f) && absurd_lambda(g) && body_less(f) && body_less(g)
}
