//! Mirrors `Agda.TypeChecking.DisplayForm` (`displayForm`,
//! `matchDisplayForm`) and the module-application half of display-form
//! creation (`Monad/Signature.hs`'s `addDisplayForms`).
//!
//! # Deviation from the Haskell original
//!
//! * The forms of `DISPLAY` pragmas and of module applications live in one
//!   table, [`PragmaDisplayForms`](crate::monad::state::PragmaDisplayForms),
//!   which every run has and interfaces carry, not in
//!   `defDisplay`/`stImportsDisplayForms`/`stImportedDisplayForms`; each form
//!   records the module that made it, which is what [`get_display_forms`]
//!   orders them by.  The order upstream gives the forms of two imported
//!   modules neither of which defines the head (`stImportedDisplayForms`,
//!   the order the interfaces were merged in) is not reproduced: where it
//!   would decide the printed term, the printer refuses.
//! * An image carries a form as the importer sees it, already closed
//!   (`TCState::module_display_forms`): `tryGetOpen` there keeps only the
//!   substitution from checkpoint 0.
//! * A module application whose copies this port cannot unfold the way
//!   `reduceDefCopy` does (a projection, see [`add_display_forms`]) keeps
//!   the old answer: its source module is recorded in `display_origins`,
//!   and a name from it refuses to print.

use crate::monad::base::{Tc, TCM};
use crate::monad::state::{Defn, LocalDisplayForm};
use crate::syntax_internal::{Elim, QNameId, Term, TermId, Tier};

/// The bound on [`add_display_forms`]' chain of copies.
const MAX_UNFOLDINGS: usize = 64;
/// The bound on [`match_term`]'s recursion.
const MAX_DEPTH: u32 = 200;

/// One unfolding of `addDisplayForms`: `top = λ xs → head es`, viewed
/// (`view = second unSpine . lamView`).
struct Unfolding {
    /// The `ArgInfo`s of `xs`, outermost first.
    xs: Vec<crate::syntax_internal::ArgInfoId>,
    head: QNameId,
    /// `es`, all `Apply`, in the context extended by `xs`.
    es: Vec<(crate::syntax_internal::ArgInfoId, TermId)>,
}

/// `unfoldOnce` (`Monad/Signature.hs:416`): `reduceDefCopy` on the head of
/// `v`, the lambdas put back, and the result viewed again.
///
/// `Ok(None)` is upstream's `NoReduction`, or a result whose head is
/// neither a definition nor a constructor (`headSymbol = Nothing`): the
/// chain of unfoldings ends.  `Err(())` is a shape this port does not take
/// apart (a copy whose clause has a pattern that is no variable, a body
/// with a projection elimination, which upstream `unSpine`s); the caller
/// then makes no form at all.
fn unfold_once(tc: &mut Tc<'_>, v: &Unfolding) -> TCM<Result<Option<Unfolding>, ()>> {
    let Some(d) = tc.st.def_id(v.head).and_then(|i| tc.st.definition(i)).cloned() else {
        return Ok(Err(()));
    };
    // `_ | not $ defCopy info -> return $ NoReduction ()`.
    if !d.copy {
        return Ok(Ok(None));
    }
    let cl = match &d.the_def {
        // `Constructor{conSrcCon = c} -> YesReduction (Con c ConOSystem es)`.
        Defn::Constructor(cd) => {
            return Ok(Ok(Some(Unfolding {
                xs: v.xs.clone(),
                head: tc.st.terms.con_head(cd.src_con).name,
                es: v.es.clone(),
            })));
        }
        // `reduceDef_`: `defClauses info`, which for a data or record type
        // is its `dataClause`/`recClause`.
        Defn::Function(fd) => {
            // `if defNonterminating info then return $ NoReduction ()`.
            if fd.terminates == Some(false) {
                return Ok(Ok(None));
            }
            match &fd.clauses[..] {
                [] => return Ok(Ok(None)),
                [cl] => cl.clone(),
                _ => return Ok(Err(())),
            }
        }
        Defn::Datatype(dd) => match &dd.clause {
            Some(cl) => cl.clone(),
            None => return Ok(Ok(None)),
        },
        Defn::Record(rd) => match &rd.clause {
            Some(cl) => cl.clone(),
            None => return Ok(Ok(None)),
        },
        _ => return Ok(Ok(None)),
    };
    // A copy's clause is `abstract tel` of a clause with no patterns
    // (`copyDef`, then `addConstant`): variables only, one per entry of
    // its telescope.
    let m = cl.named_pats.len();
    let mut pat_index: Vec<u32> = Vec::with_capacity(m);
    let mut pat_info: Vec<crate::syntax_internal::ArgInfoId> = Vec::with_capacity(m);
    for p in cl.named_pats.iter() {
        match &p.thing.thing {
            crate::syntax_internal::Pattern::VarP(_, x) => {
                pat_index.push(x.index);
                pat_info.push(tc.st.terms.intern_arg_info(p.info.clone()));
            }
            _ => return Ok(Err(())),
        }
    }
    // `nvars = size $ clauseTel cl`, which can exceed the number of
    // patterns: `makeProjection`'s `dropArgs` drops a projection-like
    // copy's parameter patterns and leaves the telescope intact
    // (`DropArgs.hs:40`).
    let nvars = cl.tel.len();
    if nvars < m || pat_index.iter().any(|i| *i as usize >= nvars) {
        return Ok(Err(()));
    }
    let Some(body) = cl.body else { return Ok(Err(())) };
    // `etaArgs ps es`: "appDefE_ cannot handle underapplied functions, so
    // we eta-expand here"; one variable per pattern the arguments do not
    // reach.
    let k = m.saturating_sub(v.es.len()) as u32;
    let mut xs = v.xs.clone();
    xs.extend(pat_info.iter().skip(v.es.len()).copied());
    // `newes = raise n es ++ [ var i | i <- downFrom n ]`.
    let mut es: Vec<(crate::syntax_internal::ArgInfoId, TermId)> = Vec::with_capacity(v.es.len() + k as usize);
    for (i, u) in &v.es {
        es.push((*i, crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, k, *u)));
    }
    for (j, info) in pat_info.iter().enumerate().skip(v.es.len()) {
        let i = (m - 1 - j) as u32;
        es.push((*info, tc.st.terms.var(Tier::Scratch, i, &[])));
    }
    // `appDefE_` on the one clause: the body under the matched patterns,
    // applied to what is left.
    //
    // `buildSubstitution impossible nvars vs` (`Reduce.hs:1049`): a
    // variable of the telescope no pattern binds is `__IMPOSSIBLE__`, an
    // error only if the body mentions it, so such a body is not taken apart
    // (`makeProjection`'s `nonOccur` keeps the dropped parameters out of a
    // projection-like copy's body).
    let mut us: Vec<Option<TermId>> = vec![None; nvars];
    for (j, i) in pat_index.iter().enumerate() {
        if us[*i as usize].is_some() {
            return Ok(Err(()));
        }
        us[*i as usize] = Some(es[j].1);
    }
    let unbound: Vec<u32> = (0..nvars as u32).filter(|i| us[*i as usize].is_none()).collect();
    if !unbound.is_empty()
        && crate::free::any_free_var(&mut tc.st.terms, |x| unbound.contains(&x), &body)
    {
        return Ok(Err(()));
    }
    let filler = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let us: Vec<TermId> = us.into_iter().map(|u| u.unwrap_or(filler)).collect();
    let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
    let mut t = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, body);
    let rest: Vec<Elim> = es[m..].iter().map(|(i, u)| Elim::Apply(*i, *u)).collect();
    t = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, t, &rest);
    // `lamView`.
    for _ in 0..MAX_UNFOLDINGS {
        match tc.st.terms.view(t) {
            Term::Lam(info, abs) => {
                xs.push(info);
                t = match abs.kind {
                    crate::syntax_internal::AbsKind::Abs => abs.body,
                    crate::syntax_internal::AbsKind::NoAbs => {
                        crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, abs.body)
                    }
                };
            }
            _ => break,
        }
    }
    let t = tc.st.terms.force(t);
    let view = tc.st.terms.view(t);
    let spine: Vec<Elim> = match view {
        Term::Var(..) | Term::Def(..) | Term::Con(..) => tc.st.terms.spine(t).to_vec(),
        _ => return Ok(Ok(None)),
    };
    // `unSpine = unSpine' (const True)` (`Syntax/Internal.hs:1335`): every
    // projection of the spine becomes a head, applied to what precedes it.
    #[derive(Clone, Copy)]
    enum H {
        Var(u32),
        Def(QNameId),
    }
    let mut h = match view {
        Term::Var(i, _) => H::Var(i),
        Term::Def(f, _) => H::Def(f),
        Term::Con(..) => H::Def(QNameId(0)),
        _ => return Ok(Ok(None)),
    };
    let mut res: Vec<Elim> = Vec::new();
    let mut saw_proj = false;
    for e in spine.iter().copied() {
        match e {
            Elim::Proj(_, f) => {
                let inner = match h {
                    H::Var(i) => tc.st.terms.var(Tier::Scratch, i, &res),
                    H::Def(g) => tc.st.terms.def(Tier::Scratch, g, &res),
                };
                // A constructor's spine holds no projection.
                if matches!(view, Term::Con(..)) {
                    return Ok(Err(()));
                }
                let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                res = vec![Elim::Apply(info, inner)];
                h = H::Def(f);
                saw_proj = true;
            }
            e => res.push(e),
        }
    }
    let (head, rest): (QNameId, Vec<Elim>) = match (h, view) {
        (H::Def(f), _) if saw_proj => (f, res),
        (_, Term::Def(f, _)) => (f, res),
        (_, Term::Con(c, _, _)) => (tc.st.terms.con_head(c).name, res),
        // `headSymbol = Nothing`.
        _ => return Ok(Ok(None)),
    };
    let mut out = Vec::new();
    for e in rest {
        match e {
            Elim::Apply(i, u) => out.push((i, u)),
            _ => return Ok(Err(())),
        }
    }
    Ok(Ok(Some(Unfolding { xs, head, es: out })))
}

/// `addDisplayForms y` (`Monad/Signature.hs:370`), for a copy `y` a module
/// application without parameters of its own just made: one form per copy
/// `y` unfolds to, `h es ↦ y xs`, made `Open` at the current checkpoint.
/// `false` when this port cannot make the forms upstream would (the caller
/// then keeps refusing names of the application's source module).
pub fn add_display_forms(tc: &mut Tc<'_>, y: QNameId) -> TCM<bool> {
    let Some(def) = tc.st.def_id(y).and_then(|d| tc.st.definition(d)).cloned() else {
        return Ok(false);
    };
    if let Defn::Function(f) = &def.the_def {
        // `npars <- subtract (projectionArgs def) <$> getContextSize`, and
        // a projection's unfoldings are `unSpine`d.
        if let Some(p) = f.projection.as_deref().filter(|p| p.orig.is_some()) {
            // A copy that stays a projection: the module application's last
            // argument is the record value and it is `var 0`
            // (`copyDef`'s `isVar0`, `Monad/Signature.hs:745`; all of the
            // record module's telescope is applied, `ptel` being empty).
            // Upstream's clause for it is abstracted over that variable
            // alone, with body `projDropParsApply p ProjSystem rel ts'`, so
            // its one unfolding is `λ r → projOrig r` (`unSpine`d): `n = 1`,
            // and `npars = size cxt - projectionArgs def = 1`, because the
            // copy's `projIndex` is the size of the context.  This port's
            // clause for the copy has another shape (see `copy_def_`), so
            // the form is made directly: `projOrig @0 ↦ y @0`, binding
            // nothing.
            //
            // A copy that stays a projection because the application left
            // `k >= 1` of the record module's telescope unapplied (a record
            // module copied along with the module around it) has
            // `projIndex = k + size cxt`, and its clause is not abstracted
            // at all (`Abstract Defn`, Substitute.hs: `if projIndex p > 0
            // then d'`): the unfolding is the same `λ r → projOrig r`, and
            // `npars = size cxt - (projIndex - 1) = 1 - k`, so the form is
            // `Display k [@0] (y @0)`.  For `k > 1` it binds variables its
            // pattern does not mention and never matches (#5294), as
            // upstream's.
            let Some(orig) = p.orig else { return crate::monad::base::impossible() };
            let cxt = tc.env.context.len();
            if p.index < cxt {
                return Ok(false);
            }
            let k = (p.index - cxt) as i64;
            let info = if k == 0 {
                let Some(e) = tc.env.context.lookup(0) else { return Ok(false) };
                tc.st.terms.dom(e.dom).info
            } else {
                tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info())
            };
            let r = tc.st.terms.var(Tier::Persistent, 0, &[]);
            let rhs = tc.st.terms.def(Tier::Persistent, y, &[Elim::Apply(info, r)]);
            if is_recursive(tc, orig, rhs) {
                return Ok(false);
            }
            let cp = tc.env.current_checkpoint;
            tc.st.add_app_display_form(orig, crate::monad::state::OpenDisplayForm { cp, n: k, pats: vec![r], rhs });
            return Ok(true);
        }
    }
    // `npars <- subtract (projectionArgs def) <$> getContextSize`, with
    // `projectionArgs = maybe 0 (max 0 . pred . projIndex) .
    // isRelevantProjection_` (`Monad/Signature.hs:1667`): for a relevant
    // projection-like copy (`copyDef`'s `makeProjection y`), whose
    // applications are stored without the parameters its clause dropped.
    let proj_args = match &def.the_def {
        Defn::Function(f) => match f.projection.as_deref() {
            Some(p) if !agda_syntax::common::is_irrelevant(&def.modality) => {
                (p.index as i64 - 1).max(0)
            }
            _ => 0,
        },
        _ => 0,
    };
    let npars = tc.env.context.len() as i64 - proj_args;
    if npars < 0 {
        return Ok(false);
    }
    // `v = Con h{ conName = x } ConOSystem []` or `Def x []`.
    let top_con = match &def.the_def {
        Defn::Constructor(cd) => {
            let mut h = tc.st.terms.con_head(cd.src_con).clone();
            h.name = y;
            Some(tc.st.terms.intern_con_head(h))
        }
        _ => None,
    };
    // `unfoldings y v`: repeatedly `reduceDefCopy`, until a non-copy.
    let mut forms: Vec<Unfolding> = Vec::new();
    let mut v = Unfolding { xs: Vec::new(), head: y, es: Vec::new() };
    for _ in 0..MAX_UNFOLDINGS {
        let v2 = match unfold_once(tc, &v)? {
            Ok(Some(v2)) => v2,
            Ok(None) => break,
            Err(()) => return Ok(false),
        };
        // "This should never happen".
        if v2.head == v.head {
            return Ok(false);
        }
        let Some(d2) = tc.st.def_id(v2.head).and_then(|i| tc.st.definition(i)) else {
            return Ok(false);
        };
        let again = d2.copy;
        forms.push(Unfolding { xs: v2.xs.clone(), head: v2.head, es: v2.es.clone() });
        if !again {
            break;
        }
        v = v2;
    }
    // `displayForm npars v top`: `Display (n - npars) es $ DTerm $ top
    // `apply` args`, `args = [ var i | i <- downFrom n ]`.  The first
    // `npars` of the `n` lambdas are the module parameters, matched
    // literally: the form lives in the current context.
    let cp = tc.env.current_checkpoint;
    let mut made: Vec<(QNameId, crate::monad::state::OpenDisplayForm)> = Vec::new();
    for u in forms {
        let n = u.xs.len() as u32;
        let args: Vec<Elim> = u
            .xs
            .iter()
            .enumerate()
            .map(|(j, info)| Elim::Apply(*info, tc.st.terms.var(Tier::Scratch, n - 1 - j as u32, &[])))
            .collect();
        let rhs = match top_con {
            Some(h) => tc.st.terms.con(Tier::Scratch, h, agda_syntax::common::ConOrigin::ConOSystem, &args),
            None => tc.st.terms.def(Tier::Scratch, y, &args),
        };
        // The forms outlive this declaration's scratch tier.
        let rhs = tc.st.terms.promote(rhs).get();
        let pats: Vec<TermId> = u.es.iter().map(|(_, p)| tc.st.terms.promote(*p).get()).collect();
        // `addDisplayForm`'s recursion check, before any is added (the
        // forms of one application all have the fresh copy `y` as
        // right-hand side, so adding one cannot make another recursive).
        if is_recursive(tc, u.head, rhs) {
            return Ok(false);
        }
        made.push((
            u.head,
            crate::monad::state::OpenDisplayForm { cp, n: n as i64 - npars, pats, rhs },
        ));
    }
    for (h, df) in made {
        // `reportSDoc "tc.display.section" 20`.
        if std::env::var_os("RAGDA_DF_DEBUG").is_some() {
            eprintln!(
                "addDisplayForms: {} --> {} (n = {}, {} pattern(s))",
                tc.st.terms.qname(h),
                tc.st.terms.qname(y),
                df.n,
                df.pats.len()
            );
        }
        tc.st.add_app_display_form(h, df);
    }
    Ok(true)
}

/// One form of [`get_display_forms`], opened in the printing context.
pub struct DisplayCandidate {
    pub form: LocalDisplayForm,
    /// Made by `addDisplayForms` for a module application.
    pub app: bool,
    /// Its place in `getDisplayForms`' order, see [`get_display_forms`].
    pub rank: DisplayRank,
    /// The module that made it.
    pub origin: agda_syntax::top_level_module_name::ModuleNameHash,
}

/// Where a form stands in `getDisplayForms q` (`Monad/Signature.hs:859`):
///
/// ```haskell
/// ds  <- either (const []) defDisplay <$> getConstInfo' q
/// ds1 <- List1.toList' . HMap.lookup q <$> useR stImportsDisplayForms
/// ds2 <- List1.toList' . HMap.lookup q <$> useR stImportedDisplayForms
/// ifM (isLocal q) (return $ ds ++ ds1 ++ ds2)
///                 (return $ ds1 ++ ds ++ ds2)
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum DisplayRank {
    /// Made by the module being checked: `defDisplay` of a local `q`, or
    /// `stImportsDisplayForms` of an imported one; newest first.
    Current,
    /// Made by `q`'s own module: its `defDisplay`; newest first.
    Home,
    /// Made by any other imported module: `stImportedDisplayForms`, in the
    /// order the interfaces were merged (`HMap.unionWith (<>)`), which this
    /// port does not reproduce.  Within one module, newest first.
    Imported,
}

/// `getDisplayForms x`, each form opened at checkpoint `current` under
/// `under` further binders (`tryGetOpen liftLocalDisplayForm`; one that
/// cannot be opened is dropped, as `displayForm` drops it), in
/// `getDisplayForms`' order: by [`DisplayRank`], then newest first, the
/// [`DisplayRank::Imported`] ones grouped by module.
pub fn get_display_forms(
    tc: &mut Tc<'_>,
    x: QNameId,
    current: crate::monad::context::CheckpointId,
    under: u32,
) -> Vec<DisplayCandidate> {
    let Some(stored) = tc.st.pragma_display.forms.get(&x).cloned() else {
        return Vec::new();
    };
    let here = tc.st.display_form_origin();
    let home = tc.st.terms.qname(x).name.id.1;
    let is = |o: agda_syntax::top_level_module_name::ModuleNameHash,
              m: agda_syntax::top_level_module_name::ModuleNameHash| {
        o == m || crate::monad::state::tc_name_space_for(o) == m
    };
    // The modules of the `Imported` rank, in the order their first form
    // arrived (an approximation of the merge order; see the caller).
    let mut groups: Vec<agda_syntax::top_level_module_name::ModuleNameHash> = Vec::new();
    let mut keyed: Vec<(DisplayRank, usize, std::cmp::Reverse<u64>, crate::monad::state::StoredDisplayForm)> =
        Vec::with_capacity(stored.len());
    for df in stored {
        let rank = if df.origin == here {
            DisplayRank::Current
        } else if is(df.origin, home) {
            DisplayRank::Home
        } else {
            DisplayRank::Imported
        };
        let g = if rank == DisplayRank::Imported {
            match groups.iter().position(|o| *o == df.origin) {
                Some(i) => i,
                None => {
                    groups.push(df.origin);
                    groups.len() - 1
                }
            }
        } else {
            0
        };
        keyed.push((rank, g, std::cmp::Reverse(df.seq), df));
    }
    keyed.sort_by(|a, b| (a.0, a.1, a.2).cmp(&(b.0, b.1, b.2)));
    let mut out = Vec::with_capacity(keyed.len());
    for (rank, _, _, df) in keyed {
        let form = match &df.form {
            crate::monad::state::StoredForm::Closed(c) => c.clone(),
            crate::monad::state::StoredForm::Open(o) => match open_display_form(tc, o, current, under) {
                Some(c) => c,
                None => continue,
            },
        };
        out.push(DisplayCandidate { form, app: df.app, rank, origin: df.origin });
    }
    out
}

/// `hasDisplayForms x`.
#[must_use]
pub fn has_display_forms(tc: &Tc<'_>, x: QNameId) -> bool {
    tc.st.pragma_display.forms.get(&x).is_some_and(|v| !v.is_empty())
}

/// `tryGetOpen liftLocalDisplayForm` (`Monad/Open.hs:58`,
/// `DisplayForm.hs:43`) for a form of a module application, read at
/// checkpoint `current` under `under` further binders: the form in that
/// context, or `None` when it cannot be opened there.
pub fn open_display_form(
    tc: &mut Tc<'_>,
    df: &crate::monad::state::OpenDisplayForm,
    current: crate::monad::context::CheckpointId,
    under: u32,
) -> Option<LocalDisplayForm> {
    // `(`applySubst` x) <$> viewTC (eCheckpoints . key cp)`.
    let (n, rho) = match tc.st.checkpoints.substitution_from(&mut tc.st.terms, Tier::Scratch, df.cp, current) {
        Some(rho) => (df.n, rho),
        None => {
            // "Checkpoint no longer in scope": pull the form to the most
            // recent common checkpoint, which `liftLocalDisplayForm` does
            // for a pure extension of it only, "by turning matches on free
            // variables into pattern variables".
            let parent = tc.st.checkpoints.common_ancestor(df.cp, current);
            let k = tc.st.checkpoints.pure_extension(&tc.st.terms, parent, df.cp)?;
            let rho = tc.st.checkpoints.substitution_from(&mut tc.st.terms, Tier::Scratch, parent, current)?;
            (df.n + k as i64, rho)
        }
    };
    // A constructor's copy has no lambdas to count the module parameters
    // against (`n - npars < 0`); its form is closed and binds nothing.
    let n = if n < 0 {
        if !df.pats.is_empty() {
            return None;
        }
        return Some(LocalDisplayForm { n: 0, pats: Vec::new(), rhs: df.rhs });
    } else {
        n as u32
    };
    let rho = if under > 0 {
        let r = crate::substitute::raise_s(&mut tc.st.terms, under);
        crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, r, rho)
    } else {
        rho
    };
    // `applySubst rho (Display n ps v) = Display n (liftS n rho ps) (liftS n rho v)`.
    let rho = crate::substitute::lift_s(&mut tc.st.terms, n, rho);
    let pats = df
        .pats
        .iter()
        .map(|p| crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, *p))
        .collect();
    let rhs = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, df.rhs);
    Some(LocalDisplayForm { n, pats, rhs })
}

/// `matchDisplayForm d es`: the instantiated right-hand side and the
/// left-over eliminations (upstream's `DTerm' v es1`), or `None`.
pub fn match_display_form(
    tc: &mut Tc<'_>,
    df: &LocalDisplayForm,
    es: &[Elim],
) -> TCM<Option<(TermId, Vec<Elim>)>> {
    if df.pats.len() > es.len() {
        return Ok(None);
    }
    let (es0, es1) = es.split_at(df.pats.len());
    let mut sol: Vec<Option<TermId>> = vec![None; df.n as usize];
    for (p, e) in df.pats.iter().zip(es0.iter()) {
        let Elim::Apply(_, v) = *e else { return Ok(None) };
        // `match (Window 0 n) ps (raise n es0)`.
        let v = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, df.n, v);
        if !match_term(tc, df.n, 0, *p, v, &mut sol, 0)? {
            return Ok(None);
        }
    }
    // "#5294: Fail if we don't have bindings for all variables."
    let mut us = Vec::with_capacity(sol.len());
    for u in &sol {
        let Some(u) = u else { return Ok(None) };
        // The matched terms do not mention the pattern variables:
        // `strengthenS __IMPOSSIBLE__ n`.
        if (0..df.n).any(|i| crate::free::free_in(&mut tc.st.terms, i, u)) {
            return Ok(None);
        }
        let rho = crate::substitute::strengthen_s(&mut tc.st.terms, df.n, crate::substitute::id_s());
        us.push(crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, *u));
    }
    // `parallelS us` on the right-hand side, then `applyE es1`.
    let rhs = if us.is_empty() {
        df.rhs
    } else {
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, df.rhs)
    };
    // `DTerm' v es `applyE` es1 = DTerm' v (es ++ es1)`: the left-over
    // eliminations stay beside the term.  A display form need not be well
    // typed (`{-# DISPLAY c m = m #-}`, `test/Fail/Issue6476`: `c 0 0`
    // displays as `0 0`), so they cannot be applied to it.
    Ok(Some((rhs, es1.to_vec())))
}

/// `instance Match Term`, with window `[lo, lo + n)`.
fn match_term(
    tc: &mut Tc<'_>,
    n: u32,
    lo: u32,
    p: TermId,
    v: TermId,
    sol: &mut [Option<TermId>],
    depth: u32,
) -> TCM<bool> {
    if depth > MAX_DEPTH {
        return Ok(false);
    }
    let v = crate::reduce::instantiate(tc, v)?;
    // `case (unSpine p, unSpine v) of`: a projection applied postfix
    // (`P' .snd`) matches the prefix application a module application's
    // display form was made with (`snd P'`), and the other way round.
    let p = crate::reflection::quote::un_spine(tc, p);
    let v = crate::reflection::quote::un_spine(tc, v);
    match tc.st.terms.view(p) {
        Term::Var(i, es) if i >= lo && i < lo + n => {
            if es.len != 0 {
                // "Higher-order pattern, fail for now."
                return Ok(false);
            }
            if lo != 0 {
                // A match under a lambda would need the solution
                // strengthened past it; not attempted.
                return Ok(false);
            }
            let k = (i - lo) as usize;
            if sol[k].is_some() {
                // "Non-linear pattern, fail for now."
                return Ok(false);
            }
            sol[k] = Some(v);
            Ok(true)
        }
        _ => {
            let pt = tc.st.terms.view(p);
            let vt = tc.st.terms.view(v);
            let ok_heads = match (pt, vt) {
                (Term::Var(i, _), Term::Var(j, _)) => i == j,
                (Term::Def(c, _), Term::Def(d, _)) => c == d,
                (Term::Con(c, _, _), Term::Con(d, _, _)) => {
                    tc.st.terms.con_head(c).name == tc.st.terms.con_head(d).name
                }
                _ => {
                    // `(p, v) | p == v -> return mempty`.
                    return crate::conversion::syn_eq::syntactic_equal(tc, p, v);
                }
            };
            if !ok_heads {
                return Ok(false);
            }
            let ps: Vec<Elim> = tc.st.terms.spine(p).to_vec();
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            if ps.len() != vs.len() {
                return Ok(false);
            }
            for (a, b) in ps.iter().zip(vs.iter()) {
                match (*a, *b) {
                    (Elim::Apply(_, x), Elim::Apply(_, y)) => {
                        if !match_term(tc, n, lo, x, y, sol, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    (Elim::Proj(_, f), Elim::Proj(_, g)) if f == g => {}
                    _ => return Ok(false),
                }
            }
            Ok(true)
        }
    }
}

/// `addDisplayForm`'s guard: `x ∈ chaseDisplayForms df ∅` is upstream's
/// `InvalidDisplayForm x "it is recursive"` warning, and the form is not
/// added.  `true` also when a right-hand side holds a term shape this walker
/// does not look into (only `Def`/`Con`/`Var`/`Lit` applications are made
/// here), so the caller refuses rather than install a form upstream may not.
fn is_recursive(tc: &Tc<'_>, x: QNameId, rhs: TermId) -> bool {
    // `namesIn'` of a display term, as far as the shapes made here go.
    fn names(tc: &Tc<'_>, t: TermId, out: &mut Vec<QNameId>, depth: u32) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        match tc.st.terms.term(t) {
            Term::Def(h, _) => out.push(h),
            Term::Con(c, _, _) => out.push(tc.st.terms.con_head(c).name),
            Term::Var(..) => {}
            Term::Lit(_) => return true,
            _ => return false,
        }
        for e in tc.st.terms.spine(t) {
            match *e {
                Elim::Apply(_, u) => {
                    if !names(tc, u, out, depth + 1) {
                        return false;
                    }
                }
                Elim::Proj(_, f) => out.push(f),
                _ => return false,
            }
        }
        true
    }
    // `getDisplayForms q`: every form of `q`, in any order.
    let mut used: rustc_hash::FxHashSet<QNameId> = Default::default();
    let mut todo = Vec::new();
    if !names(tc, rhs, &mut todo, 0) {
        return true;
    }
    while let Some(q) = todo.pop() {
        if !used.insert(q) {
            continue;
        }
        let forms = tc.st.pragma_display.forms.get(&q).map(Vec::as_slice).unwrap_or(&[]);
        for rhs in forms.iter().map(|df| df.form.rhs()) {
            if !names(tc, rhs, &mut todo, 0) {
                return true;
            }
        }
    }
    used.contains(&x)
}

/* -------------------------------------------------------------------------- */
/* checkDisplayPragma                                                         */
/* -------------------------------------------------------------------------- */

/// A left-hand side under construction: pattern variables are numbered by
/// *level* (left to right) until `renumberElims` knows how many there are.
enum PT {
    Var(u32),
    Con(crate::syntax_internal::ConHeadId, Vec<(agda_syntax::common::Hiding, PT)>),
    Def(QNameId, Vec<(agda_syntax::common::Hiding, PT)>),
    Lit(crate::syntax_internal::LitId),
}

type Levels = Vec<Option<agda_syntax::abstract_syntax::name::NameId>>;

/// `checkDisplayPragma f ps e` (`Rules/Display.hs`): install the display form
/// `f ps ↦ e` ([`crate::monad::state::PragmaDisplayForms`]).  `false` where
/// upstream would warn `InvalidDisplayForm` and add nothing, and where this
/// port cannot build the form (an irrelevant projection, a name in a parameterised
/// module); the caller counts it, and a printer then refuses.
pub fn check_display_pragma(
    tc: &mut Tc<'_>,
    d: &agda_syntax::abstract_syntax::DisplayPragma,
) -> TCM<bool> {
    let f = tc.st.terms.intern_qname(d.name.clone());
    let mut levels: Levels = Vec::new();
    // `inTopContext $ pappToTerm f id ps`.
    let Some(args) = papp_to_terms(tc, f, &d.pats, &mut levels, 0)? else {
        return Ok(false);
    };
    let n = levels.len() as u32;
    let mut pats = Vec::with_capacity(args.len());
    for (_, pt) in &args {
        pats.push(emit(tc, n, pt));
    }
    // `Display n lhs . DTerm <$> exprToTerm e`, with the pattern variables
    // in context (the first one outermost).
    let mut used = Vec::new();
    let Some(rhs) = expr_to_term(tc, n, &levels, &d.expr, &mut used, 0)? else {
        return Ok(false);
    };
    // The scope checker's `UnusedVariablesInDisplayForm` (issue #7533): a
    // named pattern variable the right-hand side does not use is a warning
    // the goal buffer would show, which this port does not compute there.
    // (`exprToTerm` accepts no binder, so `allUsedNames` of a right-hand
    // side it accepts is exactly the variables it met.)
    if levels.iter().flatten().any(|x| !used.contains(x)) {
        return Ok(false);
    }
    let pats: Vec<TermId> = pats.into_iter().map(|p| tc.st.terms.promote(p).get()).collect();
    let rhs = tc.st.terms.promote(rhs).get();
    if is_recursive(tc, f, rhs) {
        return Ok(false);
    }
    // `addDisplayForm f df`, in the signature's table whatever kind of run
    // this is: the module's interface carries the form to its importers.
    tc.st.add_pragma_display_form(f, LocalDisplayForm { n, pats, rhs });
    Ok(true)
}

/// `pappToTerm x f ps`: `x`'s telescope past `droppedPars`, matched against
/// `ps` (`patternsToTerms`).
fn papp_to_terms(
    tc: &mut Tc<'_>,
    x: QNameId,
    ps: &[agda_syntax::common::NamedArg<agda_syntax::abstract_syntax::Pattern>],
    levels: &mut Levels,
    depth: u32,
) -> TCM<Option<Vec<(agda_syntax::common::Hiding, PT)>>> {
    use agda_syntax::common::{not_visible, same_hiding, visible};
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    let Some(def) = tc.st.def_id(x).and_then(|i| tc.st.definition(i)).cloned() else {
        return Ok(None);
    };
    let mname = tc.st.terms.qname(x).module_name.clone();
    let mid = tc.st.side.intern_module(mname);
    let pars = match &def.the_def {
        Defn::Constructor(cd) => cd.n_pars as usize,
        // `projectionArgs def` of a relevant projection(-like) function: the
        // parameters an application of it does not store.  An irrelevant
        // one keeps them, and they may be the module's (refused below).
        Defn::Function(fd) if fd.projection.is_some() => {
            if crate::projection_like::is_relevant_projection_(&def).is_none() {
                return Ok(None);
            }
            crate::projection_like::projection_args(&def) as usize
        }
        _ => {
            // A name in a parameterised module would need its parameters
            // (which `inTopContext` leaves out) matched too.
            if tc.st.section_size(mid) > 0 {
                return Ok(None);
            }
            0
        }
    };
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, def.ty.get());
    let doms: Vec<(agda_syntax::common::Hiding, agda_utils::Symbol)> = tel
        .entries
        .iter()
        .skip(pars)
        .map(|e| {
            let info = tc.st.terms.dom(e.dom).info;
            (tc.st.terms.arg_info(info).hiding, e.name)
        })
        .collect();
    let mut out = Vec::new();
    let mut ti = 0usize;
    let mut pi = 0usize;
    loop {
        if ti >= doms.len() {
            // `patternsToTerms0`: the patterns past the telescope.
            for p in &ps[pi..] {
                let Some(t) = pattern_to_term(tc, &p.thing.thing, levels, depth + 1)? else {
                    return Ok(None);
                };
                out.push((p.info.hiding, t));
            }
            return Ok(Some(out));
        }
        let (h, name) = doms[ti];
        // `shouldInsertArg`: `[] -> notVisible a`; `p : _ -> not
        // (fittingNamedArg p a)`.
        let insert = match ps.get(pi) {
            None => not_visible(&h),
            Some(p) => {
                let fits = same_hiding(&p.info.hiding, &h)
                    && (visible(&p.info.hiding)
                        || p.thing.name.as_ref().is_none_or(|nn| nn.thing.thing == name));
                !fits
            }
        };
        if insert {
            // `bindWild`.
            levels.push(None);
            out.push((h, PT::Var(levels.len() as u32 - 1)));
            ti += 1;
            continue;
        }
        let Some(p) = ps.get(pi) else {
            return Ok(Some(out));
        };
        let Some(t) = pattern_to_term(tc, &p.thing.thing, levels, depth + 1)? else {
            return Ok(None);
        };
        out.push((p.info.hiding, t));
        ti += 1;
        pi += 1;
    }
}

/// `patternToTerm`.
fn pattern_to_term(
    tc: &mut Tc<'_>,
    p: &agda_syntax::abstract_syntax::Pattern,
    levels: &mut Levels,
    depth: u32,
) -> TCM<Option<PT>> {
    use agda_syntax::abstract_syntax::Pattern as AP;
    Ok(match p {
        AP::VarP(x) => {
            levels.push(Some(x.0.id));
            Some(PT::Var(levels.len() as u32 - 1))
        }
        AP::WildP(_) => {
            levels.push(None);
            Some(PT::Var(levels.len() as u32 - 1))
        }
        AP::ConP(cp) => {
            let cq = tc.st.terms.intern_qname(cp.name.head_amb_q().clone());
            if cp.name.len() != 1 {
                return Ok(None);
            }
            let Some(h) = tc.st.terms.lookup_con_head(cq) else { return Ok(None) };
            let Some(args) = papp_to_terms(tc, cq, &cp.args, levels, depth + 1)? else {
                return Ok(None);
            };
            Some(PT::Con(h, args))
        }
        AP::DefP(dp) => {
            if dp.name.len() != 1 {
                return Ok(None);
            }
            let gq = tc.st.terms.intern_qname(dp.name.head_amb_q().clone());
            let Some(args) = papp_to_terms(tc, gq, &dp.args, levels, depth + 1)? else {
                return Ok(None);
            };
            Some(PT::Def(gq, args))
        }
        AP::LitP(l) => Some(PT::Lit(tc.st.terms.intern_literal(l.literal.clone()))),
        _ => None,
    })
}

/// `renumberElims (n - 1)`: level `k` is de Bruijn index `n - 1 - k`.
fn emit(tc: &mut Tc<'_>, n: u32, pt: &PT) -> TermId {
    fn arg(tc: &mut Tc<'_>, n: u32, h: agda_syntax::common::Hiding, t: &PT) -> Elim {
        let mut info = agda_syntax::common::default_arg_info();
        info.hiding = h;
        let i = tc.st.terms.intern_arg_info(info);
        let v = emit(tc, n, t);
        Elim::Apply(i, v)
    }
    match pt {
        PT::Var(k) => tc.st.terms.var(Tier::Scratch, n - 1 - k, &[]),
        PT::Lit(l) => tc.st.terms.lit(Tier::Scratch, *l),
        PT::Con(c, args) => {
            let es: Vec<Elim> = args.iter().map(|(h, t)| arg(tc, n, *h, t)).collect();
            tc.st.terms.con(Tier::Scratch, *c, agda_syntax::common::ConOrigin::ConOCon, &es)
        }
        PT::Def(g, args) => {
            let es: Vec<Elim> = args.iter().map(|(h, t)| arg(tc, n, *h, t)).collect();
            tc.st.terms.def(Tier::Scratch, *g, &es)
        }
    }
}

/// `exprToTerm`.
fn expr_to_term(
    tc: &mut Tc<'_>,
    n: u32,
    levels: &[Option<agda_syntax::abstract_syntax::name::NameId>],
    e: &agda_syntax::abstract_syntax::Expr,
    used: &mut Vec<agda_syntax::abstract_syntax::name::NameId>,
    depth: u32,
) -> TCM<Option<TermId>> {
    use agda_syntax::abstract_syntax::Expr as AE;
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    let mut e = e;
    while let AE::ScopedExpr(s) = e {
        e = &s.expr;
    }
    Ok(match e {
        AE::Var(x) => {
            used.push(x.id);
            levels
                .iter()
                .rposition(|l| *l == Some(x.id))
                .map(|k| tc.st.terms.var(Tier::Scratch, n - 1 - k as u32, &[]))
        }
        AE::Def_(dd) if dd.suffix == agda_syntax::abstract_syntax::Suffix::NoSuffix => {
            let q = tc.st.terms.intern_qname(dd.name.clone());
            Some(tc.st.terms.def(Tier::Scratch, q, &[]))
        }
        // "preserved by 'unScope', but only matters for highlighting".
        AE::Qualified(qe) => return expr_to_term(tc, n, levels, &qe.expr, used, depth + 1),
        AE::Highlighted(he) => return expr_to_term(tc, n, levels, &he.expr, used, depth + 1),
        // "only for printing so we don't have to worry too much here".
        AE::Proj(p) => {
            let q = tc.st.terms.intern_qname(p.name.head_amb_q().clone());
            Some(tc.st.terms.def(Tier::Scratch, q, &[]))
        }
        AE::PatternSyn(f) => {
            let q = tc.st.terms.intern_qname(f.head_amb_q().clone());
            Some(tc.st.terms.def(Tier::Scratch, q, &[]))
        }
        AE::Macro(f) => {
            let q = tc.st.terms.intern_qname((**f).clone());
            Some(tc.st.terms.def(Tier::Scratch, q, &[]))
        }
        AE::Con(cs) => {
            let q = tc.st.terms.intern_qname(cs.head_amb_q().clone());
            tc.st
                .terms
                .lookup_con_head(q)
                .map(|h| tc.st.terms.con(Tier::Scratch, h, agda_syntax::common::ConOrigin::ConOCon, &[]))
        }
        AE::Lit(l) => {
            let id = tc.st.terms.intern_literal(l.literal.clone());
            Some(tc.st.terms.lit(Tier::Scratch, id))
        }
        AE::App(ap) => {
            let Some(f) = expr_to_term(tc, n, levels, &ap.fun, used, depth + 1)? else { return Ok(None) };
            let Some(a) = expr_to_term(tc, n, levels, &ap.arg.thing.thing, used, depth + 1)? else {
                return Ok(None);
            };
            let mut info = agda_syntax::common::default_arg_info();
            info.hiding = ap.arg.info.hiding;
            let i = tc.st.terms.intern_arg_info(info);
            Some(crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &[Elim::Apply(i, a)]))
        }
        _ => None,
    })
}

/* -------------------------------------------------------------------------- */
/* withDisplayForm                                                            */
/* -------------------------------------------------------------------------- */

/// The `DisplayTerm`s `patsToElims` makes of a with-function's parent
/// patterns (`TypeChecking/With.hs`), with `rho` already applied to the
/// variables.
#[derive(Debug, Clone)]
pub enum DTerm {
    /// `DTerm (Var i [])`, `i` in the display form's own context
    /// (`Δ₁ ws Δ₂`).
    Var(u32),
    /// `DTerm wild`: a parent variable the with-function does not keep.
    Wild,
    /// `DTerm (Lit l)`.
    Lit(crate::syntax_internal::LitId),
    /// `DCon c ci vs`.
    Con(
        crate::syntax_internal::ConHeadId,
        agda_syntax::common::ConOrigin,
        Vec<(agda_syntax::common::ArgInfo, DTerm)>,
    ),
    /// `DDef q (map Apply vs)`.
    Def(QNameId, Vec<(agda_syntax::common::ArgInfo, DTerm)>),
    /// `DDot v`, with `v` (persistent) still in the parent's context Δ: its
    /// variables go through [`WithDisplay::ren`] when it is printed.
    Dot(TermId),
}

/// An elimination of [`DTerm`]s.
#[derive(Debug, Clone)]
pub enum DElim {
    Apply(agda_syntax::common::ArgInfo, DTerm),
    Proj(agda_syntax::common::ProjOrigin, QNameId),
}

/// `withDisplayForm f aux Δ₁ Δ₂ n qs perm lhsPerm`, made in the top context
/// (`top = 0`):
///
/// ```text
/// Display (n + |Δ₁| + |Δ₂|) [var (arity-1) .. var 0]
///         (DWithApp (DDef f (patsToElims qs)[rho]) [var (|Δ₂|+n-1) .. var |Δ₂|] [])
/// ```
///
/// together with what `withSub` is built from, for `Cmd_make_case`'s
/// `recheckAbstractClause` of a with-function clause.
#[derive(Debug, Clone)]
pub struct WithDisplay {
    /// The parent function `f`.
    pub parent: QNameId,
    /// `arity = n + size delta1 + size delta2`.
    pub arity: u32,
    /// `tqs`: the parent's eliminations.
    pub tqs: Vec<DElim>,
    /// `withArgs`, as indices in the form's context.
    pub with_args: Vec<u32>,
    /// `rho` on the parent's context Δ: the index in `Δ₁ ws Δ₂` of each
    /// parent variable, or `None` for `wild`.
    pub ren: Vec<Option<u32>>,
    /// `size delta2`, `countWithArgs as` and `perm'`, for `withSub`.
    pub n_delta2: u32,
    pub nwith: u32,
    pub perm_split: agda_utils::Permutation,
    /// The with-function's patterns for the parent's arguments are not
    /// upstream's (a user-written dotted variable became `_`; see
    /// [`with_display_form`]).  Its with-patterns are, so `Cmd_make_case`
    /// may still print a clause whose parent part an ellipsis hides.
    pub unfaithful: bool,
    /// The number of module parameters at the front of the parent's
    /// patterns (`npars`), which `Cmd_make_case` does not handle yet.
    pub npars: u32,
}

/// `withDisplayForm` (`TypeChecking/With.hs`).  `None` where a parent
/// pattern is outside what [`DTerm`] holds (a path pattern, a dot pattern
/// mentioning a variable the with-function drops); the with-function then
/// has no form, and `Cmd_make_case` in it refuses.
#[allow(clippy::too_many_arguments)]
pub fn with_display_form(
    tc: &mut Tc<'_>,
    parent: QNameId,
    n1: usize,
    n2: usize,
    n: usize,
    qs: &[agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>],
    perm: &agda_utils::Permutation,
    nwith: u32,
) -> TCM<Option<WithDisplay>> {
    use crate::syntax_internal::Pattern as P;
    // A dotted variable the user wrote (`DotP` with origin `PatOVar`, e.g.
    // a forced constructor argument): upstream's `stripWithClausePatterns`
    // keeps the user's variable there, while this port's with-function
    // clauses are built without origins and make it `_`.  The with-function's
    // patterns for the parent's arguments then differ from upstream's: see
    // [`WithDisplay::unfaithful`].
    fn dotted_user_var(tc: &Tc<'_>, p: &crate::syntax_internal::DeBruijnPattern, depth: u32) -> bool {
        use crate::syntax_internal::PatOrigin as O;
        if depth > MAX_DEPTH {
            return true;
        }
        match p {
            P::DotP(i, _) => matches!(tc.st.terms.pattern_info(*i).origin, O::PatOVar(_)),
            P::ConP(_, _, ps) | P::DefP(_, _, ps) => {
                ps.iter().any(|q| dotted_user_var(tc, &q.thing.thing, depth + 1))
            }
            _ => false,
        }
    }
    let unfaithful = qs.iter().any(|q| dotted_user_var(tc, &q.thing.thing, 0));
    // `perm@(Perm m _)`; `(ys0, ys1) = splitAt (size delta1) $ permute perm
    // $ downFrom m`; `ys = reverse (map Just ys0 ++ replicate n Nothing ++
    // map Just ys1)`.
    let m = perm.range();
    let down: Vec<usize> = (0..m).rev().collect();
    let picked = perm.permute(&down);
    if picked.len() < n1 {
        return Ok(None);
    }
    let (ys0, ys1) = picked.split_at(n1);
    let mut ys: Vec<Option<usize>> = ys0
        .iter()
        .map(|&y| Some(y))
        .chain(std::iter::repeat_n(None, n))
        .chain(ys1.iter().map(|&y| Some(y)))
        .collect();
    ys.reverse();
    // `rho = parallelS $ map term [0 .. m - 1]`, `term i = maybe wild var $
    // elemIndex (Just i) ys`.
    let ren: Vec<Option<u32>> = (0..m)
        .map(|i| ys.iter().position(|y| *y == Some(i)).map(|j| j as u32))
        .collect();
    let mut tqs = Vec::with_capacity(qs.len());
    for q in qs {
        let e = match &q.thing.thing {
            P::ProjP(o, d) => DElim::Proj(*o, *d),
            p => {
                let Some(t) = to_dterm(tc, &ren, p, 0)? else { return Ok(None) };
                DElim::Apply(q.info.clone(), t)
            }
        };
        tqs.push(e);
    }
    // `withArgs = map var $ take n $ downFrom $ size delta2 + n`.
    let with_args = (0..n).map(|j| (n2 + n - 1 - j) as u32).collect();
    Ok(Some(WithDisplay {
        parent,
        arity: (n + n1 + n2) as u32,
        tqs,
        with_args,
        ren,
        n_delta2: n2 as u32,
        nwith,
        perm_split: perm.clone(),
        unfaithful,
        npars: 0,
    }))
}

/// `toTerm`: by the pattern's origin.
fn to_dterm(
    tc: &mut Tc<'_>,
    ren: &[Option<u32>],
    p: &crate::syntax_internal::DeBruijnPattern,
    depth: u32,
) -> TCM<Option<DTerm>> {
    use crate::syntax_internal::{PatOrigin as O, Pattern as P};
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    let origin = match p {
        P::VarP(i, _) | P::DotP(i, _) | P::LitP(i, _) | P::IApplyP(i, ..) | P::DefP(i, ..) => {
            tc.st.terms.pattern_info(*i).origin.clone()
        }
        P::ConP(_, cpi, _) => tc.st.terms.pattern_info(cpi.info).origin.clone(),
        P::ProjP(..) => return Ok(None),
    };
    match origin {
        // `toVarOrDot`.
        O::PatOSplitArg(_) | O::PatOVar(_) | O::PatOWild => {
            let t = crate::rules::lhs::unify::pattern_to_term(tc, p)?;
            if let Term::Var(i, es) = tc.st.terms.view(t) {
                if es.len == 0 {
                    return Ok(var_d(ren, i));
                }
            }
            Ok(dot_d(tc, ren, t))
        }
        // `DDot $ patternToTerm p`.
        O::PatODot => {
            let t = crate::rules::lhs::unify::pattern_to_term(tc, p)?;
            Ok(dot_d(tc, ren, t))
        }
        // `toDisplayPattern`.
        o => Ok(match p {
            P::VarP(_, x) => var_d(ren, x.index),
            P::DotP(_, t) => dot_d(tc, ren, *t),
            P::LitP(_, l) => Some(DTerm::Lit(*l)),
            P::ConP(c, _, ps) => {
                // `fromConPatternInfo`.
                use agda_syntax::common::ConOrigin;
                let co = match o {
                    O::PatOSplit => ConOrigin::ConOSplit,
                    O::PatOCon | O::PatOLit => ConOrigin::ConOCon,
                    O::PatORec => ConOrigin::ConORec,
                    _ => ConOrigin::ConOSystem,
                };
                let Some(args) = to_dterms(tc, ren, ps, depth)? else { return Ok(None) };
                Some(DTerm::Con(*c, co, args))
            }
            P::DefP(_, q, ps) => {
                let Some(args) = to_dterms(tc, ren, ps, depth)? else { return Ok(None) };
                Some(DTerm::Def(*q, args))
            }
            P::IApplyP(..) | P::ProjP(..) => None,
        }),
    }
}

/// `toTerms`.
fn to_dterms(
    tc: &mut Tc<'_>,
    ren: &[Option<u32>],
    ps: &[agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>],
    depth: u32,
) -> TCM<Option<Vec<(agda_syntax::common::ArgInfo, DTerm)>>> {
    let mut out = Vec::with_capacity(ps.len());
    for q in ps {
        let Some(t) = to_dterm(tc, ren, &q.thing.thing, depth + 1)? else { return Ok(None) };
        out.push((q.info.clone(), t));
    }
    Ok(Some(out))
}

/// `DTerm (var i)` under `rho`.
fn var_d(ren: &[Option<u32>], i: u32) -> Option<DTerm> {
    match ren.get(i as usize) {
        Some(Some(j)) => Some(DTerm::Var(*j)),
        Some(None) => Some(DTerm::Wild),
        None => None,
    }
}

/// `DDot t` under `rho`, kept only when every variable of `t` survives
/// (a `wild` inside a dot pattern would print as a no-name definition).
fn dot_d(tc: &mut Tc<'_>, ren: &[Option<u32>], t: TermId) -> Option<DTerm> {
    let bad = crate::free::any_free_var(
        &mut tc.st.terms,
        |x| ren.get(x as usize).is_none_or(Option::is_none),
        &t,
    );
    if bad {
        return None;
    }
    Some(DTerm::Dot(tc.st.terms.promote(t).get()))
}
