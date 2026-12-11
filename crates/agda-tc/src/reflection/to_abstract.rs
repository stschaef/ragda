//! `Agda.Syntax.Translation.ReflectedToAbstract`: reflected syntax back to
//! abstract syntax, which the ordinary checker then checks.
//!
//! This is the *only* way a reflected term enters the signature or solves a
//! meta: every `unify`, `checkType`, `unquoteTC` and `defineFun` goes
//! `R.Term → A.Expr → checkExpr`, so the whole type checker — and, for
//! `defineFun`, coverage and termination — applies to it exactly as to
//! source text.
//!
//! `toAbstract_` (show all arguments) is the only entry point: upstream's
//! `toAbstractWithoutImplicit` is used for printing error parts, which this
//! port does not render.

use super::reflected::{RArg, RClause, RSort, RTerm};
use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::QNameId;
use agda_syntax::abstract_syntax::name::{MkName, Name, QName, Suffix};
use agda_syntax::abstract_syntax::{self as a, expr};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common::{self, ArgInfo, NamedArg, Origin};
use agda_syntax::concrete::name::FreshNameMode;
use agda_syntax::info::{default_app_info_, expr_no_range, MetaInfo};
use agda_syntax::position::Range;
use agda_utils::List1;

/// The reader context: `Vars = [(Name, R.Type)]`, innermost first.  The
/// types are not consulted by anything this port ports, so only the names
/// are kept.
pub struct Vars(Vec<Name>);

impl Vars {
    /// `toAbstractWithoutImplicit`'s `ctx <- getContextNames'`: one abstract
    /// name per context entry, innermost first.
    ///
    /// The names come from the variable stack, which carries the `NameId` the
    /// scope checker gave each binder; `A.Var` resolves by that id.  An entry
    /// with no name (a binder the checker inserted itself) gets a `NameId`
    /// that resolves to nothing, so a reflected term that mentions it is
    /// rejected by `getVarInfo` rather than bound to a neighbour.
    pub fn from_context(tc: &mut Tc<'_>) -> TCM<Vars> {
        use crate::rules::{VarEntry, VarStack};
        let cx = tc.env.context.entries_inner_first();
        let n = cx.len();
        let refuse = || {
            Err(TCErr::NotImplemented(
                "reflection: the variable stack and the context disagree in length",
            ))
        };
        // The names by de Bruijn level (`VarStack::pos`).  The checker extends
        // the context without naming the binder in places (the conversion
        // checker under a binder, `insidePi`), where upstream's context entry
        // is still named; such a level has no `Bound` entry and is treated as
        // an inserted binder.  An entry whose level is not a slot of this
        // context, or two at one level, is a stack that does not describe
        // this context at all: refused, as before.
        let entries = VarStack::to_vec_pos(&tc.env.vars);
        let mut by_level: Vec<Option<(Option<agda_syntax::common::NameId>, common::Modality)>> =
            vec![None; n];
        for (e, pos) in &entries {
            match e {
                VarEntry::Bound { name, modality } => {
                    let p = *pos as usize;
                    if p >= n || by_level[p].is_some() {
                        return refuse();
                    }
                    by_level[p] = Some((*name, modality.clone()));
                }
                VarEntry::Let { .. } => {
                    if *pos as usize > n {
                        return refuse();
                    }
                }
            }
        }
        let aligned = by_level.iter().all(|s| s.is_some());
        let bound: Vec<Option<agda_syntax::common::NameId>> = (0..n)
            .rev()
            .map(|l| by_level[l].as_ref().and_then(|(x, _)| *x))
            .collect();
        let mut out = Vec::with_capacity(cx.len());
        let mut fresh: Vec<agda_syntax::common::NameId> = Vec::new();
        for (e, id) in cx.iter().zip(bound) {
            let s = agda_utils::resolve(e.name);
            let mut n = (&*s).mk_name(Range::None, agda_syntax::common::NameId::EMPTY);
            n.id = match id {
                Some(id) => id,
                None => {
                    let id = tc.st.fresh_name_like(&n).id;
                    fresh.push(id);
                    id
                }
            };
            out.push(n);
        }
        // Upstream's context names *every* entry (an inserted `{A : Set}`
        // binder too: `getContextNames'` reads them off the context), so a
        // reflected `var i` naming such a binder resolves.  Here an inserted
        // binder is `VarEntry::Bound { name: None }`, and an `A.Var` carrying
        // a fresh id would resolve to nothing ("variable A is not in scope";
        // `test/Succeed/MacroArgs`).  So the fresh ids are also written onto
        // those entries of the variable stack, for the rest of the current
        // scope.  Each id is new and unique, so no source name can resolve to
        // it, and it names exactly the slot it was made for: the position is
        // what matters for soundness, as in `rules::def`'s
        // `context_names_for_with`.
        //
        // A level the stack had no entry for is given its entry here too, so
        // that the rebuilt stack is aligned with the context: one `Bound` per
        // level (outermost first), each `Let` placed under the binders it was
        // pushed under.
        if !fresh.is_empty() || !aligned {
            let mut stack: Option<std::rc::Rc<VarStack>> = None;
            // `to_vec_pos` is innermost first; the lets outermost first.
            let lets: Vec<(VarEntry, u32)> = entries
                .iter()
                .rev()
                .filter(|(e, _)| matches!(e, VarEntry::Let { .. }))
                .cloned()
                .collect();
            let mut lets = lets.into_iter().peekable();
            for l in 0..n {
                while let Some((e, p)) = lets.next_if(|(_, p)| *p as usize <= l) {
                    stack = Some(VarStack::push_at(&stack, e, p));
                }
                let id = out[n - 1 - l].id;
                let modality = match &by_level[l] {
                    Some((_, m)) => m.clone(),
                    None => {
                        let info = tc.st.terms.dom(cx[n - 1 - l].dom).info;
                        tc.st.terms.arg_info(info).modality.clone()
                    }
                };
                stack = Some(VarStack::push_at(
                    &stack,
                    VarEntry::Bound { name: Some(id), modality },
                    l as u32,
                ));
            }
            for (e, p) in lets {
                stack = Some(VarStack::push_at(&stack, e, p));
            }
            tc.env.vars = stack;
        }
        let _ = fresh;
        Ok(Vars(out))
    }
}

/// `withName s`: a fresh name, renamed until its concrete spelling is not
/// taken by anything in scope.
fn with_name(tc: &mut Tc<'_>, vars: &Vars, s: &str) -> Name {
    let n = s.mk_name(Range::None, agda_syntax::common::NameId::EMPTY);
    let mut n = tc.st.fresh_name_like(&n);
    // `glyphMode <- optUseUnicode <$> M.pragmaOptions`.
    let fresh_name_mode = if tc.st.pragma_options().use_unicode {
        FreshNameMode::UnicodeSubscript
    } else {
        FreshNameMode::AsciiCounter
    };
    // `head $ filter (notTaken ctx) $ iterate (nextName freshNameMode) name`.
    let taken = |n: &Name| {
        !agda_syntax::concrete::name::IsNoName::is_no_name(&n.concrete)
            && vars.0.iter().any(|m| m.concrete == n.concrete)
    };
    let mut guard = 0u32;
    while taken(&n) && guard < 100_000 {
        n = n.next_name(fresh_name_mode);
        guard += 1;
    }
    n
}

/// Run `k` with `x` bound innermost.
fn bind<R>(vars: &mut Vars, x: Name, k: impl FnOnce(&mut Vars) -> R) -> R {
    vars.0.insert(0, x);
    let r = k(vars);
    vars.0.remove(0);
    r
}

fn reflected_info(i: &ArgInfo) -> ArgInfo {
    i.clone()
}

/// `mkVar i`: `DeBruijnIndexOutOfScope` when out of range.
fn mk_var(tc: &mut Tc<'_>, vars: &Vars, i: u32) -> TCM<Name> {
    match vars.0.get(i as usize) {
        Some(x) => Ok(x.clone()),
        // `withShowAllArguments' False $ typeError $ DeBruijnIndexOutOfScope
        // i cxt names` (`ReflectedToAbstract.hs:231`): raised inside a
        // bracket of its own, which the error leaves set (see
        // [`leaked_show_all`]).
        None => {
            LEAKED_SHOW_ALL.with(|l| l.set(Some(false)));
            crate::rules::type_error(tc, crate::monad::base::TypeError::DeBruijnIndexOutOfScope)
        }
    }
}

thread_local! {
    /// `stPragmaOptions`' `optShowImplicit`/`optShowIrrelevant` as an error
    /// escaping a `toAbstract_` left them.  See [`leaked_show_all`].
    static LEAKED_SHOW_ALL: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// `toAbstract_ = withShowAllArguments . toAbstractWithoutImplicit`
/// (`ReflectedToAbstract.hs:109`), and `withShowAllArguments` is
/// `locallyTCState stPragmaOptions`, which restores the options only when
/// the computation *returns*: an error thrown inside leaves both show flags
/// on, and `handleErr`'s `Resp_Status` reads them from `stPragmaOptions`
/// (`InteractionTop.hs:236-247`) — `test/Fail/Issue5044`'s status is
/// `ShowImplicit,ShowIrrelevant`.  Called on the result of each top-level
/// `toAbstract_`; [`take_leaked_show_all`] hands the flags to the status.
pub fn leaked_show_all<T>(r: TCM<T>) -> TCM<T> {
    if r.is_err() {
        LEAKED_SHOW_ALL.with(|l| {
            if l.get().is_none() {
                l.set(Some(true));
            }
        });
    }
    r
}

/// Take (and clear) the show flags an escaping `toAbstract_` error left
/// set, if any (see [`leaked_show_all`]).
pub fn take_leaked_show_all() -> Option<bool> {
    LEAKED_SHOW_ALL.with(|l| l.take())
}

fn app_info() -> agda_syntax::info::AppInfo {
    let mut i = default_app_info_();
    i.origin = Origin::Reflected;
    i
}

fn mk_app(f: a::Expr, info: ArgInfo, e: a::Expr) -> a::Expr {
    a::Expr::App(Box::new(expr::App {
        info: app_info(),
        fun: f,
        arg: common::unnamed_arg(info, e),
    }))
}

/// `mkDef (killRange f)`: a reflected name carries no range (upstream kills
/// it), so nothing checked from it reports at the name's definition.
fn mk_def(tc: &Tc<'_>, f: QNameId) -> a::Expr {
    let q: QName = agda_syntax::position::KillRange::kill_range(tc.st.terms.qname(f).clone());
    // `getConstInfo f`: mode-sensitive.
    match crate::opacity::visible_defn(tc.st, &tc.env, f).as_ref() {
        Some(Defn::Constructor(_)) => {
            a::Expr::Con(Box::new(a::name::AmbiguousQName::unambiguous(q)))
        }
        Some(Defn::Function(fd))
            if fd.projection.as_ref().is_some_and(|p| p.orig.is_some()) =>
        {
            // `Function{ funProjection = Right Projection{ projProper = Just{} } }`.
            a::Expr::Proj(Box::new(expr::Proj {
                origin: common::ProjOrigin::ProjSystem,
                name: a::name::AmbiguousQName::unambiguous(q),
            }))
        }
        Some(Defn::Function(fd))
            if fd.flags.0 & crate::monad::state::FunctionFlags::MACRO != 0 =>
        {
            a::Expr::Macro(Box::new(q))
        }
        _ => a::Expr::def(q),
    }
}

fn meta_info(number: Option<common::MetaId>) -> MetaInfo {
    MetaInfo {
        number,
        ..MetaInfo::empty()
    }
}

fn apply_elims(
    tc: &mut Tc<'_>,
    vars: &mut Vars,
    mut f: a::Expr,
    es: &[RArg<RTerm>],
    d: u32,
) -> TCM<a::Expr> {
    for arg in es {
        let e = term(tc, vars, &arg.x, d + 1)?;
        // `showImp || visible arg`: `toAbstract_` runs with
        // `withShowAllArguments`, so every argument is kept.
        f = mk_app(f, reflected_info(&arg.info), e);
    }
    Ok(f)
}

/// `instance ToAbstract Term`.
pub fn term(tc: &mut Tc<'_>, vars: &mut Vars, t: &RTerm, d: u32) -> TCM<a::Expr> {
    super::depth_check(tc, d, "reflected-to-abstract")?;
    match t {
        RTerm::Var(i, es) => {
            let x = mk_var(tc, vars, *i)?;
            let f = a::Expr::Var(Box::new(x));
            apply_elims(tc, vars, f, es, d)
        }
        RTerm::Con(c, es) => {
            let q = agda_syntax::position::KillRange::kill_range(tc.st.terms.qname(*c).clone());
            let f = a::Expr::Con(Box::new(a::name::AmbiguousQName::unambiguous(q)));
            apply_elims(tc, vars, f, es, d)
        }
        RTerm::Def(f, es) => {
            let h = mk_def(tc, *f);
            apply_elims(tc, vars, h, es, d)
        }
        RTerm::Lam(h, b) => {
            // `withName s'` with `s' = if isNoName s then "z" else s`.
            let s = if b.name == "_" { "z" } else { b.name.as_str() };
            let x = with_name(tc, vars, s);
            let body = bind(vars, x.clone(), |vars| term(tc, vars, &b.body, d + 1))?;
            let mut info = common::default_arg_info();
            info.hiding = *h;
            info.origin = Origin::Reflected;
            let binding = a::mk_domain_free(common::unnamed_arg(info, a::mk_binder_(x)));
            Ok(a::Expr::Lam(Box::new(expr::Lam {
                info: expr_no_range(),
                binding,
                body,
            })))
        }
        RTerm::ExtLam(cs, es) => {
            // ```haskell
            // R.ExtLam cs es -> do
            //   name <- freshName_ extendedLambdaName
            //   m    <- getCurrentModule
            //   let qname   = qualify m name
            //       cname   = nameConcrete name
            //       defInfo = mkDefInfo cname noFixity' PublicAccess ConcreteDef noRange
            //   cs <- toAbstract $ fmap (QNamed qname) cs
            //   toAbstract
            //     (A.ExtendedLam exprNoRange defInfo defaultErased qname cs, es)
            // ```
            // (`ReflectedToAbstract.hs:183`).  The clauses are translated in
            // the current `vars`: each clause's telescope is bound on top of
            // the enclosing reflected binders, as `QNamed` does.  The
            // generated name is what [`crate::rules::def::check_extended_lambda`]
            // checks the clauses under; the scope checker's spelling
            // (`.extendedlambda…`) is what the rest of the port recognises
            // an extended lambda by.
            use agda_syntax::abstract_syntax::name::MkName;
            let Some(m) = tc.env.cold.current_module else {
                return Err(TCErr::NotImplemented("unquoting a pat-lam outside a module"));
            };
            let mname = tc.st.side.module(m).clone();
            let n = ".extendedlambda".mk_name(Range::None, agda_syntax::common::NameId::EMPTY);
            let n = tc.st.fresh_name_like(&n);
            let qname = QName::new(mname, n);
            let qid = tc.st.terms.intern_qname(qname.clone());
            let mut acs = Vec::with_capacity(cs.len());
            for c in cs.iter() {
                acs.push(clause(tc, vars, qid, c, d + 1)?);
            }
            let Some(clauses) = List1::from_vec(acs) else {
                // `ExtLam` is built from a `p : ps` list (`Unquote.hs:536`).
                return crate::monad::base::impossible();
            };
            let def_info = agda_syntax::info::DefInfo::new(
                qname.name.clone(),
                Default::default(),
                common::Access::PublicAccess,
                common::IsAbstract::ConcreteDef,
                Range::None,
            );
            let f = a::Expr::ExtendedLam(Box::new(expr::ExtendedLam {
                info: expr_no_range(),
                def_info,
                erased: Default::default(),
                name: qname,
                clauses,
            }));
            apply_elims(tc, vars, f, es, d)
        }
        RTerm::Pi(dom, b) => {
            let s = if b.name == "_" { "z" } else { b.name.as_str() };
            let x = with_name(tc, vars, s);
            let body = bind(vars, x.clone(), |vars| term(tc, vars, &b.body, d + 1))?;
            // `toAbstract (a, name)` runs *outside* the binder.
            let dom_e = term(tc, vars, &dom.x, d + 1)?;
            let names: List1<NamedArg<a::Binder>> =
                List1::singleton(common::unnamed_arg(dom.info.clone(), a::mk_binder_(x)));
            let tb = a::mk_t_bind(Range::None, names, dom_e);
            Ok(a::Expr::Pi(Box::new(expr::Pi {
                info: expr_no_range(),
                telescope: List1::singleton(tb),
                body,
            })))
        }
        RTerm::Sort(s) => sort(tc, vars, s, d),
        RTerm::Lit(l) => Ok(a::Expr::Lit(Box::new(expr::Lit {
            info: expr_no_range(),
            literal: l.clone(),
        }))),
        RTerm::Meta(m, es) => {
            let f = a::Expr::Underscore(Box::new(meta_info(Some(*m))));
            apply_elims(tc, vars, f, es, d)
        }
        RTerm::Unknown => Ok(a::Expr::Underscore(Box::new(meta_info(None)))),
    }
}

/// `instance ToAbstract Sort`.
fn sort(tc: &mut Tc<'_>, vars: &mut Vars, s: &RSort, d: u32) -> TCM<a::Expr> {
    let name = |tc: &Tc<'_>, b| -> TCM<QName> {
        let q = crate::monad::builtin::get_builtin_name(tc.st, b)
            .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())?;
        Ok(tc.st.terms.qname(q).clone())
    };
    let set = name(tc, B::BuiltinSet)?;
    let prop = name(tc, B::BuiltinProp);
    let inf = name(tc, B::BuiltinSetOmega);
    let suffixed = |q: QName, n: u64| -> TCM<a::Expr> {
        let n = i64::try_from(n)
            .map_err(|_| TCErr::NotImplemented("unquote: a universe level too large to use"))?;
        Ok(a::Expr::Def_(Box::new(expr::Def_ {
            name: q,
            suffix: Suffix::Suffix(n),
        })))
    };
    let vis = common::default_arg_info();
    match s {
        RSort::SetS(x) => {
            let e = term(tc, vars, x, d + 1)?;
            Ok(mk_app(a::Expr::def(set), vis, e))
        }
        RSort::LitS(n) => suffixed(set, *n),
        RSort::PropS(x) => {
            let e = term(tc, vars, x, d + 1)?;
            Ok(mk_app(a::Expr::def(prop?), vis, e))
        }
        RSort::PropLitS(n) => suffixed(prop?, *n),
        RSort::InfS(n) => suffixed(inf?, *n),
        RSort::UnknownS => Ok(mk_app(
            a::Expr::def(set),
            vis,
            a::Expr::Underscore(Box::new(meta_info(None))),
        )),
    }
}

/// Run `k` under the binders of a reflected telescope (outermost first), as
/// `withVars` does.
pub fn with_vars<R>(
    tc: &mut Tc<'_>,
    vars: &mut Vars,
    names: &[String],
    k: impl FnOnce(&mut Tc<'_>, &mut Vars) -> TCM<R>,
) -> TCM<R> {
    let mut pushed = 0;
    for s in names {
        let x = with_name(tc, vars, s);
        vars.0.insert(0, x);
        pushed += 1;
    }
    let r = k(tc, vars);
    for _ in 0..pushed {
        vars.0.remove(0);
    }
    r
}

/// `instance ToAbstract R.Pattern`.
fn pattern(
    tc: &mut Tc<'_>,
    vars: &mut Vars,
    p: &super::reflected::RPattern,
    d: u32,
) -> TCM<a::Pattern> {
    use super::reflected::RPattern as P;
    use agda_syntax::abstract_syntax::pat;
    use agda_syntax::info::{pat_no_range, ConPatInfo, ConPatLazy};
    super::depth_check(tc, d, "reflected-to-abstract")?;
    Ok(match p {
        P::ConP(c, args) => {
            let mut out = Vec::with_capacity(args.len());
            for arg in args {
                let q = pattern(tc, vars, &arg.x, d + 1)?;
                out.push(common::unnamed_arg(reflected_info(&arg.info), q));
            }
            let q = agda_syntax::position::KillRange::kill_range(tc.st.terms.qname(*c).clone());
            a::Pattern::ConP(Box::new(pat::ConP {
                info: ConPatInfo::new(common::ConOrigin::ConOCon, pat_no_range(), ConPatLazy::ConPatEager),
                name: a::name::AmbiguousQName::unambiguous(q),
                args: out.into(),
            }))
        }
        P::DotP(t) => {
            let e = term(tc, vars, t, d + 1)?;
            a::Pattern::DotP(Box::new(pat::DotP {
                info: pat_no_range(),
                expr: e,
            }))
        }
        P::VarP(i) => {
            let x = mk_var(tc, vars, *i)?;
            a::Pattern::VarP(Box::new(a::mk_bind_name(x)))
        }
        P::LitP(l) => a::Pattern::LitP(Box::new(pat::LitP {
            info: pat_no_range(),
            literal: l.clone(),
        })),
        P::AbsurdP(_) => a::Pattern::AbsurdP(Box::new(pat_no_range())),
        P::ProjP(f) => {
            let q = agda_syntax::position::KillRange::kill_range(tc.st.terms.qname(*f).clone());
            a::Pattern::ProjP(Box::new(pat::ProjP {
                info: pat_no_range(),
                origin: common::ProjOrigin::ProjSystem,
                name: a::name::AmbiguousQName::unambiguous(q),
            }))
        }
    })
}

/// `checkClauseTelescopeBindings tel pats`: every telescope variable must be
/// bound by a `var` or `absurd` pattern (issue #5044).
fn check_clause_telescope_bindings(
    tc: &mut Tc<'_>,
    n_tel: usize,
    pats: &[RArg<super::reflected::RPattern>],
) -> TCM<()> {
    use super::reflected::RPattern as P;
    let mut bound = vec![false; n_tel];
    let mut stack: Vec<&P> = pats.iter().map(|a| &a.x).collect();
    while let Some(p) = stack.pop() {
        match p {
            P::VarP(i) | P::AbsurdP(i) => {
                if let Some(b) = bound.get_mut(*i as usize) {
                    *b = true;
                }
            }
            P::ConP(_, ps) => stack.extend(ps.iter().map(|a| &a.x)),
            P::DotP(_) | P::LitP(_) | P::ProjP(_) => {}
        }
    }
    if bound.iter().all(|b| *b) {
        Ok(())
    } else {
        // `typeError $ MissingBindingsForTelescopeVariables (x :| xs)`
        // (`ReflectedToAbstract.hs:297`).
        crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::MissingBindingsForTelescopeVariables,
        )
    }
}

/// `instance ToAbstract (QNamed R.Clause)`.
///
/// The telescope's *types* are not consulted: upstream binds only the names
/// (`withVars (map (unpack *** unArg) tel)`) and lets the left-hand side
/// checker find the types, so this does too.
pub fn clause(
    tc: &mut Tc<'_>,
    vars: &mut Vars,
    name: QNameId,
    c: &RClause,
    d: u32,
) -> TCM<a::Clause> {
    let (tel, ps, rhs) = match c {
        RClause::Clause(tel, ps, b) => (tel, ps, Some(b)),
        RClause::AbsurdClause(tel, ps) => (tel, ps, None),
    };
    let names: Vec<String> = tel.iter().map(|(s, _)| s.clone()).collect();
    let qname: QName = tc.st.terms.qname(name).clone();
    with_vars(tc, vars, &names, |tc, vars| {
        check_clause_telescope_bindings(tc, tel.len(), ps)?;
        let mut pats = Vec::with_capacity(ps.len());
        for p in ps {
            let q = pattern(tc, vars, &p.x, d + 1)?;
            pats.push(common::unnamed_arg(reflected_info(&p.info), q));
        }
        let rhs = match rhs {
            Some(b) => {
                let e = term(tc, vars, b, d + 1)?;
                a::RHS::RHS(Box::new(a::rhs::Rhs {
                    expr: e,
                    concrete: None,
                }))
            }
            None => a::RHS::AbsurdRHS,
        };
        let lhs = agda_syntax::abstract_syntax::pattern::spine_to_lhs(a::SpineLHS {
            info: agda_syntax::info::LHSInfo::default(),
            def_name: qname.clone(),
            pats: pats.into(),
        });
        Ok(a::Clause {
            lhs,
            stripped_pats: Box::new([]),
            rhs,
            where_decls: a::no_where_decls(),
            catchall: Default::default(),
        })
    })
}
