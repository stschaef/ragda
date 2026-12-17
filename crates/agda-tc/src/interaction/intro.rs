//! Mirrors `Agda.Interaction.BasicOps.introTactic`: what `Cmd_intro` puts in
//! a hole — a lambda over the goal's arguments (`introFun`), the
//! constructors of the goal's data type that fit (`introData`), or a record
//! expression with a `?` per field (`introRec`).
//!
//! Everything runs in the meta's context (`withMetaInfo`), extended by the
//! goal's leading non-visible domains (`addContext tel'`).
//!
//! # What refuses
//!
//! * Every reason upstream's `catchError \_ -> return []` would hide other
//!   than a type error: a refusal is not "no introduction forms".  A type
//!   error (a `SplitError` of `splitLast` included) is `[]`, as upstream.

use agda_syntax::abstract_syntax::name::Name as AName;
use agda_syntax::common::Hiding;
use agda_syntax::scope::base::AllowAmbiguousNames;

use super::abs_to_con::AbsToCon;
use super::goals::{a2c_builtins_of, meta_site_names, PrintState};
use super::reify::PrintOptions;
use crate::monad::base::{Judgement, TCErr, Tc, TCM};
use crate::monad::state::{Defn, TCState};
use crate::syntax_internal::{Dom, NamedNameId, QNameId, Tele, TeleEntry, Term, Tier, Type};
use agda_syntax::common::MetaId;

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// What `introTactic` decided, before anything is printed.
enum Intro {
    /// `mapM (showUnambiguousConName amb)`.
    Cons(Vec<QNameId>, AllowAmbiguousNames),
    /// `introRec d`: the fields to show.
    Rec(Vec<QNameId>),
    /// `introFun (telToList tel' ++ telToList tel)`.
    Fun(Vec<(agda_utils::Symbol, Hiding)>),
    /// `return []`.
    Nothing,
}

/// `introTactic pmLambda ii`, for the meta `m` behind `ii`.
pub fn intro_tactic(
    st: &mut TCState,
    m: MetaId,
    pm_lambda: bool,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Vec<String>> {
    let mv = st.meta(m).clone();
    let teletype = match &mv.judgement {
        Judgement::HasType { ty, .. } => ty.clone(),
        Judgement::IsSort { .. } => return Err(ni("Cmd_intro on a sort meta (__IMPOSSIBLE__)")),
    };
    let (scope, _site, ctx) = meta_site_names(st, m, &teletype, ps)?;
    let builtins = a2c_builtins_of(st).without_state();
    let show_implicit = opts.show_implicit;
    let decided = {
        let mut tc = Tc::new(st);
        // `withMetaInfo (getMetaInfo mv)`: the meta's context is its type's
        // telescope, so `piApplyM t =<< getContextArgs` is the body.
        let tel0 = teletype.tel.clone();
        let ty = teletype.ty;
        tc.in_top_context(|tc| tc.add_context_tele(&tel0, |tc| decide(tc, ty, show_implicit)))?
    };
    match decided {
        Intro::Nothing => Ok(Vec::new()),
        Intro::Cons(cons, amb) => {
            // `showUnambiguousConName amb c`.
            let mut a2c = AbsToCon::make_env(scope, ctx, builtins, opts.unicode, &mut ps.concrete_names);
            let mut out = Vec::with_capacity(cons.len());
            for c in cons {
                let q = st.terms.qname(c).clone();
                let cq = a2c.lookup_qname(amb, &q)?;
                out.push(cq.to_string());
            }
            Ok(out)
        }
        Intro::Rec(fs) => {
            // `prettyShow (C.Rec empty noRange [Left (FieldAssignment f ?)])`:
            // `sep ["record", bracesAndSemicolons fields]`, the field being
            // its `C.Name` (`nameConcrete . qnameName`).
            let names: Vec<String> = fs
                .iter()
                .map(|f| st.terms.qname(*f).name.concrete.to_string())
                .collect();
            let body = if names.is_empty() {
                "{}".to_owned()
            } else {
                format!(
                    "{{ {} }}",
                    names.iter().map(|f| format!("{f} = ?")).collect::<Vec<_>>().join(" ; ")
                )
            };
            let s = format!("record {body}");
            // `sep` lays out on one line only while it fits the line width.
            if s.chars().count() > 80 {
                return Err(ni("introRec of a record expression too wide for one line (the layout of sep is not reproduced)"));
            }
            Ok(vec![s])
        }
        Intro::Fun(tel) => intro_fun(pm_lambda, &tel, scope, ctx, builtins, opts, ps).map(|s| vec![s]),
    }
}

/// The type-directed half of `introTactic`, in the meta's context.
fn decide(tc: &mut Tc<'_>, ty: Type, show_implicit: bool) -> TCM<Intro> {
    // `t <- reduce =<< piApplyM t =<< getContextArgs`.
    let mut t = Type {
        sort: ty.sort,
        term: crate::reduce::reduce(tc, ty.term)?,
    };
    // `TelV tel' t <- telViewUpTo' (-1) notVisible t`: the leading
    // non-visible domains, reducing as it goes.
    let mut tel1 = Tele::empty();
    loop {
        let Term::Pi(d, b) = tc.st.terms.view(t.term) else { break };
        let info = tc.st.terms.dom(d).info;
        if tc.st.terms.arg_info(info).hiding == Hiding::NotHidden {
            break;
        }
        tel1.extend(b.name, d);
        let body = if b.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        } else {
            b.body
        };
        let so_far = tel1.clone();
        let r = tc.add_context_tele(&so_far, |tc| crate::reduce::reduce(tc, body.term))?;
        t = Type { sort: body.sort, term: r };
    }
    if let Term::Def(d, _) = tc.st.terms.view(t.term) {
        let def = tc
            .st
            .def_id(d)
            .and_then(|i| tc.st.definition(i))
            .cloned()
            .ok_or_else(|| ni("Cmd_intro on a goal headed by an undecoded definition"))?;
        match &def.the_def {
            // `Datatype{} -> addContext tel' $ introData AmbiguousNothing t`.
            Defn::Datatype(dd) => {
                // `introData`: under `--cubical`, `splitLast` keeps
                // `--without-K` and `filter dimension` drops the clauses of
                // constructors of a higher dimension than `contextDimensions`
                // (both in [`intro_data`]).  With no index and no path
                // constructor every clause is a point constructor's (no
                // `IApply` pattern), which the filter keeps whatever the
                // context, as below.
                let cubical = tc.st.pragma_options().cubical.is_some();
                if cubical && (dd.n_ixs != 0 || !dd.path_cons.is_empty()) {
                    // At an indexed family the split's unification may have
                    // no left inverse, and `split'` then warns
                    // `UnsupportedIndexedMatch` (`Coverage.hs:1082`), a
                    // warning upstream keeps and prints after the command.
                    // This port raises it only from a definition's coverage
                    // check (`warning_pretty::unsupported_indexed_match`),
                    // so unless the options switch it off, refuse.
                    let shown = tc
                        .st
                        .printing
                        .enabled
                        .as_ref()
                        .is_none_or(|f| f("UnsupportedIndexedMatch"));
                    if dd.n_ixs != 0 && shown {
                        return Err(ni(
                            "Cmd_intro under --cubical at an indexed family with \
                             UnsupportedIndexedMatch on (the split's warning is not raised here)",
                        ));
                    }
                    let so_far = tel1.clone();
                    return tc.add_context_tele(&so_far, |tc| intro_data(tc, t, AllowAmbiguousNames::AmbiguousNothing));
                }
                if dd.n_ixs == 0 {
                    // No index to unify: every constructor fits, which is
                    // what `splitLast` answers for an unindexed type.
                    return Ok(Intro::Cons(dd.cons.to_vec(), AllowAmbiguousNames::AmbiguousNothing));
                }
                let so_far = tel1.clone();
                return tc.add_context_tele(&so_far, |tc| intro_data(tc, t, AllowAmbiguousNames::AmbiguousNothing));
            }
            Defn::Record(r) => {
                // `| name -> addContext tel' $ introData AmbiguousConProjs t`:
                // a record has no indices, so its one constructor.
                if r.named_con {
                    let c = tc.st.terms.con_head(r.con_head).name;
                    return Ok(Intro::Cons(vec![c], AllowAmbiguousNames::AmbiguousConProjs));
                }
                // `| otherwise -> addContext tel' $ introRec d`: the field
                // names, the visible ones unless implicit arguments are shown.
                let fs = r
                    .fields
                    .iter()
                    .filter(|f| show_implicit || f.info.hiding == Hiding::NotHidden)
                    .map(|f| f.thing)
                    .collect();
                return Ok(Intro::Rec(fs));
            }
            _ => {}
        }
    }
    // `fallback`: `TelV tel _ <- (if cubical then telViewPath else
    // telView) t`, in the context extended by `tel'`.
    let cubical = tc.st.pragma_options().cubical.is_some();
    let mut tel2: Vec<(agda_utils::Symbol, Hiding)> = Vec::new();
    let mut ext = tel1.clone();
    let mut u = t;
    loop {
        if cubical {
            // `pathViewAsPi`: a path type `PathP a x y` is the domain
            // `defaultDom (El intervalSort interval)`, named after `a`'s
            // binder (`"i"` when it is no lambda), with body `El (raise 1 s)
            // (raise 1 a `apply` [var 0])`.  `u` is reduced here, as
            // `pathViewAsPi'` reduces.
            if let crate::monad::builtin::PathView::PathType { sort, ty: (_, a), .. } =
                crate::monad::builtin::path_view(tc, u)
            {
                let name = match tc.st.terms.view(a) {
                    Term::Lam(_, abs) => abs.name,
                    _ => agda_utils::intern("i"),
                };
                let it = crate::conversion::cubical::interval_type(tc);
                let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                let d = tc.st.terms.alloc_dom(
                    Tier::Scratch,
                    Dom {
                        info,
                        name: NamedNameId::NONE,
                        is_finite: false,
                        tactic: None,
                        sort: Some(it.sort),
                        value: it.term,
                    },
                );
                tel2.push((name, Hiding::NotHidden));
                ext.extend(name, d);
                let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
                let a1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, a);
                let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                let body = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    a1,
                    &[crate::syntax_internal::Elim::Apply(info, v0)],
                );
                let so_far = ext.clone();
                let r = tc.add_context_tele(&so_far, |tc| crate::reduce::reduce(tc, body))?;
                u = Type { sort: s1, term: r };
                continue;
            }
        }
        let Term::Pi(d, b) = tc.st.terms.view(u.term) else { break };
        let info = tc.st.terms.dom(d).info;
        tel2.push((b.name, tc.st.terms.arg_info(info).hiding));
        ext.extend(b.name, d);
        let body = if b.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        } else {
            b.body
        };
        let so_far = ext.clone();
        let r = tc.add_context_tele(&so_far, |tc| crate::reduce::reduce(tc, body.term))?;
        u = Type { sort: body.sort, term: r };
    }
    if tel1.is_empty() && tel2.is_empty() {
        return Ok(Intro::Nothing);
    }
    let mut tel: Vec<(agda_utils::Symbol, Hiding)> = Vec::with_capacity(tel1.len() + tel2.len());
    for e in &tel1.entries {
        let info = tc.st.terms.dom(e.dom).info;
        tel.push((e.name, tc.st.terms.arg_info(info).hiding));
    }
    tel.extend(tel2);
    Ok(Intro::Fun(tel))
}

/// `introData amb t` (`BasicOps.hs`): split a fresh last variable `c : t`
/// (`splitLast CoInductive`), with `--without-K` locally off (#6787: so that
/// `refl` is found to fit `refl ≡ refl`), and answer the constructors of the
/// clauses that survive.  A `SplitError` (`Left err`) is `[]`.
fn intro_data(tc: &mut Tc<'_>, t: Type, amb: AllowAmbiguousNames) -> TCM<Intro> {
    let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
    // `tel = telFromList [defaultDom ("_", t)]`.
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
    let tel = Tele {
        entries: vec![TeleEntry {
            name: agda_utils::intern("_"),
            dom,
        }],
    };
    // `pat = [defaultArg $ unnamed $ deBruijnNamedVar "c" 0]`.
    let pats = crate::coverage::split::tele_split_patterns(tc, &tel);
    // `splitLast`'s `target = Just $ defaultDom $ El (mkProp 0) $
    // __DUMMY_TERM_WITH__ "splitLastTarget"` (`Coverage.hs:1219`), as
    // `crate::empty`'s `split_last` builds it.
    let target = {
        let l = tc.st.terms.closed_level(Tier::Scratch, 0);
        let s = tc.st.terms.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UProp, l);
        let v = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("splitLastTarget"), &[]);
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
        tel,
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
    // `cubical <- isJust <$> cubicalOption`; `(if cubical then id else
    // locallyTCState (stPragmaOptions . lensOptWithoutK) (const (Value
    // False)))`.
    let cubical = tc.st.pragma_options().cubical.is_some();
    if cubical {
        // `dim <- traverse (const contextDimensions) =<< cubicalOption`.
        let dim = context_dimensions(tc)?;
        let warnings_before = tc.st.warnings().len();
        let r = tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).ambient_rigid = true,
            |tc| {
                crate::coverage::split::split(
                    tc,
                    crate::coverage::split::AllowPartialCover::NoAllowPartialCover,
                    &sc,
                    &bv,
                )
            },
        );
        // A split under `--cubical-compatible` may warn
        // (`UnsupportedIndexedMatch`, `Coverage.hs:1082`); upstream keeps
        // the warning in the state, printed after the command
        // (interaction/Issue6787-2), which is not reproduced here; one the
        // options switch off is never printed.
        let enabled = tc.st.printing.enabled.clone();
        let shown = tc.st.warnings()[warnings_before.min(tc.st.warnings().len())..]
            .iter()
            .any(|w| enabled.as_ref().is_none_or(|f| f(w.name)));
        if shown {
            return Err(ni(
                "introData under --cubical whose split raised a warning (it would be \
                 printed after the command)",
            ));
        }
        return match r {
            // `mapM (showUnambiguousConName amb) $ concatMap (conName .
            // scPats) $ filter dimension $ splitClauses cov`, `dimension cl
            // = length (iApplyVars (scPats cl)) <= n`.
            Ok(cov) => {
                let mut cons = Vec::with_capacity(cov.clauses.len());
                for (tag, csc) in &cov.clauses {
                    let ps = crate::coverage::split_pattern::from_split_patterns(&csc.pats);
                    if crate::iapply_confluence::iapply_vars(&ps).len() > dim {
                        continue;
                    }
                    // `conName [p] = [ c | I.ConP c _ _ <- [namedArg p] ]`:
                    // the `hcomp` branch is a `DefP` and contributes nothing.
                    let [p] = csc.pats.as_slice() else {
                        return Err(ni("introData: a split clause of more than one pattern (__IMPOSSIBLE__)"));
                    };
                    match (&p.thing.thing, tag) {
                        (crate::syntax_internal::Pattern::ConP(..), crate::coverage::split_tree::SplitTag::SplitCon(c)) => {
                            cons.push(*c)
                        }
                        (crate::syntax_internal::Pattern::DefP(..), _) => {}
                        _ => return Err(ni("introData: a split clause that is neither a constructor nor hcomp")),
                    }
                }
                Ok(Intro::Cons(cons, amb))
            }
            Err(TCErr::TypeError(_)) => Ok(Intro::Nothing),
            Err(TCErr::NotImplemented(why)) if why == crate::coverage::split::CERTIFIED_UNIFICATION_STUCK => {
                Ok(Intro::Nothing)
            }
            Err(e) => Err(e),
        };
    }
    let saved = tc.st.pragma_options();
    // Under `--cubical-compatible` with `--without-K` switched off, a
    // `Deletion` makes `buildLeftInverse` fail and `split'` emits the
    // `UnsupportedIndexedMatch` warning (`Coverage.hs:1082`), which stays in
    // the state and is printed after the give (interaction/Issue6787-2).
    // That warning is not emitted here.
    if saved.cubical_compatible_option() {
        return Err(ni(
            "introData under --cubical-compatible (the split's UnsupportedIndexedMatch warning is not emitted)",
        ));
    }
    let mut opts = saved;
    opts.without_k = false;
    tc.st.set_pragma_options(opts);
    // The meta's context is not flattened into the problem upstream: its
    // variables are rigid for the unifier there too.
    let r = tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).ambient_rigid = true,
        |tc| {
            crate::coverage::split::split(
                tc,
                crate::coverage::split::AllowPartialCover::NoAllowPartialCover,
                &sc,
                &bv,
            )
        },
    );
    tc.st.set_pragma_options(saved);
    match r {
        // `concatMap (conName . scPats) $ splitClauses cov`.
        Ok(cov) => {
            let mut cons = Vec::with_capacity(cov.clauses.len());
            for (tag, _) in &cov.clauses {
                match tag {
                    crate::coverage::split_tree::SplitTag::SplitCon(c) => cons.push(*c),
                    _ => return Err(ni("introData: a split that is not on a constructor (__IMPOSSIBLE__)")),
                }
            }
            Ok(Intro::Cons(cons, amb))
        }
        // `Left err -> return []`, and the `catchError` around it all.
        Err(TCErr::TypeError(_)) => Ok(Intro::Nothing),
        // `Left (UnificationStuck …)`, certified as upstream's.
        Err(TCErr::NotImplemented(why)) if why == crate::coverage::split::CERTIFIED_UNIFICATION_STUCK => {
            Ok(Intro::Nothing)
        }
        Err(e) => Err(e),
    }
}


/// `contextDimensions` (`BasicOps.hs:1291`): how many variables of the
/// context have the interval type (`isInterval`, reducing each type).
fn context_dimensions(tc: &mut Tc<'_>) -> TCM<usize> {
    let tel = tc.env.context.to_telescope();
    let mut n = 0;
    for k in 0..tel.entries.len() {
        let prefix = crate::syntax_internal::Tele { entries: tel.entries[..k].to_vec() };
        let a = tc.st.terms.dom(tel.entries[k].dom).value;
        let r = tc.in_top_context(|tc| tc.add_context_tele(&prefix, |tc| crate::reduce::reduce(tc, a)))?;
        if crate::primitive::cubical::kan::is_interval_type(tc, r) {
            n += 1;
        }
    }
    Ok(n)
}

/// `introFun tel`: `λ x y → ?` (or `λ { x y → ? }`), the variables printed in
/// the extended context, the hidden ones braced, and all of them shown when
/// none would be.
fn intro_fun(
    pm_lambda: bool,
    tel: &[(agda_utils::Symbol, Hiding)],
    scope: std::rc::Rc<agda_syntax::scope::base::ScopeInfo>,
    mut ctx: Vec<AName>,
    builtins: super::abs_to_con::A2cBuiltins,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<String> {
    let imp = opts.show_implicit;
    let ok0 = |h: Hiding| imp || h == Hiding::NotHidden;
    let all_hidden = !tel.iter().any(|(_, h)| ok0(*h));
    let ok = |h: Hiding| all_hidden || ok0(h);
    // `tel' = telFromList [ fmap makeName b | b <- tel ]`, `makeName ("_", t)
    // = ("x", t)`; `addContext tel'` with the `String` instance: fresh names,
    // not in scope.
    let mut vars: Vec<(AName, Hiding)> = Vec::with_capacity(tel.len());
    for (x, h) in tel {
        let s = agda_utils::resolve(*x).to_string();
        let s = if s == "_" { "x".to_owned() } else { s };
        let mut n = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
        n.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
        ctx.push(n.clone());
        vars.push((n, *h));
    }
    let mut a2c = AbsToCon::make_env(scope, ctx, builtins, opts.unicode, &mut ps.concrete_names);
    let mut words: Vec<String> = Vec::new();
    for (n, h) in vars {
        if !ok(h) {
            continue;
        }
        let y = a2c.to_concrete_name(&n).to_raw_name();
        words.push(match h {
            Hiding::NotHidden => y,
            Hiding::Hidden => format!("{{{y}}}"),
            Hiding::Instance(_) => format!("⦃ {y} ⦄"),
        });
    }
    Ok(if pm_lambda {
        format!("λ {{ {} → ? }}", words.join(" "))
    } else {
        format!("λ {} → ?", words.join(" "))
    })
}

#[allow(dead_code)]
fn _ty(_: Type) {}
