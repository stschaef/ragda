//! `Cmd_show_module_contents` and `Cmd_show_module_contents_toplevel`
//! (`Agda.Interaction.BasicOps.moduleContents`, `BasicOps.hs:1422-1504`) and
//! their rendering (`EmacsTop.hs:211-221`):
//!
//! ```haskell
//! Info_ModuleContents modules tel types -> do
//!   doc <- localTCState $ do
//!     typeDocs <- addContext tel $ forM types $ \ (x, t) -> do
//!       doc <- prettyTCM t
//!       return (prettyShow x, ":" <+> doc)
//!     return $ vcat
//!       [ "Modules"
//!       , nest 2 $ vcat $ map pretty modules
//!       , "Names"
//!       , nest 2 $ align 10 typeDocs
//!       ]
//!   format "*Module contents*" doc
//! ```
//!
//! The goal command runs `withInteractionId ii`, so everything is printed in
//! the hole's context; the top-level one runs `atTopLevel`.  `moduleContents`
//! itself decides between a module and a record from the *concrete*
//! expression, which is the caller's (the front end parses it); see
//! [`Target`].
//!
//! # What refuses
//!
//! * At the top level, a module with parameters (`atTopLevel`'s
//!   `addContext`, as for every top-level command here).

use std::rc::Rc;

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::{ModuleName, Name as AName};
use agda_syntax::common::pretty::{align, nest, text, vcat, Doc, Pretty};
use agda_syntax::common::{InteractionId, MetaId};
use agda_syntax::scope::base::ScopeInfo;
use rustc_hash::FxHashMap;

use super::goals::{
    a2c_in_meta, meta_env, normal_form, reify_term_in_meta, with_meta_info, MetaEnv, PrintState,
    Rewrite,
};
use super::reify::PrintOptions;
use super::top::TopLevel;
use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::state::{Defn, TCState};
use crate::syntax_internal::{Elim, Term, TermId, Tier};

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// What `moduleContents norm rng s` resolved `s` to.
pub enum Target<'e> {
    /// `getModuleContents norm Nothing` (blank input: the current module) or
    /// `getModuleContents norm (Just x)`, with `x` already resolved
    /// (`resolveModule`).
    Module(Option<ModuleName>),
    /// `getRecordContents norm e`, `e` scope-checked where it is asked.
    Record(&'e a::Expr),
}

/// What `moduleContents` answered.
pub enum Contents {
    /// `Info_ModuleContents`, rendered.
    Shown(Doc),
    /// `typeError $ ShouldBeRecordType t` (`BasicOps.hs:1459`), with `t`
    /// printed: the caller renders the error, whose range is the call's.
    ShouldBeRecordType(Doc),
}

/// Where the command runs: `withInteractionId ii` or `atTopLevel`.
#[derive(Clone, Copy)]
enum Site<'a> {
    Meta(&'a MetaEnv),
    Top(&'a TopLevel),
}

impl Site<'_> {
    fn scope(&self) -> Rc<ScopeInfo> {
        match self {
            Site::Meta(env) => env.scope.clone(),
            Site::Top(top) => top.scope.clone(),
        }
    }

    /// Run `k` in the site's context and scope.
    fn run<R>(&self, tc: &mut Tc<'_>, new_points: &[agda_syntax::position::Range], k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
        match self {
            Site::Meta(env) => {
                let scope = env.scope.clone();
                let new_points = new_points.to_vec();
                with_meta_info(tc, env, |tc| {
                    crate::rules::term::set_scope(tc, &scope);
                    crate::meta_vars::register_interaction_points(tc, &new_points);
                    k(tc)
                })
            }
            Site::Top(top) => super::top::at_top_level(tc, top, k),
        }
    }

    /// `prettyTCM v`, for `v` in the site's context extended by `extra`
    /// (outermost first).
    fn print(&self, tc: &mut Tc<'_>, opts: PrintOptions, ps: &mut PrintState, extra: &[AName], v: TermId) -> TCM<Doc> {
        match self {
            Site::Meta(env) => {
                let mut env2 = (*env).clone();
                env2.ctx.extend(extra.iter().cloned());
                let ae = reify_term_in_meta(tc, &env2, opts, ps, v)?;
                Ok(a2c_in_meta(tc.st, &env2, opts, ps, &ae)?.pretty())
            }
            Site::Top(top) => {
                let ae = super::top::at_top_level(tc, top, |tc| {
                    super::top::print_top_in(tc, top, opts, ps, extra.to_vec(), v)
                })?;
                super::top::a2c_top_in(tc.st, top, opts, ps, extra.to_vec(), &ae)
            }
        }
    }
}

/// `moduleContents norm rng s` in the hole of `m` (`withInteractionId ii`).
#[allow(clippy::too_many_arguments)]
pub fn module_contents_in_meta(
    st: &mut TCState,
    m: MetaId,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
    new_points: &[agda_syntax::position::Range],
    target: Target<'_>,
) -> TCM<Contents> {
    let env = meta_env(st, m, ps, iis)?;
    module_contents_at(st, Site::Meta(&env), norm, opts, ps, new_points, target)
}

/// `atTopLevel $ moduleContents norm noRange s`.
pub fn module_contents_toplevel(
    st: &mut TCState,
    top: &TopLevel,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    target: Target<'_>,
) -> TCM<Contents> {
    module_contents_at(st, Site::Top(top), norm, opts, ps, &[], target)
}

fn module_contents_at(
    st: &mut TCState,
    site: Site<'_>,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    new_points: &[agda_syntax::position::Range],
    target: Target<'_>,
) -> TCM<Contents> {
    let (modules, rows) = match target {
        Target::Record(e) => match record_contents(st, site, norm, opts, ps, new_points, e)? {
            Ok(rows) => (Vec::new(), rows),
            Err(t) => return Ok(Contents::ShouldBeRecordType(t)),
        },
        Target::Module(mm) => module_contents(st, site, norm, opts, ps, mm)?,
    };
    Ok(Contents::Shown(vcat([
        text("Modules"),
        nest(2, vcat(modules.into_iter().map(text))),
        text("Names"),
        nest(2, align(10, rows)),
    ])))
}

/// `getRecordContents norm ce` (`BasicOps.hs:1456`): the record's fields,
/// with their types in the field telescope instantiated by the record's
/// parameters (`apply rtel vs`, `flattenTel`), printed under `addContext
/// tel`.  `Err(t)` is `ShouldBeRecordType t`.
fn record_contents(
    st: &mut TCState,
    site: Site<'_>,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    new_points: &[agda_syntax::position::Range],
    e: &a::Expr,
) -> TCM<Result<Vec<(String, Doc)>, Doc>> {
    let mut tc = Tc::new(st);
    // `(_, t) <- inferExpr =<< toAbstract ce; isRecordType t`.
    let r = site.run(&mut tc, new_points, |tc| {
        let (_, t0) = crate::rules::term::infer_expr(tc, e)?;
        let t = crate::reduce::reduce(tc, t0.term)?;
        let rd = match tc.st.terms.view(t) {
            Term::Def(q, _) => match tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
                Some(Defn::Record(rd)) => Some(rd.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(rd) = rd else {
            // `typeError $ ShouldBeRecordType t`, `t` as inferred.
            let t = crate::meta_vars::instantiate_full::instantiate_full(tc, t0.term)?;
            return Ok(Err(t));
        };
        let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
        let Some(vs) = crate::conversion::all_apply_elims(&es) else {
            return Err(ni("getRecordContents on a record type with a non-application spine"));
        };
        let vs: Vec<TermId> = vs.into_iter().map(|(_, v)| v).collect();
        if vs.len() > rd.tel.len() {
            return Err(ni("getRecordContents on an over-applied record type"));
        }
        // `tel = apply rtel vs; doms = flattenTel tel`.
        let tel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rd.tel, &vs);
        if tel.len() != rd.fields.len() {
            return Err(ni("getRecordContents on a record whose field telescope does not line up"));
        }
        let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel);
        // `ts <- mapM (normalForm norm . unDom) doms`; they are printed under
        // `addContext tel`.
        let types = tc.add_context_tele(&tel, |tc| -> TCM<Vec<TermId>> {
            let mut out = Vec::with_capacity(doms.len());
            for d in &doms {
                let v = tc.st.terms.dom(*d).value;
                out.push(normal_form(tc, norm, v)?);
            }
            Ok(out)
        })?;
        Ok(Ok((rd.fields.clone(), tel, types)))
    })?;
    let (fields, tel, types) = match r {
        Ok(x) => x,
        Err(t) => return Ok(Err(site.print(&mut tc, opts, ps, &[], t)?)),
    };
    // `addContext tel`: each entry is an `addContext (String, Dom Type)`, a
    // fresh name that is `setNotInScope`.
    let mut extra: Vec<AName> = Vec::with_capacity(tel.len());
    for en in &tel.entries {
        let s = agda_utils::resolve(en.name).to_string();
        let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
        if s != "_" {
            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
        }
        extra.push(x);
    }
    let mut rows = Vec::with_capacity(types.len());
    for (f, t) in fields.iter().zip(types) {
        // `nameConcrete . qnameName . unDom`.
        let x = tc.st.terms.qname(*f.un_arg()).name.concrete.to_string();
        let d = site.print(&mut tc, opts, ps, &extra, t)?;
        rows.push((x, text(":").beside_sp(d)));
    }
    Ok(Ok(rows))
}

/// `getModuleContents norm mm` (`BasicOps.hs:1487`): the module's exported
/// modules, and its exported names that have a definition, with their types
/// (`instantiateDef`, then `normalForm`).
fn module_contents(
    st: &mut TCState,
    site: Site<'_>,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    mm: Option<ModuleName>,
) -> TCM<(Vec<String>, Vec<(String, Doc)>)> {
    let scope = site.scope();
    // `getCurrentScope` / `getNamedScope . amodName`.
    let m = mm.unwrap_or_else(|| scope.current.clone());
    let Some(mod_scope) = scope.modules.get(&m) else {
        return Err(ni("the contents of a module whose scope was not recorded"));
    };
    let modules: Vec<String> = mod_scope
        .exported_names_in_scope::<agda_syntax::abstract_syntax::name::AbstractModule>()
        .keys()
        .map(|x| x.to_string())
        .collect();
    let names = mod_scope.exported_names_in_scope::<agda_syntax::abstract_syntax::name::AbstractName>();
    let xns: Vec<(String, a::QName)> = names
        .iter()
        .flat_map(|(x, ns)| ns.iter().map(move |n| (x.to_string(), n.name.clone())))
        .collect();
    let mut tc = Tc::new(st);
    let mut rows = Vec::new();
    for (x, n) in xns {
        // `getConstInfo' (anameName n)`: `Left` (no definition, e.g. a
        // pattern synonym) is skipped.
        let q = tc.st.terms.intern_qname(n.clone());
        let Some(ty) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
            continue;
        };
        let t = site.run(&mut tc, &[], |tc| {
            // `instantiateDef d`: `d \`apply\` vs`, `vs <- freeVarsToApply
            // (defName d)` — the module parameters the current context
            // already binds.
            let vs = crate::rules::decl::free_vars_to_apply(tc, &n)?;
            let mut args = Vec::with_capacity(vs.len());
            for e in &vs {
                let Some(v) = e.is_apply() else {
                    return crate::monad::base::impossible();
                };
                args.push(v);
            }
            let Some(ty) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ty, &args) else {
                return Err(ni("instantiateDef on a type with fewer arguments than the module has parameters"));
            };
            normal_form(tc, norm, ty.term)
        })?;
        let d = site.print(&mut tc, opts, ps, &[], t)?;
        rows.push((x, text(":").beside_sp(d)));
    }
    Ok((modules, rows))
}
