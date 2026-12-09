//! Mirrors the top-level and evaluation commands of
//! `Agda.Interaction.BasicOps`: `atTopLevel` with `typeInCurrent`
//! (`Cmd_infer_toplevel`) and `computeInCurrent`/`showComputed`
//! (`Cmd_compute_toplevel`, and `Cmd_compute` in a hole).
//!
//! # What refuses
//!
//! * `Cmd_show_module_contents_toplevel` in a top-level module with
//!   parameters (its extra context assumes an empty base).
//! * `HeadCompute`'s `reduceB` is `reduce` here, which is the same term.
//! * (`typeInCurrent`'s `wakeIrrelevantVars` is ported, as in
//!   [`super::context::GoalPrinter::type_in_meta`]).

use std::rc::Rc;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::pretty::{text, vcat, Doc, Pretty};
use agda_syntax::common::{InteractionId, MetaId};
use agda_syntax::literal::Literal;
use agda_syntax::scope::base::ScopeInfo;
use rustc_hash::FxHashMap;

use super::abs_to_con::AbsToCon;
use super::goals::{
    a2c_builtins_of, a2c_in_meta, meta_env, normal_form, reify_term_in_meta, with_meta_info,
    PrintState, Rewrite,
};
use super::reify::{PrintOptions, Reifier};
use crate::monad::base::{AbstractMode, AllowedReductions, TCErr, Tc, TCM};
use crate::monad::state::TCState;
use crate::syntax_internal::TermId;

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// `ComputeMode`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComputeMode {
    DefaultCompute,
    HeadCompute,
    IgnoreAbstract,
    UseShowInstance,
}

impl ComputeMode {
    /// `computeIgnoreAbstract`.
    fn ignore_abstract(self) -> bool {
        self == ComputeMode::IgnoreAbstract
    }
}

/// `computeWrapInput cmode s`.
pub fn compute_wrap_input(cmode: ComputeMode, s: &str) -> String {
    match cmode {
        ComputeMode::UseShowInstance => format!("show ({s})"),
        _ => s.to_owned(),
    }
}

/// `withComputeIgnoreAbstract cmode`: `allowNonTerminatingReductions .
/// ignoreAbstractMode` when the mode asks for it.
fn with_compute_ignore_abstract<R>(
    tc: &mut Tc<'_>,
    cmode: ComputeMode,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !cmode.ignore_abstract() {
        return k(tc);
    }
    tc.scoped(
        |e| {
            e.allowed_reductions = e.allowed_reductions.union(AllowedReductions::NON_TERMINATING);
            std::rc::Rc::make_mut(&mut e.cold).abstract_mode = AbstractMode::IgnoreAbstractMode;
        },
        k,
    )
}

/// `evalInCurrent cmode e`, up to the `reify`: `inferExpr`, `reduceB`, and
/// `normalise` unless `HeadCompute`.
fn eval_in_current(tc: &mut Tc<'_>, cmode: ComputeMode, e: &a::Expr) -> TCM<TermId> {
    let (v, _) = crate::rules::term::infer_expr(tc, e)?;
    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
    crate::interaction::goals::watch_copatterns(tc, |tc| {
        let v = crate::reduce::reduce(tc, v)?;
        if cmode == ComputeMode::HeadCompute {
            Ok(v)
        } else {
            crate::reduce::normalise_display(tc, v)
        }
    })
}

/// `showComputed cmode e`.
fn show_computed(cmode: ComputeMode, e: &a::Expr, pretty: impl FnOnce(&a::Expr) -> TCM<Doc>) -> TCM<Doc> {
    if cmode == ComputeMode::UseShowInstance {
        let mut x = e;
        while let a::Expr::ScopedExpr(s) = x {
            x = &s.expr;
        }
        return match x {
            a::Expr::Lit(l) => match &l.literal {
                Literal::LitString(s) => Ok(text(s.to_string())),
                _ => Ok(vcat([
                    text("Expected applying `show` to the given value to produce a string literal, but got:"),
                    pretty(e)?,
                ])),
            },
            _ => Ok(vcat([
                text("Expected applying `show` to the given value to produce a string literal, but got:"),
                pretty(e)?,
            ])),
        };
    }
    pretty(e)
}

/// The top level of the loaded module: its inside scope and its name.
pub struct TopLevel {
    pub scope: Rc<ScopeInfo>,
}

/// `atTopLevel m`: run `k` inside the top-level module, in concrete mode,
/// with the module's scope.
pub(crate) fn at_top_level<R>(
    tc: &mut Tc<'_>,
    top: &TopLevel,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let mname = top.scope.current.clone();
    let mid = tc.st.side.intern_module(mname);
    // `tel <- lookupSection current`; `addContext gamma`.
    if !tc.st.lookup_section(mid).entries.is_empty() {
        return Err(ni("a top-level command in a module with parameters (atTopLevel's addContext)"));
    }
    let scope = top.scope.clone();
    tc.scoped(
        |e| {
            e.context = crate::monad::context::Context::empty();
            e.vars = None;
            let c = std::rc::Rc::make_mut(&mut e.cold);
            c.current_module = Some(mid);
            // `inConcreteMode`.
            c.abstract_mode = AbstractMode::ConcreteMode;
        },
        |tc| {
            crate::rules::term::set_scope(tc, &scope);
            k(tc)
        },
    )
}

/// `atTopLevel m` in full: [`at_top_level`] with the module's telescope in
/// the context (`addContext gamma`), its variables named by the scope's
/// non-let locals (`BasicOps.hs:1372-1386`, issues #2552, #2371).  `k` gets
/// the names, outermost first.
pub(crate) fn at_top_level_params<R>(
    tc: &mut Tc<'_>,
    top: &TopLevel,
    k: impl FnOnce(&mut Tc<'_>, Vec<a::name::Name>) -> TCM<R>,
) -> TCM<R> {
    use agda_syntax::scope::base::BindingSource;
    let mname = top.scope.current.clone();
    let mid = tc.st.side.intern_module(mname);
    let tel = tc.st.lookup_section(mid);
    if tel.entries.is_empty() {
        return at_top_level(tc, top, |tc| k(tc, Vec::new()));
    }
    // `names = map localVar $ filter ((LetBound /=) . localBindingSource) $
    // map snd $ reverse $ scope ^. scopeLocals`.
    let names: Vec<a::name::Name> = top
        .scope
        .locals
        .iter()
        .rev()
        .filter(|(_, lv)| lv.binding_source != BindingSource::LetBound)
        .map(|(_, lv)| lv.var.clone())
        .collect();
    // `zipWithSameLen … names types`, `__IMPOSSIBLE__` on a mismatch.
    if names.len() != tel.entries.len() {
        return Err(ni("atTopLevel: the scope's locals do not line up with the module telescope (__IMPOSSIBLE__)"));
    }
    // `addContext gamma`, entered as the context the section was added in:
    // the section's own checkpoint (`stModuleCheckpoints`), so that
    // `moduleParamsToApply` of this module and of every module nested in it
    // is the identity on these variables rather than a weakening from a
    // fresh branch of the checkpoint tree.  A top-level module's telescope
    // is the whole context its section was added in.
    let Some(cp) = tc.st.get_section(mid).map(|s| s.checkpoint) else {
        return Err(ni("atTopLevel: the top-level module has no section (__IMPOSSIBLE__)"));
    };
    if cp == crate::monad::base::CheckpointId::ROOT {
        return Err(ni("atTopLevel: a parameterised top-level module whose section has the root checkpoint"));
    }
    let mut cx = crate::monad::context::Context::empty();
    let mut vars = None;
    for (x, en) in names.iter().zip(tel.entries.iter()) {
        cx.push(crate::monad::context::CxEntry { name: en.name, dom: en.dom });
        // Each variable bound to its local's name, so that the elaborator
        // resolves it.
        let info = tc.st.terms.dom(en.dom).info;
        let modality = tc.st.terms.arg_info(info).modality.clone();
        vars = Some(crate::rules::VarStack::push(
            &vars,
            crate::rules::VarEntry::Bound { name: Some(x.id), modality },
        ));
    }
    let scope = top.scope.clone();
    tc.scoped(
        |e| {
            e.context = cx;
            e.current_checkpoint = cp;
            e.vars = vars;
            let c = std::rc::Rc::make_mut(&mut e.cold);
            c.current_module = Some(mid);
            // `inConcreteMode`.
            c.abstract_mode = AbstractMode::ConcreteMode;
        },
        |tc| {
            crate::rules::term::set_scope(tc, &scope);
            k(tc, names)
        },
    )
}

/// Reify `v`, a term of the top level under `ctx`, a context the top level
/// was extended with (`addContext`), outermost first, and print it in the
/// top-level scope.
pub(crate) fn print_top_in(
    tc: &mut Tc<'_>,
    top: &TopLevel,
    opts: PrintOptions,
    ps: &mut PrintState,
    ctx: Vec<agda_syntax::abstract_syntax::name::Name>,
    v: TermId,
) -> TCM<a::Expr> {
    let base_ctx_len = ctx.len();
    let mname = top.scope.current.clone();
    let module = Some(tc.st.side.intern_module(mname));
    let iis: FxHashMap<MetaId, InteractionId> = super::goals::interaction_metas(tc.st);
    let display_origins = tc
        .st.printing.display_origins.clone();
    let supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let cp = tc.env.current_checkpoint;
    let mut r = Reifier {
        tc,
        ctx,
        opts,
        supply,
        scope: top.scope.clone(),
        interaction_of: iis,
        module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
            let mname = tc.st.terms.qname(x).module_name.clone();
            let mid = tc.st.side.intern_module(mname);
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).current_module = module,
                |tc| crate::rules::decl::get_module_free_vars(tc, mid),
            )
        }),
        base_ctx_len,
        base_checkpoint: cp,
        display_origins,
        let_folds: Vec::new(),
        metas_bare: false,
        register_bare_metas: false,
        printing_pattern_lambdas: Vec::new(),
        domain_free_pi: false,
        underscore_binders: 0,
    };
    let e = r.reify_term(true, v, 0);
    ps.supply = std::mem::replace(
        &mut r.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        ),
    );
    e
}

/// `prettyATop e` in the top-level scope, with `taken` the names of a
/// context the top level was extended with.
pub(crate) fn a2c_top_in(
    st: &TCState,
    top: &TopLevel,
    opts: PrintOptions,
    ps: &mut PrintState,
    taken: Vec<agda_syntax::abstract_syntax::name::Name>,
    e: &a::Expr,
) -> TCM<Doc> {
    let mut a2c = AbsToCon::make_env(
        top.scope.clone(),
        taken,
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.def_site_files = ps.def_site_files.clone();
    a2c.meta_base = st.display.as_deref().map_or(0, |d| d.meta_base) as u64;
    Ok(a2c.expr_top(e)?.pretty())
}

/// `Cmd_infer_toplevel norm`: `typeInCurrent norm e` at the top level,
/// printed (`prettyInferredType`).
pub fn infer_toplevel(
    st: &mut TCState,
    top: &TopLevel,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    e: &a::Expr,
) -> TCM<Doc> {
    let mut tc = Tc::new(st);
    let (ae, names) = at_top_level_params(&mut tc, top, |tc, names| {
        // `(_,t) <- wakeIrrelevantVars $ inferExpr e`.
        // A record constructor's type is `telePi_ ftel …` (`Rules/Record.hs:
        // 152`, `telescope::tele_pi_abs`): every field binds by name, `(A :
        // Set₁) → R` (`test/interaction/Issue8625`).
        let (_, t) = crate::rules::modality::wake_irrelevant_vars(tc, |tc| crate::rules::term::infer_expr(tc, e))?;
        let t = normal_form(tc, norm, t.term)?;
        Ok((print_top_in(tc, top, opts, ps, names.clone(), t)?, names))
    })?;
    a2c_top_in(st, top, opts, ps, names, &ae)
}

/// `Cmd_compute_toplevel cmode`: `computeInCurrent cmode e` at the top level,
/// printed (`prettyNormalForm`: `atTopLevel $ withComputeIgnoreAbstract cmode
/// $ showComputed cmode`).
pub fn compute_toplevel(
    st: &mut TCState,
    top: &TopLevel,
    cmode: ComputeMode,
    opts: PrintOptions,
    ps: &mut PrintState,
    e: &a::Expr,
) -> TCM<Doc> {
    let mut tc = Tc::new(st);
    let (ae, names) = at_top_level_params(&mut tc, top, |tc, names| {
        with_compute_ignore_abstract(tc, cmode, |tc| {
            let v = eval_in_current(tc, cmode, e)?;
            Ok((print_top_in(tc, top, opts, ps, names.clone(), v)?, names))
        })
    })?;
    show_computed(cmode, &ae, |e| a2c_top_in(st, top, opts, ps, names, e))
}

/// `Cmd_compute cmode ii`: `withInteractionId ii $ computeInCurrent cmode e`,
/// printed by `showComputed` in the hole.
#[allow(clippy::too_many_arguments)]
pub fn compute_in_meta(
    st: &mut TCState,
    m: MetaId,
    cmode: ComputeMode,
    opts: PrintOptions,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
    new_points: &[agda_syntax::position::Range],
    e: &a::Expr,
) -> TCM<Doc> {
    let mut env = meta_env(st, m, ps, iis)?;
    let mut tc = Tc::new(st);
    let scope = env.scope.clone();
    let v = with_meta_info(&mut tc, &env, |tc| {
        crate::rules::term::set_scope(tc, &scope);
        crate::meta_vars::register_interaction_points(tc, new_points);
        with_compute_ignore_abstract(tc, cmode, |tc| eval_in_current(tc, cmode, e))
    })?;
    env.iis = super::goals::interaction_metas(tc.st);
    let ae = reify_term_in_meta(&mut tc, &env, opts, ps, v)?;
    show_computed(cmode, &ae, |e| Ok(a2c_in_meta(st, &env, opts, ps, e)?.pretty()))
}

#[allow(dead_code)]
fn _unused(_: Rewrite) {}
