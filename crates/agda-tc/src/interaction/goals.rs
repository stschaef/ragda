//! Mirrors the goal half of `Agda.Interaction.BasicOps`: `getGoals`,
//! `typeOfMetaMI`, `typesOfVisibleMetas`, `typesOfHiddenMetas` and
//! `prettyGoals` — what `Cmd_metas` puts in the `*All Goals*` buffer.
//!
//! # Deviation from the Haskell original
//!
//! * `withMetaInfo` re-enters the meta's closure.  This port's closures do
//!   not carry the scope or the abstract names of the context, so they come
//!   from [`DisplaySites`](crate::monad::state::DisplaySites), which an
//!   interaction load turns on.  A meta with no recorded site cannot be
//!   printed and refuses.
//! * The hidden metas are printed `AsIs`, where upstream uses `Simplified`
//!   (`getGoals = getGoals' AsIs Simplified`).  This port has no `simplify`,
//!   so a hidden meta whose type upstream would simplify prints unsimplified.
//!   That is a mismatch in the transcript, never a wrong verdict.

use std::rc::Rc;

use agda_syntax::abstract_syntax::{self as a, name::Name as AName};
use agda_syntax::common::pretty::{nest, render, sep, text, Doc, Pretty};
use agda_syntax::common::{InteractionId, MetaId, NameId, ProblemId};
use agda_syntax::concrete::name::Name as CName;
use agda_syntax::scope::base::ScopeInfo;
use rustc_hash::FxHashMap;

use super::abs_to_con::{A2cBuiltins, AbsToCon};
use super::reify::{PrintOptions, Reifier};
use crate::monad::base::{Judgement, MetaInstantiation, TCErr, Tc, TCM};
use crate::monad::state::TCState;

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// The per-session printing state that upstream keeps in the `TCState`:
/// `stConcreteNames`, and the name supply `reify` mints from.
pub struct PrintState {
    pub concrete_names: FxHashMap<NameId, Vec<CName>>,
    pub supply: agda_syntax::abstract_syntax::name::NameIdSupply,
    /// Error rendering (`crate::error_pretty`): the name a context entry with
    /// no elaborator name was given, by its domain, so that the same
    /// variable is the same `Name` at every printing site (as upstream's
    /// context entry is).
    pub binder_names: FxHashMap<(crate::syntax_internal::DomId, agda_utils::Symbol), AName>,
    /// Goal printing ([`context_names`]): the `Name` of a binder the checker
    /// inserted, by its variable-stack node (address, kept alive by the
    /// entry) and spelling, so that every goal under it sees one `Name`.
    pub inserted_binder_names:
        FxHashMap<(usize, agda_utils::Symbol), (Rc<crate::rules::VarStack>, AName)>,
    /// [`AbsToCon::def_site_files`] for the interaction printers.
    pub def_site_files: Option<crate::interaction::abs_to_con::DefSiteFiles>,
    /// [`context_names`]: the binding site of each elaborator name found
    /// among a printing site's scope locals, for the same variable at a site
    /// whose scope does not have it (an error's frame), where it is that
    /// same `Name` upstream, `nameBindingSite` included.
    pub binding_sites: FxHashMap<NameId, agda_syntax::position::Range>,
}

impl Default for PrintState {
    fn default() -> PrintState {
        PrintState {
            concrete_names: FxHashMap::default(),
            binder_names: FxHashMap::default(),
            inserted_binder_names: FxHashMap::default(),
            def_site_files: None,
            binding_sites: FxHashMap::default(),
            // A name space of its own, disjoint from the scope checker's
            // (`ModuleNameHash::NONE`) and the type checker's
            // (`TC_NAME_SPACE`): a printing name must never compare equal to
            // a real one.
            supply: agda_syntax::abstract_syntax::name::NameIdSupply::new(
                agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
            ),
        }
    }
}

/// `Goals`, rendered: what `prettyGoals` prints, one entry per goal.
pub struct RenderedGoals {
    /// `?n : A`, in interaction-point order.
    pub visible: Vec<agda_syntax::common::pretty::AnnText>,
    /// `_n : A [ at r ]`, in meta order.
    pub hidden: Vec<agda_syntax::common::pretty::AnnText>,
    /// The visible goals' interaction ids and types alone (`None` for a
    /// `JustSort`), for the JSON encoding of `OfType i a`.
    pub visible_types: Vec<(u32, Option<String>)>,
}

/// `isInteractionMeta`, as a table.
pub fn interaction_metas(st: &TCState) -> FxHashMap<MetaId, InteractionId> {
    st.interaction_points()
        .filter(|(_, ip)| !ip.solved)
        .filter_map(|(ii, ip)| ip.meta.map(|m| (m, InteractionId(ii.0 as i64 as _))))
        .collect()
}

/// May the non-interaction meta `m` be printed by its number (`_8`)?
///
/// Only a meta of the loaded module (an import's is numbered in that
/// module's own count, which this port does not keep), and only while the
/// module's numbering is known to be upstream's
/// ([`TCState::meta_numbers_in_sync`]).  The earlier guard, a meta made in
/// the loaded file's own text, is gone: its three known disagreements
/// (Issue7639's `let` pattern, Issue5700's macro, ElaborateGive) number as
/// `agda` 2.9.0 does now, and so does every goal list of `test/interaction`
/// with the guard lifted (2026-12).
pub fn meta_number_printable(st: &TCState, m: MetaId) -> bool {
    st.meta_numbers_in_sync() && m.id >= meta_number_base(st)
}

/// The first slot of the loaded module's metas: a meta prints as its slot
/// less this ([`PrintSites::meta_numbers_base`](crate::monad::state::PrintSites)).
pub fn meta_number_base(st: &TCState) -> u64 {
    st.printing
        .meta_numbers_base
        .unwrap_or_else(|| st.display.as_deref().map_or(0, |d| d.meta_base as u64))
}

/// `getGoals` followed by `prettyGoals`.
pub fn render_goals(
    st: &mut TCState,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<RenderedGoals> {
    render_goals_with(st, Rewrite::AsIs, opts, ps)
}

/// `getGoals' norm (max Simplified norm)` (`BasicOps.hs:849`, as
/// `Cmd_metas norm` calls it) followed by `prettyGoals`: the visible goals
/// rewritten by `norm`, the hidden ones at least simplified.
pub fn render_goals_with(
    st: &mut TCState,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<RenderedGoals> {
    let hidden_norm = match norm {
        Rewrite::Normalised => Rewrite::Normalised,
        _ => Rewrite::Simplified,
    };
    let iis = interaction_metas(st);
    // `getInteractionIdsAndMetas`: unsolved points that have a meta, by
    // interaction id.
    let mut visible_ids: Vec<(InteractionId, MetaId)> = st
        .interaction_points()
        .filter(|(_, ip)| !ip.solved)
        .filter_map(|(ii, ip)| ip.meta.map(|m| (InteractionId(ii.0 as _), m)))
        .collect();
    visible_ids.sort_by_key(|(ii, _)| ii.0);
    let mut visible = Vec::with_capacity(visible_ids.len());
    let mut visible_types = Vec::with_capacity(visible_ids.len());
    for (ii, m) in visible_ids {
        let (_, ty) = type_of_meta(st, m, norm, opts, ps, &iis)?;
        // `C.QuestionMark`: `hlSymbol "?" <> text (show n)`.
        let head = agda_syntax::common::pretty::hl_symbol(text("?")).beside(text(ii.0.to_string()));
        visible_types.push((ii.0 as u32, ty.as_ref().map(render)));
        visible.push(agda_syntax::common::pretty::AnnText::of_doc(&of_type(head, ty)));
    }
    // `typesOfHiddenMetas`: open metas that are not interaction metas and
    // have no twin; `OpenMeta` only (a `BlockedConst` or a postponed problem
    // is not a hidden goal).
    let mut hidden_ids: Vec<MetaId> = Vec::new();
    // `stOpenMetaStore` is this module's: the cone's metas are not goals
    // (an import with one open is refused before this runs).
    let base = st.display.as_deref().map_or(0, |d| d.meta_base);
    for i in base..st.meta_count() {
        let m = MetaId::new(i as u64, agda_syntax::top_level_module_name::ModuleNameHash::NONE);
        let mv = st.meta(m);
        if mv.twin.is_some() {
            continue;
        }
        if matches!(mv.instantiation, MetaInstantiation::OpenMeta(_)) && !iis.contains_key(&m) {
            hidden_ids.push(m);
        }
    }
    // A hidden goal is printed by its number, `_8`, and upstream numbers
    // metas in creation order: a number is printed only under
    // [`meta_number_printable`]'s guards.  Silence is the allowed answer
    // otherwise.
    if !hidden_ids.iter().all(|m| meta_number_printable(st, *m)) {
        return Err(ni(
            "listing unsolved non-interaction metas, whose numbers this port does not reproduce",
        ));
    }
    let mut hidden = Vec::with_capacity(hidden_ids.len());
    for m in hidden_ids {
        // `getGoals = getGoals' AsIs Simplified` (`BasicOps.hs:844`): the
        // hidden goals are simplified, the visible ones printed as is.
        let (name, ty) = type_of_meta(st, m, hidden_norm, opts, ps, &iis)?;
        // A meta made under a frame whose range this port does not compute
        // (`CallRange::Unknown`) has no position to print.
        if st.meta(m).info.range.is_unknown() {
            return Err(ni("printing the position of a meta whose range this port does not compute"));
        }
        let range = st.side.range(st.meta(m).info.range).clone();
        let d = match ty {
            Some(ty) => of_type(text(name), Some(ty)),
            None => of_type(text(name), None),
        };
        // `d <+> "[ at" <+> pretty r <+> "]"`, one document: the range takes
        // part in deciding whether `d`'s `sep` fits on the line.
        let doc = d
            .beside_sp(text("[ at"))
            .beside_sp(agda_syntax::common::pretty::Pretty::pretty(&range))
            .beside_sp(text("]"));
        hidden.push(agda_syntax::common::pretty::AnnText::of_doc(&doc));
    }
    Ok(RenderedGoals { visible, hidden, visible_types })
}

/// `pretty (OfType e t) = bin (pretty e) ":" (pretty t)`, with
/// `bin a op b = sep [a, nest 2 $ op <+> b]`; `JustSort e` is `"Sort" <+> e`.
fn of_type(head: Doc, ty: Option<Doc>) -> Doc {
    match ty {
        Some(t) => sep([head, nest(2, text(":").beside_sp(t))]),
        None => text("Sort").beside_sp(head),
    }
}

/// `typeOfMetaMI norm m`, rendered: the meta's printed name and its type
/// (`None` for an `IsSort` meta, which is `JustSort`).
fn type_of_meta(
    st: &mut TCState,
    m: MetaId,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<(String, Option<Doc>)> {
    let mv = st.meta(m).clone();
    let suggestion = st.meta_suggestion(m);
    let meta_base = meta_number_base(st);
    let name = super::abs_to_con::named_meta(suggestion, m.id.saturating_sub(meta_base));
    if matches!(mv.judgement, Judgement::IsSort { .. }) {
        return Ok((name, None));
    }
    let doc = type_of_meta_doc(st, m, norm, opts, ps, iis)?;
    Ok((name, Some(doc)))
}

/// `typeOfMetaMI norm m`'s type, printed (`prettyATop`).
pub(crate) fn type_of_meta_doc(
    st: &mut TCState,
    m: MetaId,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<Doc> {
    let env = meta_env(st, m, ps, iis)?;
    let ty = env.teletype.ty.term;
    let e = reify_in_meta(st, &env, opts, ps, norm, ty)?;
    let ce = a2c_in_meta(st, &env, opts, ps, &e)?;
    Ok(ce.pretty())
}

/// `Rewrite`: how far a printed type is normalised first (`normalForm`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rewrite {
    AsIs,
    Instantiated,
    HeadNormal,
    Simplified,
    Normalised,
}

/// What printing in a meta's closure needs: upstream's `withMetaInfo`,
/// plus the abstract names of the context (see the module docs).
#[derive(Clone)]
pub(crate) struct MetaEnv {
    pub m: MetaId,
    /// The closure's context and checkpoint: the meta's own (`mvInfo`), or
    /// a constraint's (`theConstraint`'s `clEnv`, see
    /// [`render_unsolved_constraints`]).
    pub context: crate::monad::base::ContextId,
    pub checkpoint: crate::monad::base::CheckpointId,
    pub scope: Rc<ScopeInfo>,
    pub site: crate::monad::state::MetaSite,
    /// The context's abstract names, outermost first.
    pub ctx: Vec<AName>,
    /// Whether [`MetaEnv::ctx`] is the elaborator's own variable stack, entry
    /// for entry.  Otherwise the names are fresh, and which of them are in
    /// scope is not known.
    pub aligned: bool,
    pub teletype: crate::telescope::Teletype,
    pub meta_base: u64,
    pub display_origins: Vec<agda_syntax::abstract_syntax::name::ModuleName>,
    pub iis: FxHashMap<MetaId, InteractionId>,
    /// `eLetBindings`, in `Map.toAscList` order (by name).
    pub lets: Vec<MetaLet>,
    /// How many of [`MetaEnv::lets`] `tryReifyAsLetBinding` may fold to
    /// (`removeLetBindingsFrom x` lowers it while `x`'s value is printed).
    pub fold_upto: usize,
}

impl MetaEnv {
    /// `makeEnv`'s `takenVarNames`: `getContextNames' ++ Map.keys
    /// eLetBindings`.
    pub(crate) fn taken_names(&self) -> Vec<AName> {
        let mut v = self.ctx.clone();
        v.extend(self.lets.iter().map(|l| l.name.clone()));
        v
    }
}

/// A `let` in a meta's context.
#[derive(Clone)]
pub(crate) struct MetaLet {
    pub name: AName,
    /// The value and its type, in the meta's whole context.
    pub value: crate::syntax_internal::TermId,
    pub ty: crate::syntax_internal::TermId,
    /// The sort of [`MetaLet::ty`], raised likewise.
    pub ty_sort: crate::syntax_internal::SortId,
    pub modality: agda_syntax::common::Modality,
    pub instance: bool,
    /// `UserWritten` (a `let` the user wrote), as opposed to an inserted
    /// binding such as an as-pattern's, which is never folded.
    pub user_written: bool,
    /// The elaborator's own `letOrigin == Inserted` for the binding
    /// (`VarEntry::Let::inserted`).
    pub inserted: bool,
}

/// The `let`s of a meta's variable stack, with their scope names.
fn meta_lets(
    st: &mut TCState,
    site: &crate::monad::state::MetaSite,
    scope: &ScopeInfo,
) -> TCM<Vec<MetaLet>> {
    lets_of(st, &site.vars, scope)
}

/// The `let`s of a variable stack (`eLetBindings`), with their scope names,
/// in `Map.toAscList` order, each value and type in the stack's whole
/// context.
pub(crate) fn lets_of(
    st: &mut TCState,
    vars: &Option<Rc<crate::rules::VarStack>>,
    scope: &ScopeInfo,
) -> TCM<Vec<MetaLet>> {
    let mut out = Vec::new();
    let mut cur = vars.clone();
    // How many bound variables are inside the binding being looked at.
    let mut idx: u32 = 0;
    while let Some(n) = cur {
        match &n.entry {
            crate::rules::VarEntry::Bound { .. } => idx += 1,
            crate::rules::VarEntry::Let {
                name,
                value,
                ty,
                modality,
                instance,
                open_at,
                inserted,
            } => {
                // A checkpoint-relative binding (a flattened system's
                // `getOpen`) is not located by counting `Bound` entries,
                // so the raise below would be wrong for it.
                if open_at.is_some() {
                    return Err(ni("a let binding relative to a checkpoint (a flattened system)"));
                }
                let Some((_, lv)) = scope.locals.iter().find(|(_, lv)| lv.var.id == *name) else {
                    return Err(ni("a let binding whose name is not in the hole's scope"));
                };
                let user_written = matches!(
                    lv.binding_source,
                    agda_syntax::scope::base::BindingSource::LetBound
                );
                let (v, t) = (value.get(), ty.get());
                let value = crate::substitute::raise(
                    &mut st.terms,
                    crate::syntax_internal::Tier::Scratch,
                    idx,
                    v,
                );
                let ty = crate::substitute::raise(
                    &mut st.terms,
                    crate::syntax_internal::Tier::Scratch,
                    idx,
                    t.term,
                );
                let rho = crate::substitute::raise_s(&mut st.terms, idx);
                let ty_sort = crate::substitute::apply_subst_sort(
                    &mut st.terms,
                    crate::syntax_internal::Tier::Scratch,
                    rho,
                    t.sort,
                );
                out.push(MetaLet {
                    name: lv.var.clone(),
                    value,
                    ty,
                    ty_sort,
                    modality: modality.clone(),
                    instance: instance.is_some(),
                    user_written,
                    inserted: *inserted,
                });
            }
        }
        cur = n.parent.clone();
    }
    out.sort_by(|a, b| a.name.id.cmp(&b.name.id));
    Ok(out)
}

/// The [`MetaEnv`] of `m`, which must be a `HasType` meta.
pub(crate) fn meta_env(
    st: &mut TCState,
    m: MetaId,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<MetaEnv> {
    let mv = st.meta(m);
    let mut teletype = match &mv.judgement {
        Judgement::HasType { ty, .. } => ty.clone(),
        Judgement::IsSort { .. } => return Err(ni("printing in the closure of a sort meta")),
    };
    if let Some(perm) = st.meta_aux(mv.aux).and_then(|a| a.permutation.clone()) {
        // `getMetaTypeInContext` (`Monad/MetaVars.hs`): the type at the
        // creation context's arguments the permutation keeps,
        // `piApplyM (jMetaType) (permute (takeP n perm) ctxArgs)`.  A pruned
        // meta's telescope is its kept variables (and, past the context, the
        // arguments `killArgs` saw that are not context variables, which
        // stay in the type); read in the whole creation context `Γ`:
        //
        //   Γ ⊢ (Π extra → ty)[kept_j := var (perm j)]
        let full: Vec<crate::monad::context::CxEntry> = {
            let mut es = st.contexts.entries(mv.info.context);
            es.reverse();
            es
        };
        let n = full.len() as u32;
        let kc = perm.iter().take_while(|&&p| p < n).count();
        if perm[kc..].iter().any(|&p| p < n) || teletype.tel.entries.len() != perm.len() {
            return Err(ni(
                "printing the type of a meta whose permutation interleaves context and \
                 non-context arguments",
            ));
        }
        let extra = crate::syntax_internal::Tele { entries: teletype.tel.entries[kc..].to_vec() };
        let ty_ext = crate::telescope::tele_pi(
            &mut st.terms,
            crate::syntax_internal::Tier::Scratch,
            &extra,
            teletype.ty,
        );
        let mut kept: Vec<crate::syntax_internal::TermId> = Vec::with_capacity(kc);
        for &p in perm[..kc].iter() {
            kept.push(st.terms.var(crate::syntax_internal::Tier::Scratch, n - 1 - p, &[]));
        }
        kept.reverse();
        let rho = crate::substitute::parallel_s(&mut st.terms, &kept);
        teletype.ty = crate::substitute::apply_subst_type(
            &mut st.terms,
            crate::syntax_internal::Tier::Scratch,
            rho,
            ty_ext,
        );
        teletype.tel = crate::syntax_internal::Tele {
            entries: full
                .iter()
                .map(|e| crate::syntax_internal::TeleEntry { name: e.name, dom: e.dom })
                .collect(),
        };
    }
    let meta_base = crate::interaction::goals::meta_number_base(st);
    let display_origins = st.printing.display_origins.clone();
    let (scope, site, ctx, aligned) = meta_site_names_aligned(st, m, &teletype, ps)?;
    // See `ColdEnv::in_flattened_def`: upstream's context there keeps the
    // ambient variables' own names and binds a refined one as `x = v`.
    if site.cold.in_flattened_def {
        return Err(ni(
            "printing in the context of a definition checked with its ambient context \
             flattened into the patterns (the context's names and refined variables are \
             not upstream's)",
        ));
    }
    let lets = meta_lets(st, &site, &scope)?;
    if !lets.is_empty() && !aligned {
        return Err(ni(
            "printing under a let binding in a context whose variable names were not recorded entry for entry",
        ));
    }
    let fold_upto = lets.len();
    let (context, checkpoint) = {
        let mv = st.meta(m);
        (mv.info.context, mv.info.checkpoint)
    };
    Ok(MetaEnv {
        m,
        context,
        checkpoint,
        scope,
        site,
        ctx,
        aligned,
        teletype,
        meta_base,
        display_origins,
        iis: iis.clone(),
        lets,
        fold_upto,
    })
}

/// `withMetaInfo`'s printing half: the scope and the context's abstract
/// names at `m`'s creation (see [`type_of_meta`]).
pub(crate) fn meta_site_names(
    st: &TCState,
    m: MetaId,
    teletype: &crate::telescope::Teletype,
    ps: &mut PrintState,
) -> TCM<(
    std::rc::Rc<ScopeInfo>,
    crate::monad::state::MetaSite,
    Vec<AName>,
)> {
    let (scope, site, ctx, _) = meta_site_names_aligned(st, m, teletype, ps)?;
    Ok((scope, site, ctx))
}

/// [`meta_site_names`], also saying whether the names are the elaborator's.
fn meta_site_names_aligned(
    st: &TCState,
    m: MetaId,
    teletype: &crate::telescope::Teletype,
    ps: &mut PrintState,
) -> TCM<(
    std::rc::Rc<ScopeInfo>,
    crate::monad::state::MetaSite,
    Vec<AName>,
    bool,
)> {
    let mv = st.meta(m);
    let (scope, site) = {
        let d = st
            .display
            .as_deref()
            .ok_or_else(|| ni("printing a goal without the interaction display table"))?;
        let scope = d
            .scope(mv.info.scope)
            .cloned()
            .ok_or_else(|| ni("printing a goal whose scope was not recorded"))?;
        let site = d
            .meta_sites
            .get(&m)
            .cloned()
            .ok_or_else(|| ni("printing a goal whose context was not recorded"))?;
        (scope, site)
    };
    let names: Vec<agda_utils::Symbol> = teletype.tel.entries.iter().map(|e| e.name).collect();
    let (ctx, aligned) = context_names(&scope, &site.vars, &names, ps);
    Ok((scope, site, ctx, aligned))
}

/// The context's abstract names, outermost first: the elaborator's own
/// names (and the scope's locals for them) when the variable stack `vars`
/// lines up with the context entry for entry, fresh names from the
/// entries' own `names` otherwise.  The `bool` says which.
pub(crate) fn context_names(
    scope: &ScopeInfo,
    vars: &Option<Rc<crate::rules::VarStack>>,
    names: &[agda_utils::Symbol],
    ps: &mut PrintState,
) -> (Vec<AName>, bool) {
    let tel = names;
    // The `Bound` nodes, outermost first, with their elaborator names.
    let nodes: Vec<(Option<NameId>, Rc<crate::rules::VarStack>)> = {
        let mut v = Vec::new();
        let mut cur = vars.clone();
        while let Some(n) = cur {
            if let crate::rules::VarEntry::Bound { name, .. } = &n.entry {
                v.push((*name, n.clone()));
            }
            cur = n.parent.clone();
        }
        v.reverse();
        v
    };
    let stack_names: Vec<Option<NameId>> = nodes.iter().map(|(n, _)| *n).collect();
    let aligned = stack_names.len() == tel.len();
    let mut ctx: Vec<AName> = Vec::with_capacity(tel.len());
    for (i, e) in tel.iter().enumerate() {
        let local = if aligned {
            stack_names[i].and_then(|id| {
                scope
                    .locals
                    .iter()
                    .find(|(_, lv)| lv.var.id == id)
                    .map(|(_, lv)| lv.var.clone())
            })
        } else {
            None
        };
        let x = match local {
            Some(x) => {
                ps.binding_sites.insert(x.id, x.binding_site.clone());
                x
            }
            None => {
                let s = agda_utils::resolve(*e).to_string();
                let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
                match aligned.then(|| stack_names[i]) {
                    Some(Some(id)) => {
                        // The elaborator's own name for this variable, which
                        // a scope local of the same id would also carry.
                        x.id = id;
                        // A variable the checker named itself for a
                        // with-function (`setNotInScope`, see
                        // `rules::def::context_names_for_with`).
                        if agda_syntax::scope::monad::is_not_in_scope_binder(id) {
                            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                        }
                        // Its binding site, as the scope checker bound it
                        // (upstream's context keeps the scope checker's
                        // `Name`).
                        if let Some(r) = ps
                            .binding_sites
                            .get(&id)
                            .cloned()
                            .or_else(|| agda_syntax::scope::monad::local_binding_site(id))
                        {
                            x.binding_site = r;
                        } else if !agda_syntax::scope::monad::is_not_in_scope_binder(id) {
                            agda_syntax::scope::monad::note_unknown_site_binder(id);
                        }
                    }
                    // `_` is a `NoName`, which is always in scope.
                    Some(None) if s == "_" => {}
                    Some(None) => {
                        // A binder the checker inserted itself: upstream
                        // names it from a `String` (`addContext (String,
                        // Dom Type)`), which is `setNotInScope`.
                        x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                        // That `Name` is made once, when the binder is
                        // pushed, and every meta under the binder shares
                        // it: `stConcreteNames` remembers the spelling it
                        // was first printed with (`toConcreteName`), and a
                        // later goal's `chooseName` avoids it
                        // (`test/interaction/Issue3678`: `B x₁`).  The
                        // variable-stack node is that binder's identity
                        // here; the entry holds the node, so its address
                        // is never reused while the name is remembered.
                        let node = &nodes[i].1;
                        let key = (Rc::as_ptr(node) as usize, *e);
                        match ps.inserted_binder_names.get(&key) {
                            Some((_, y)) => x = y.clone(),
                            None => {
                                ps.inserted_binder_names.insert(key, (node.clone(), x.clone()));
                            }
                        }
                    }
                    None => {}
                }
                x
            }
        };
        ctx.push(x);
    }
    (ctx, aligned)
}

/// [`context_names`] for a variable stack that does not line up with the
/// context entry for entry, matched by de Bruijn level instead
/// ([`VarStack::pos`](crate::rules::VarStack::pos), as reflection's
/// `getContextNames'` does in
/// [`Vars::from_context`](crate::reflection::to_abstract::Vars::from_context)).
///
/// A level with a `Bound` node is named as [`context_names`] names an
/// aligned entry.  A level with none is a binder the checker added to the
/// context without the elaborator (the conversion checker under a binder,
/// `insidePi`, a clause telescope entered with `addContext tel`): upstream
/// adds it as `addContext (String, Dom Type)`, a fresh name spelled by the
/// entry, `setNotInScope` (`Monad/Context.hs:494`).  `None` when the stack
/// does not describe this context (a level out of range, or two nodes at
/// one level).
///
/// The second component says, per level, whether the name is the
/// elaborator's.
pub(crate) fn context_names_by_level(
    scope: &ScopeInfo,
    vars: &Option<Rc<crate::rules::VarStack>>,
    names: &[agda_utils::Symbol],
    ps: &mut PrintState,
) -> Option<(Vec<AName>, Vec<bool>)> {
    let n = names.len();
    let mut by_level: Vec<Option<(Option<NameId>, Rc<crate::rules::VarStack>)>> = vec![None; n];
    let mut cur = vars.clone();
    while let Some(node) = cur {
        if let crate::rules::VarEntry::Bound { name, .. } = &node.entry {
            let p = node.pos as usize;
            if p >= n || by_level[p].is_some() {
                return None;
            }
            by_level[p] = Some((*name, node.clone()));
        }
        cur = node.parent.clone();
    }
    let mut ctx: Vec<AName> = Vec::with_capacity(n);
    let mut elab: Vec<bool> = Vec::with_capacity(n);
    for (l, e) in names.iter().enumerate() {
        let s = agda_utils::resolve(*e).to_string();
        match &by_level[l] {
            Some((Some(id), _)) => {
                let local = scope.locals.iter().find(|(_, lv)| lv.var.id == *id).map(|(_, lv)| lv.var.clone());
                let x = match local {
                    Some(x) => x,
                    None => {
                        let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
                        x.id = *id;
                        // See [`context_names`].
                        if agda_syntax::scope::monad::is_not_in_scope_binder(*id) {
                            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                        }
                        if let Some(r) = agda_syntax::scope::monad::local_binding_site(*id) {
                            x.binding_site = r;
                        } else if !agda_syntax::scope::monad::is_not_in_scope_binder(*id) {
                            agda_syntax::scope::monad::note_unknown_site_binder(*id);
                        }
                        x
                    }
                };
                ctx.push(x);
                elab.push(true);
            }
            Some((None, node)) => {
                let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
                if s != "_" {
                    x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                    let key = (Rc::as_ptr(node) as usize, *e);
                    match ps.inserted_binder_names.get(&key) {
                        Some((_, y)) => x = y.clone(),
                        None => {
                            ps.inserted_binder_names.insert(key, (node.clone(), x.clone()));
                        }
                    }
                }
                ctx.push(x);
                elab.push(false);
            }
            None => {
                // `underAbstraction`'s `realName` spells an unnamed (`_`)
                // binder `x` (`Monad/Context.hs:592`), a bare
                // `addContext (Dom Type)` leaves it `_`; which one added this
                // entry is not recorded.
                if s == "_" {
                    return None;
                }
                let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
                x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                ctx.push(x);
                elab.push(false);
            }
        }
    }
    Some((ctx, elab))
}

/// `withMetaInfo (getMetaInfo mv)`: run `k` in `m`'s context, checkpoint and
/// environment.
pub(crate) fn with_meta_info<R>(
    tc: &mut Tc<'_>,
    env: &MetaEnv,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let entries = tc.st.contexts.entries(env.context);
    if entries.len() != env.teletype.tel.entries.len() {
        return Err(ni("a meta whose type does not line up with its context"));
    }
    let mut cx = crate::monad::context::Context::empty();
    for en in entries.into_iter().rev() {
        cx.push(en);
    }
    let cp = env.checkpoint;
    let site = env.site.clone();
    tc.scoped(
        |e| {
            e.context = cx;
            e.current_checkpoint = cp;
            e.vars = site.vars.clone();
            e.cold = site.cold.clone();
        },
        k,
    )
}

/// `normalForm norm v`, after the `instantiateFull` (with its `etaOnce`) a
/// meta's type has been through upstream.
///
/// Upstream's `instantiateFull` is `instantiate' >=> recurse >=> etaOnce`
/// (`Reduce.hs:1629`), and a meta's type has been through it — the
/// signature it was read from was (`isType_`'s `instantiateFull`).  This
/// port's `instantiate_full` does not eta-contract, so the contraction a
/// goal type would carry is done here, at printing (`W (λ x → V x) x` is
/// shown as `W V x`; `scripts/interaction-oracle.sh` `RejGoalEtaContract`).
pub(crate) fn normal_form(
    tc: &mut Tc<'_>,
    norm: Rewrite,
    v: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    normal_form_(tc, norm, v, true)
}

/// [`normal_form`] of a meta's *solution*, which upstream has been through
/// `instantiateFull` (and so `etaOnce`) whatever its origin: no guard on
/// the eta-contraction (Mimer's `normaliseSolution`).
pub(crate) fn normal_form_solution(
    tc: &mut Tc<'_>,
    norm: Rewrite,
    v: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    normal_form_(tc, norm, v, false)
}

fn normal_form_(
    tc: &mut Tc<'_>,
    norm: Rewrite,
    v: crate::syntax_internal::TermId,
    guard: bool,
) -> TCM<crate::syntax_internal::TermId> {
    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
    let v0 = v;
    let v = crate::reflection::eta::eta_contract(tc, v)?;
    // Whether upstream's type went through `instantiateFull` (and so
    // `etaOnce`) depends on where it came from: a function's signature
    // does, a postulate's does not (`checkAxiom` never instantiates it).
    // A section's inserted lambda shows which: kept, it prints as the
    // section (`test/interaction/Issue3072`: `R (id C.∘_)` from a
    // postulate's type); contracted, as a partial application.  Not knowing
    // which, refuse when the contraction removed such a lambda.
    if guard && v != v0
        && !crate::conversion::syn_eq::syntactic_equal(tc, v, v0)?
        && contains_inserted_lambda(tc, v0)
    {
        return Err(ni(
            "printing a type in which eta-contraction would remove a section's inserted \
             lambda (whether upstream contracted it depends on the type's origin)",
        ));
    }
    // More generally: upstream contracts only what went through
    // `instantiateFull` (measured against agda 2.9.0: a goal under a
    // pattern or lambda bound by a dependent `Pi` is contracted, one at the
    // top of a signature, or under a non-dependent arrow, is not —
    // `test/interaction/Issue4160`'s `⊨ (λ {b} → G {b})`).  Where that
    // happened is not recorded here, so a contraction that shows (one not
    // inside a hidden argument) is refused.
    if guard && v != v0 && visible_contraction(tc, v0)? {
        return Err(ni(
            "printing a type with an eta-redex in a visible position (whether upstream's \
             instantiateFull contracted it depends on where the type came from)",
        ));
    }
    watch_copatterns(tc, |tc| match norm {
        Rewrite::AsIs | Rewrite::Instantiated => Ok(v),
        Rewrite::HeadNormal => crate::reduce::reduce(tc, v),
        Rewrite::Simplified => crate::reduce::simplify_display(tc, v),
        Rewrite::Normalised => crate::reduce::normalise_display(tc, v),
    })
}

/// Run a normalisation for display under [`DisplaySites::copattern_watch`],
/// refusing if it unfolded a clause upstream would have turned into
/// copatterns.  Without the display table (a batch run) it just runs `k`.
///
/// [`DisplaySites::copattern_watch`]: crate::monad::state::DisplaySites::copattern_watch
pub(crate) fn watch_copatterns<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let saved = match tc.st.display.as_deref_mut() {
        Some(d) => d.copattern_watch.replace(false),
        None => return k(tc),
    };
    let r = k(tc);
    let hit = tc
        .st
        .display
        .as_deref_mut()
        .and_then(|d| std::mem::replace(&mut d.copattern_watch, saved))
        == Some(true);
    if hit {
        // An enclosing watch must see it too.
        if let Some(d) = tc.st.display.as_deref_mut() {
            if d.copattern_watch.is_some() {
                d.copattern_watch = Some(true);
            }
        }
        r?;
        return Err(ni(
            "printing a normal form that unfolds a clause whose body is a record \
             expression that recordExpressionsToCopatterns would have translated \
             (revisitRecordPatternTranslation, Rules/Decl.hs:330, is not ported: agda \
             would not unfold it)",
        ));
    }
    r
}

/// Does `etaContract` contract a lambda or record constructor of `v` that is
/// not inside a hidden or instance argument?
fn visible_contraction(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<bool> {
    use crate::syntax_internal::{Elim, Term};
    let mut work = vec![(v, false)];
    while let Some((t, hidden)) = work.pop() {
        match tc.st.terms.view(t) {
            Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                if !hidden && matches!(tc.st.terms.view(t), Term::Con(..)) {
                    let c = crate::reflection::eta::eta_contract(tc, t)?;
                    if !matches!(tc.st.terms.view(c), Term::Con(..)) {
                        return Ok(true);
                    }
                }
                let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                for e in es {
                    match e {
                        Elim::Apply(i, u) => {
                            let vis = agda_syntax::common::visible(&tc.st.terms.arg_info(i).hiding);
                            work.push((u, hidden || !vis));
                        }
                        Elim::Proj(..) => {}
                        Elim::IApply(x, y, r) => work.extend([(x, hidden), (y, hidden), (r, hidden)]),
                    }
                }
            }
            Term::Lam(info, b) => {
                // A hidden lambda the checker inserted is dropped by
                // `toConcrete`'s `lamView` (#3238) unless `--show-implicit`,
                // so its contraction does not show (`test/interaction/
                // Issue3238`'s `(f ∘ g)`).
                let ai = tc.st.terms.arg_info(info);
                let inserted_hidden = ai.origin == agda_syntax::common::Origin::Inserted
                    && !agda_syntax::common::visible(&ai.hiding);
                if !hidden && !inserted_hidden {
                    let c = crate::reflection::eta::eta_contract(tc, t)?;
                    if !matches!(tc.st.terms.view(c), Term::Lam(..)) {
                        return Ok(true);
                    }
                }
                work.push((b.body, hidden));
            }
            Term::Pi(dom, cod) => {
                work.push((tc.st.terms.dom(dom).value, hidden));
                work.push((cod.body.term, hidden));
            }
            Term::DontCare(u) => work.push((u, hidden)),
            Term::Level(_) | Term::Sort(_) | Term::Lit(_) | Term::Dummy(..) => {}
        }
    }
    Ok(false)
}

/// Does `v` contain a visible lambda the checker inserted (a section's)?
fn contains_inserted_lambda(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> bool {
    use crate::syntax_internal::{Elim, Term};
    let mut work = vec![v];
    while let Some(t) = work.pop() {
        match tc.st.terms.view(t) {
            Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                for e in tc.st.terms.spine(t).iter() {
                    match *e {
                        Elim::Apply(_, u) => work.push(u),
                        Elim::Proj(..) => {}
                        Elim::IApply(x, y, r) => work.extend([x, y, r]),
                    }
                }
            }
            Term::Lam(info, b) => {
                let ai = tc.st.terms.arg_info(info);
                if ai.origin == agda_syntax::common::Origin::Inserted
                    && agda_syntax::common::visible(&ai.hiding)
                {
                    return true;
                }
                work.push(b.body);
            }
            Term::Pi(dom, cod) => {
                work.push(tc.st.terms.dom(dom).value);
                work.push(cod.body.term);
            }
            Term::DontCare(u) => work.push(u),
            Term::Level(l) => {
                for p in tc.st.terms.level_plus(l).iter() {
                    work.push(p.atom);
                }
            }
            Term::Sort(_) | Term::Lit(_) | Term::Dummy(..) => {}
        }
    }
    false
}

/// `reifyUnblocked =<< normalForm norm v`, for a `v` in `env`'s context.
pub(crate) fn reify_in_meta(
    st: &mut TCState,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    norm: Rewrite,
    v: crate::syntax_internal::TermId,
) -> TCM<a::Expr> {
    let mut tc = Tc::new(st);
    let v = with_meta_info(&mut tc, env, |tc| normal_form(tc, norm, v))?;
    reify_term_in_meta(&mut tc, env, opts, ps, v)
}

/// `reify v` in `env`'s context, for a `v` already normalised as wanted.
///
/// The reifier runs outside the meta's context: it keeps its own stack of
/// names (`base_ctx_len`), as the goal listing always has.
pub(crate) fn reify_term_in_meta(
    tc: &mut Tc<'_>,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    v: crate::syntax_internal::TermId,
) -> TCM<a::Expr> {
    reify_term_in_meta_with(tc, env, opts, ps, v, false)
}

/// [`reify_term_in_meta`], with `ePrintMetasBare` as given.
pub(crate) fn reify_term_in_meta_with(
    tc: &mut Tc<'_>,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    v: crate::syntax_internal::TermId,
    metas_bare: bool,
) -> TCM<a::Expr> {
    let module = env.site.module;
    let supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let mut r = Reifier {
        tc,
        ctx: env.ctx.clone(),
        opts,
        supply,
        scope: env.scope.clone(),
        interaction_of: env.iis.clone(),
        module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
            let mname = tc.st.terms.qname(x).module_name.clone();
            let mid = tc.st.side.intern_module(mname);
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).current_module = module,
                |tc| crate::rules::decl::get_module_free_vars(tc, mid),
            )
        }),
        base_ctx_len: env.ctx.len(),
        base_checkpoint: env.checkpoint,
        display_origins: env.display_origins.clone(),
        let_folds: env.lets[..env.fold_upto.min(env.lets.len())]
            .iter()
            // `LetBinding _ UserWritten body _`, `not $ isNoName name`.
            .filter(|l| {
                l.user_written
                    && !matches!(l.name.concrete, CName::NoName { .. })
                    && l.name.concrete.to_raw_name() != "_"
            })
            .map(|l| (l.value, l.name.clone()))
            .collect(),
        metas_bare,
        register_bare_metas: metas_bare,
        printing_pattern_lambdas: Vec::new(),
        domain_free_pi: false,
        underscore_binders: 0,
    };
    if std::env::var_os("RAGDA_REIFY_DEBUG").is_some() {
        eprintln!(
            "REIFYDEBUG _{} : {}",
            env.m.id,
            render(&crate::pretty::raw_term(&r.tc.st.terms, v))
        );
    }
    let e = r.reify_term(true, v, 0);
    ps.supply = std::mem::replace(
        &mut r.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        ),
    );
    e
}

/// `abstractToConcrete_ e` in `env`'s scope and context.
pub(crate) fn a2c_in_meta(
    st: &TCState,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    e: &a::Expr,
) -> TCM<agda_syntax::concrete::Expr> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken_names(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.def_site_files = ps.def_site_files.clone();
    a2c.meta_base = env.meta_base;
    a2c.expr_top(e)
}

/// `abstractToConcrete_ e` at the precedence of `env`'s scope (`toConcrete`
/// without a context, i.e. `prettyTCM` of an `A.Expr` under
/// `withInteractionId`), rather than at `TopCtx`.
pub(crate) fn a2c_in_meta_scope_prec(
    st: &TCState,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    e: &a::Expr,
) -> TCM<agda_syntax::concrete::Expr> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken_names(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.def_site_files = ps.def_site_files.clone();
    a2c.meta_base = env.meta_base;
    a2c.expr(e)
}

/// The builtins `makeEnv` looks up.
pub fn a2c_builtins_of(st: &TCState) -> A2cBuiltins {
    use agda_syntax::builtin::BuiltinId;
    let name = |b: BuiltinId| {
        crate::monad::builtin::get_builtin(st, b).and_then(|v| match st.terms.term(v) {
            crate::syntax_internal::Term::Def(q, _) => Some(st.terms.qname(q).clone()),
            crate::syntax_internal::Term::Con(c, _, _) => {
                Some(st.terms.qname(st.terms.con_head(c).name).clone())
            }
            _ => None,
        })
    };
    A2cBuiltins {
        from_nat: name(BuiltinId::BuiltinFromNat),
        from_string: name(BuiltinId::BuiltinFromString),
        from_neg: name(BuiltinId::BuiltinFromNeg),
        zero: name(BuiltinId::BuiltinZero),
        suc: name(BuiltinId::BuiltinSuc),
        sorts: crate::monad::builtin::infallible_sort_kit(st)
            .map(|k| {
                [k.prop, k.set, k.sset, k.propomega, k.setomega, k.ssetomega]
                    .iter()
                    .map(|q| st.terms.qname(*q).clone())
                    .collect()
            })
            .unwrap_or_default(),
    }
}

#[allow(dead_code)]
fn _unused(_: &Rc<ScopeInfo>, _: &a::Expr) {}

/// `solveInstantiatedGoals norm mii` (`InteractionTop.hs`): for every
/// interaction point whose meta is instantiated (and not just to another
/// meta), its solution, `normalForm norm`, reified with `ePrintMetasBare`,
/// `blankNotInScope`d and printed in the meta's closure
/// (`abstractToConcreteCtx TopCtx`).  `getSolvedInteractionPoints False
/// norm` runs over every point; `mii` only filters the answer.
pub fn solved_interaction_points(
    st: &mut TCState,
    norm: Rewrite,
    only: Option<InteractionId>,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Vec<(InteractionId, agda_syntax::concrete::Expr)>> {
    solved_points(st, norm, only, false, true, opts, ps)
}

/// `getSolvedInteractionPoints all norm` (`BasicOps.hs:894`), each solution
/// printed in its meta's closure; `metas_bare` is `ePrintMetasBare`.
///
/// With `all`, a point solved by another meta is kept (`isMeta && not all`
/// is what skips it).  It is printed only when that meta is itself an
/// interaction point (`?n`); a hidden meta's number is one this port does
/// not reproduce, so that refuses.
#[allow(clippy::too_many_arguments)]
fn solved_points(
    st: &mut TCState,
    norm: Rewrite,
    only: Option<InteractionId>,
    all: bool,
    metas_bare: bool,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Vec<(InteractionId, agda_syntax::concrete::Expr)>> {
    use agda_syntax::concrete::name::{LensInScope, NameInScope};
    let iis = interaction_metas(st);
    // `getInteractionIdsAndMetas`: in interaction-id order.
    let mut points: Vec<(InteractionId, MetaId)> = iis.iter().map(|(m, i)| (*i, *m)).collect();
    points.sort_by_key(|(i, _)| i.0);
    let mut out = Vec::new();
    for (ii, m) in points {
        if !matches!(st.meta(m).instantiation, MetaInstantiation::InstV(_)) {
            // `OpenMeta`, `BlockedConst`, `PostponedTypeCheckingProblem`:
            // `unsol`.
            continue;
        }
        // `isInteractionMeta` reads the state: a meta an earlier solution
        // turned into an interaction point (`ePrintMetasBare`) is one now.
        let iis = interaction_metas(st);
        let env = meta_env(st, m, ps, &iis)?;
        if !env.aligned {
            return Err(ni(
                "solving a goal whose context names are not the elaborator's (blankNotInScope needs their scope)",
            ));
        }
        let mut tc = Tc::new(st);
        // A point made while a signature's generalisable variables were
        // still packed into the `.GeneralizeTel` record: upstream's
        // generalisation re-creates such metas over the variables
        // themselves, which this port does not, so its solution would print
        // as a projection of that record (`_ ..generalizedField-A` for `A`,
        // `interaction/Issue4228`).
        if made_in_generalize_tel(&mut tc, &env)? {
            return Err(ni("printing the solution of a hole made inside a generalisation telescope"));
        }
        // `sol (MetaV m $ map Apply args)`: `instantiate`, and a meta solved
        // by a meta is skipped.
        let v = with_meta_info(&mut tc, &env, |tc| {
            let es = crate::telescope::tele_args(
                &mut tc.st.terms,
                crate::syntax_internal::Tier::Scratch,
                &env.teletype.tel,
            );
            let v = tc.st.terms.meta_v(crate::syntax_internal::Tier::Scratch, m, &es);
            let v = crate::reduce::instantiate(tc, v)?;
            if let crate::syntax_internal::Term::MetaV(m2, _) = tc.st.terms.view(v) {
                if !all {
                    return Ok(None);
                }
                if !iis.contains_key(&m2) {
                    return Err(ni(
                        "a goal solved by a hidden meta, whose number this port does not reproduce",
                    ));
                }
            }
            normal_form(tc, norm, v).map(Some)
        })?;
        let Some(v) = v else { continue };
        let e = reify_term_in_meta_with(&mut tc, &env, opts, ps, v, metas_bare)?;
        // `blankNotInScope`: the context and let names that are in scope.
        let bound: rustc_hash::FxHashSet<NameId> = env
            .ctx
            .iter()
            .chain(env.lets.iter().map(|l| &l.name))
            .filter(|x| x.concrete.is_in_scope() == NameInScope::InScope)
            .map(|x| x.id)
            .collect();
        let e = super::make_case::blank_expr(&bound, e)?;
        let ce = a2c_in_meta(st, &env, opts, ps, &e)?;
        out.push((ii, ce));
    }
    Ok(match only {
        Some(o) => out.into_iter().filter(|(i, _)| *i == o).collect(),
        None => out,
    })
}

/// Whether a context entry of `env`'s meta has the `.GeneralizeTel` record
/// type (see [`super::context::GoalPrinter::context_of_meta`]).
pub(crate) fn made_in_generalize_tel(tc: &mut Tc<'_>, env: &MetaEnv) -> TCM<bool> {
    for en in env.teletype.tel.entries.clone() {
        let a = tc.st.terms.dom(en.dom).value;
        let head = crate::reduce::reduce(tc, a)?;
        if let crate::syntax_internal::Term::Def(q, _) = tc.st.terms.view(head) {
            if tc.st.terms.qname(q).name.concrete.to_raw_name() == ".GeneralizeTel" {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `Cmd_constraints norm` (`InteractionTop.hs:519`): `Info_Constraints`
/// of `getConstraints norm` (`BasicOps.hs:750`), rendered (`EmacsTop.hs:180`,
/// `vcat $ map prettyTCM s`):
///
/// ```haskell
/// getConstraints norm = do
///     cs <- stripConstraintPids <$> M.getAllConstraints
///     cs <- forM cs \ c -> do cl <- reify =<< normalForm norm c; enterClosure cl abstractToConcrete_
///     ss <- mapM toOutputForm =<< getSolvedInteractionPoints True norm
///     return $ ss ++ cs
///   where toOutputForm (ii, mi, e) = … OutputForm noRange [] alwaysUnblock $ Assign m e
/// ```
///
/// Each solved point prints as `bin (pretty m) ":=" (pretty e)`, `m` the
/// point's `?n`; with no range, no pids and `alwaysUnblock`, `OutputForm`'s
/// suffix is empty.  Each open constraint (`getAllConstraints`, the awake
/// ones and then the sleeping ones, most recently parked first) is
/// `reify`d (`instance Reify ProblemConstraint`) and printed as the goal
/// buffer prints one ([`constraint_doc`]'s `OutputForm` style), with what
/// that refuses.
pub fn constraints_doc(
    st: &mut TCState,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Doc> {
    if st.awake_constraint_count() > 0 {
        return Err(ni("Cmd_constraints with an awake constraint"));
    }
    let mut cs: Vec<crate::monad::state::ConstraintId> =
        st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
    cs.sort_by_key(|c| std::cmp::Reverse(st.constraint_sleep_seq(*c)));
    // `stripConstraintPids`.
    sort_by_is_blocked(st, &mut cs);
    let iis = interaction_metas(st);
    let mut docs = Vec::with_capacity(cs.len());
    for &c in &cs {
        let pids = strip_pids(st, &cs, c);
        docs.push(constraint_doc(st, c, ConstraintStyle::OutputForm(norm, false), None, &pids, opts, ps, &iis)?);
    }
    // A constraint woken and parked again can be left in the store in
    // several copies, upstream and here alike, and how many is the wake
    // history's, which is not shown to be upstream's: `test/interaction/
    // Issue731` lists `Set₁ = _2` ten times in agda 2.9.0 and fourteen times
    // here, in another order.  Two constraints that print alike are refused.
    {
        let mut seen = std::collections::HashSet::new();
        for d in &docs {
            if !seen.insert(agda_syntax::common::pretty::render(d)) {
                return Err(ni(
                    "Cmd_constraints listing a constraint more than once (the number of copies a \
                     re-parked constraint leaves is not known to be upstream's)",
                ));
            }
        }
    }
    let ss = solved_points(st, norm, None, true, false, opts, ps)?;
    let lines = ss.into_iter().map(|(ii, ce)| {
        // `bin a op b = sep [a, nest 2 $ op <+> b]`.
        agda_syntax::common::pretty::sep(vec![
            // `pretty m` of the point's `C.QuestionMark`: `hlSymbol "?"`
            // and the number.
            agda_syntax::common::pretty::hl_symbol(text("?")).beside(text(ii.0.to_string())),
            agda_syntax::common::pretty::nest(2, text(":=").beside_sp(ce.pretty())),
        ])
    });
    // `return $ ss ++ cs`.
    Ok(agda_syntax::common::pretty::vcat(lines.chain(docs)))
}

/// `getAllUnsolvedWarnings`' `InteractionMetaBoundaries` (`Pretty/Warning.hs:
/// 985`): the ranges of the metas of every unsolved constraint
/// `isBoundaryConstraint` keeps, as a set, rendered as `prettyWarning`
/// does:
///
/// ```haskell
/// InteractionMetaBoundaries is ->
///   fsep ( pwords "Interaction meta(s) at the following location(s) have unsolved boundary constraints:" )
///   $$ nest 2 (vcat $ fmap prettyTCM $ Set1.toAscList is)
/// ```
///
/// with the warning's range (`getRange rs`, the fusion of the set).
/// `Ok(None)`: no such constraint.
pub fn interaction_meta_boundaries(
    st: &mut TCState,
) -> TCM<Option<(agda_syntax::position::Range, String)>> {
    use agda_syntax::common::pretty::{fsep, nest, pwords, vcat};
    if st.awake_constraint_count() > 0 {
        return Err(ni("listing boundary constraints while one is awake"));
    }
    let cs: Vec<crate::monad::state::ConstraintId> =
        st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
    let mut ranges: Vec<agda_syntax::position::Range> = Vec::new();
    for c in cs {
        let m = {
            let mut tc = Tc::new(st);
            crate::meta_vars::boundary::is_boundary_constraint(&mut tc, c)?
        };
        match m {
            Ok(Some(m)) => {
                let rid = st.meta(m).info.range;
                if rid.is_unknown() {
                    return Err(ni("the range of an interaction meta with a boundary constraint"));
                }
                ranges.push(st.side.range(rid).clone());
            }
            Ok(None) => {}
            Err(()) => {
                return Err(ni(
                    "an unsolved comparison that may be an interaction point's boundary \
                     through a blocked meta (isBoundaryConstraint, isInteractionMetaB)",
                ))
            }
        }
    }
    if ranges.is_empty() {
        return Ok(None);
    }
    // `Set1.fromList`, `toAscList`.
    ranges.sort();
    ranges.dedup();
    let mut r = agda_syntax::position::Range::None;
    for x in &ranges {
        r = r.fuse(x);
    }
    let doc = vcat(vec![
        fsep(pwords(
            "Interaction meta(s) at the following location(s) have unsolved boundary constraints:",
        )),
        nest(2, vcat(ranges.iter().map(agda_syntax::common::pretty::Pretty::pretty).collect::<Vec<Doc>>())),
    ]);
    Ok(Some((r, agda_syntax::common::pretty::render_noted(&doc))))
}

/// The `UnsolvedConstraints` warning of a load, as the goal buffer's
/// `———— Error ———` block prints it: `getAllUnsolvedWarnings`
/// (`Pretty/Warning.hs:983`) over `getAllConstraints`, rendered by
/// `prettyWarning` (`Pretty/Warning.hs:108`):
///
/// ```haskell
/// UnsolvedConstraints cs -> do
///   pcs <- prettyInterestingConstraints $ List1.toList cs
///   if null pcs
///     then fsep $ pwords "Unsolved constraints"
///     else vcat [ fsep $ pwords "Failed to solve the following constraints:"
///               , nest 2 $ return $ P.vcat $ List.nub pcs ]
/// ```
///
/// under the `error: [UnsolvedConstraints]` header, prefixed by the
/// warning's range: `warning'_`'s `UnsolvedConstraints cs -> getRange cs`,
/// the fusion of every listed constraint's `getRange` (empty unless some
/// constraint is an `IsEmpty` or a `FindInstance`).  That range is returned
/// beside the text, for `Ord TCWarning`.  `Ok(None)`: no constraint is live.
///
/// `prettyInterestingConstraints` (`Pretty/Constraint.hs:54`) and
/// `prettyConstraint` are ported for the shapes whose every piece this port
/// can print as `agda` does; anything else refuses:
///
/// * an awake constraint, or one with no recorded closure site;
/// * a `ValueCmp` with a side that is, or may become, an interaction meta
///   applied to arguments (`isBoundaryConstraint` may split it off into
///   `InteractionMetaBoundaries`; `isFaceConstraint` is not ported);
/// * an `UnBlock` on a postponed `DisambiguateConstructor` (the one
///   interesting `UnBlock`); any other `UnBlock` is not interesting and is
///   dropped, as upstream;
/// * a constraint other than `ValueCmp` (not `AsSizes`), `SortCmp`,
///   `LevelCmp`, `IsEmpty`, `FindInstance` (not one this port parked
///   without its candidates), `CheckDataSort`, `UsableAtModality` (at the
///   default modality) or `UnquoteTactic`;
/// * a blocker or a `belongs to problem` that names a problem whose number
///   [`TCState::problem_number`] does not vouch for, a blocker that mentions
///   a definition, or a meta whose number [`meta_number_printable`] does not
///   vouch for;
/// * a blocked meta in a printed term (`stInstantiateBlocking`).
pub fn render_unsolved_constraints(
    st: &mut TCState,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Option<(agda_syntax::position::Range, String)>> {
    use crate::monad::state::Constraint;
    use agda_syntax::common::pretty::{fsep, pwords, vcat};
    let mut cs: Vec<crate::monad::state::ConstraintId> =
        st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
    if st.awake_constraint_count() > 0 {
        return Err(ni("listing unsolved constraints while one is awake"));
    }
    // `--allow-unsolved-metas` takes the three unsolved warnings out of the
    // warning set (`conformWarningsToOption unsolvedWarnings (not .
    // optAllowUnsolved)`, `Options/Base.hs:816`), so `applyFlagsToTCWarnings`
    // drops this one.
    if cs.is_empty() || st.pragma_options().allow_unsolved {
        return Ok(None);
    }
    // `getAllConstraints`: `stSleepingConstraints`, most recently parked
    // first (`addConstraintTo … (pc :)`).
    cs.sort_by_key(|c| std::cmp::Reverse(st.constraint_sleep_seq(*c)));
    let iis = interaction_metas(st);
    // `filterM (fmap isNothing . isBoundaryConstraint)` (`Pretty/Warning.hs:
    // 971`): a `ValueCmp` on an interaction point's face is reported as
    // `InteractionMetaBoundaries` ([`interaction_meta_boundaries`]), not
    // here (`crate::meta_vars::boundary::is_boundary_constraint`).
    let mut kept = Vec::with_capacity(cs.len());
    for c in cs {
        let mut tc = Tc::new(st);
        match crate::meta_vars::boundary::is_boundary_constraint(&mut tc, c)? {
            Ok(Some(_)) => {}
            Ok(None) => kept.push(c),
            Err(()) => {
                return Err(ni(
                    "an unsolved comparison that may be an interaction point's boundary \
                     through a blocked meta (isBoundaryConstraint, isInteractionMetaB)",
                ))
            }
        }
    }
    let cs = kept;
    if cs.is_empty() {
        return Ok(None);
    }
    // `getRange cs`: `fuseRange` over the list, the uninteresting
    // constraints included.
    let mut warning_range = agda_syntax::position::Range::None;
    for c in &cs {
        let rid = match &st.constraint(*c).constraint.value {
            Constraint::IsEmpty(r, _) => *r,
            Constraint::FindInstance { meta, .. } => st.meta(*meta).info.range,
            _ => continue,
        };
        if rid.is_unknown() {
            return Err(ni("printing the range of an unsolved constraint whose range this port does not compute"));
        }
        warning_range = warning_range.fuse(st.side.range(rid));
    }
    let header = match &warning_range {
        agda_syntax::position::Range::None => "error: [UnsolvedConstraints]".to_owned(),
        r => format!("{r}: error: [UnsolvedConstraints]"),
    };
    // `filterM interestingConstraint cs`.
    let mut interesting: Vec<crate::monad::state::ConstraintId> = Vec::new();
    for c in cs {
        let pc = st.constraint(c).clone();
        // `interestingConstraint`.
        if let Constraint::UnBlock(m) = &pc.constraint.value {
            match &st.meta(*m).instantiation {
                // `DisambiguateConstructor{} -> return True`: interesting, and
                // its printing is not ported.
                MetaInstantiation::PostponedTypeCheckingProblem(p)
                    if matches!(
                        st.problem_closure(*p).value,
                        crate::monad::state::TypeCheckingProblem::DisambiguateConstructor { .. }
                    ) =>
                {
                    return Err(ni(
                        "an unsolved constraint on a postponed constructor disambiguation",
                    ))
                }
                // `_ -> return False`.
                _ => continue,
            }
        }
        interesting.push(c);
    }
    // `mapM (prettyConstraint . stripPids) $ List.sortBy (compare `on`
    // isBlocked) cs'`.
    sort_by_is_blocked(st, &mut interesting);
    let mut docs: Vec<Doc> = Vec::new();
    for &c in &interesting {
        let pids = strip_pids(st, &interesting, c);
        // The name a bound variable is printed with depends on which names
        // `stConcreteNames` already holds for the context's variables
        // (`chooseName` avoids only their *picked* names,
        // `AbstractToConcrete.hs:431-475`), and upstream has picked whatever
        // its earlier printing picked, which this port does not reproduce
        // print for print.  A binder named like a context variable that has
        // no picked name yet is printed as upstream would only if nothing
        // had printed that variable before (`test/Fail/Issue3882`: `λ x → p
        // x .fst` where agda, having named the context's `x`, prints `λ x₁
        // → …`): refused when that variable is then printed after all, so
        // that its name was there to be picked.
        crate::interaction::abs_to_con::take_unpicked_clash();
        let d = constraint_doc(st, c, ConstraintStyle::Warning, None, &pids, opts, ps, &iis)?;
        let clashes = crate::interaction::abs_to_con::take_unpicked_clash();
        if clashes.iter().any(|z| ps.concrete_names.get(z).is_some_and(|ys| !ys.is_empty())) {
            return Err(ni(
                "printing an unsolved constraint with a binder named like a context \
                 variable whose concrete name earlier printing would have picked \
                 (stConcreteNames)",
            ));
        }
        docs.push(d);
    }
    if docs.is_empty() {
        let d = fsep(pwords("Unsolved constraints"));
        return Ok(Some((warning_range, format!("{header}\n{}", agda_syntax::common::pretty::render_noted(&d)))));
    }
    // `List.nub pcs`.
    let mut seen: Vec<String> = Vec::new();
    let mut kept: Vec<Doc> = Vec::new();
    for d in docs {
        let s = render(&d);
        if !seen.contains(&s) {
            seen.push(s);
            kept.push(d);
        }
    }
    let d = vcat([fsep(pwords("Failed to solve the following constraints:")), nest(2, vcat(kept))]);
    Ok(Some((warning_range, format!("{header}\n{}", agda_syntax::common::pretty::render_noted(&d)))))
}

/// How [`constraint_doc`] prints a constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstraintStyle {
    /// `prettyConstraint` (`Pretty/Constraint.hs`): `prettyTCM` of the
    /// `ProblemConstraint` under `stInstantiateBlocking`, as the
    /// `UnsolvedConstraints` warning lists it.
    Warning,
    /// `prettyTCM` of the `OutputForm C.Expr C.Expr` that
    /// `getConstraintsMentioning norm` (`BasicOps.hs:655`) builds: the
    /// constraint `normalForm norm`ed, reified (`instance Reify
    /// Constraint`), converted to concrete syntax in its closure and printed
    /// by `instance Pretty (OutputConstraint a b)` (`BasicOps.hs:536`).
    ///
    /// The flag is whether the constraint was `instantiateBlockingFull`ed
    /// first, as `getConstraintsMentioning` does (`BasicOps.hs:659`) and
    /// `getConstraints` (`Cmd_constraints`) does not.
    OutputForm(Rewrite, bool),
}

impl ConstraintStyle {
    /// Whether the constraint's terms are instantiated under
    /// `stInstantiateBlocking`.
    fn blocking(self) -> bool {
        match self {
            ConstraintStyle::Warning => true,
            ConstraintStyle::OutputForm(_, b) => b,
        }
    }
}

/// `prettyTCM (x :: MetaId)`: `NamedMeta` of its suggestion.
fn constraint_meta_doc(st: &TCState, m: MetaId) -> TCM<Doc> {
    if !meta_number_printable(st, m) {
        return Err(ni(
            "a constraint blocked on a meta whose number this port does not reproduce",
        ));
    }
    let meta_base = crate::interaction::goals::meta_number_base(st);
    let s = st.meta_suggestion(m);
    Ok(text(super::abs_to_con::named_meta(s, m.id.saturating_sub(meta_base))))
}

/// `hasHeadMeta (clValue c)` (`BasicOps.hs:672`) of the `normalForm norm`ed
/// constraint: the eliminations of the first side that is `MetaV m es`
/// (`MetaS m es` for a sort), `ValueCmp`'s left side first.
fn has_head_meta(
    st: &mut TCState,
    env: &MetaEnv,
    c: &crate::monad::state::Constraint,
    m: MetaId,
    norm: Rewrite,
) -> TCM<Option<Vec<crate::syntax_internal::Elim>>> {
    use crate::monad::state::Constraint;
    use crate::syntax_internal::{Sort, Term};
    let sides: Vec<crate::syntax_internal::TermId> = match c {
        Constraint::ValueCmp { lhs, rhs, .. } | Constraint::ValueCmpOnFace { lhs, rhs, .. } => {
            vec![lhs.get(), rhs.get()]
        }
        Constraint::IsEmpty(_, t) => vec![t.get().term],
        Constraint::CheckSizeLtSat(t) => vec![t.get()],
        Constraint::CheckDataSort { sort, .. } => vec![sort.get()],
        // `caseMaybe ms (isMeta t) $ \ s -> isMetaS s `mplus` isMeta t`.
        Constraint::UsableAtModality { sort, term, .. } => {
            sort.iter().map(|s| s.get()).chain([term.get()]).collect()
        }
        _ => vec![],
    };
    for v in sides {
        let mut tc = Tc::new(st);
        let w = with_meta_info(&mut tc, env, |tc| normal_form(tc, norm, v))?;
        let es = match tc.st.terms.term(w) {
            Term::MetaV(y, _) if y == m => tc.st.terms.spine(w).to_vec(),
            Term::Sort(s) => match tc.st.terms.sort(s) {
                Sort::MetaS(y, _) if y == m => tc.st.terms.sort_spine(s).to_vec(),
                _ => continue,
            },
            _ => continue,
        };
        return Ok(Some(es));
    }
    Ok(None)
}

/// `unifyElimsMeta m es_m cl k` (`IApplyConfluence.hs:210`) under
/// `--cubical`, as far as printing goes: the environment the constraint is
/// printed in.
///
/// Upstream enters the meta's closure `Γ`, extends it by the rest `mTel1`
/// of the meta's type up to `size es_m` and by the constraint's context
/// `Δ`, and `unifyElims` binds each variable of `Δ` that is an argument
/// `Var j []` to the corresponding variable of `Γ`, dropping it from the
/// context.  Ported for the case where that is the identity: `es_m` is the
/// constraint's whole context, in order, and `Γ` is as long (so `mTel1` is
/// empty and every variable of `Δ` is bound); the constraint is then the
/// same term, printed in the meta's environment (its names and scope).
/// Anything else refuses.
fn unify_elims_meta_env(
    st: &mut TCState,
    env: &MetaEnv,
    m: MetaId,
    es: &[crate::syntax_internal::Elim],
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<MetaEnv> {
    use crate::syntax_internal::{Elim, Term};
    let refuse = || {
        ni("printing a constraint on the goal applied to arguments that are not its context \
            under --cubical (unifyElimsMeta)")
    };
    let n = es.len();
    let delta = env.teletype.tel.entries.len();
    let (gamma, permuted) = {
        let mv = st.meta(m);
        let gamma = st.contexts.entries(mv.info.context).len();
        let permuted = st
            .meta_aux(mv.aux)
            .and_then(|a| a.permutation.clone())
            .is_some_and(|p| !p.iter().enumerate().all(|(i, &q)| q as usize == i) || p.len() != gamma);
        (gamma, permuted)
    };
    if permuted || n != gamma || n != delta {
        return Err(refuse());
    }
    for (k, e) in es.iter().enumerate() {
        let Elim::Apply(_, t) = *e else { return Err(refuse()) };
        match st.terms.term(t) {
            Term::Var(j, _) if j as usize == n - 1 - k && st.terms.spine(t).is_empty() => {}
            _ => return Err(refuse()),
        }
    }
    meta_env(st, m, ps, iis)
}

/// One live constraint `c`, printed in `style`, with its `(blocked on …,
/// belongs to problem …)` suffix.  `pids`: the constraint's problems that
/// `stripPids` keeps ([`strip_pids`]).  `head_meta`: under `--cubical`, the
/// goal of `getConstraintsMentioning`, whose `hasHeadMeta` /
/// `unifyElimsMeta` may move the constraint into the goal's context.
#[allow(clippy::too_many_arguments)]
pub fn constraint_doc(
    st: &mut TCState,
    c: crate::monad::state::ConstraintId,
    style: ConstraintStyle,
    head_meta: Option<MetaId>,
    pids: &[ProblemId],
    opts: PrintOptions,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<Doc> {
    use crate::monad::base::MetaInstantiation;
    use crate::monad::state::{CompareAsKind, Constraint};
    use agda_syntax::common::pretty::{hang, parens_non_empty, vcat};
    let meta_doc = constraint_meta_doc;
    let pc = st.constraint(c).clone();
    // `sep [blockedOn unblock, prPids pids]`.
    let blocked = blocker_doc(st, &pc.unblocker, &meta_doc, pids)?;
    let mut env = constraint_env(st, c, ps, iis)?;
    if let (Some(m), ConstraintStyle::OutputForm(norm, _)) = (head_meta, style) {
        if let Some(es) = has_head_meta(st, &env, &pc.constraint.value, m, norm)? {
            env = unify_elims_meta_env(st, &env, m, &es, ps, iis)?;
        }
    }
    let env = env;
    let pt = |st: &mut TCState, ps: &mut PrintState, v: crate::syntax_internal::TermId| -> TCM<Doc> {
        let mut tc = Tc::new(st);
        let v = with_meta_info(&mut tc, &env, |tc| {
            if style.blocking() {
                crate::meta_vars::instantiate_full::instantiate_blocking_full(tc, v)
            } else {
                crate::meta_vars::instantiate_full::instantiate_full(tc, v)
            }
        })?;
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(&mut tc, v, &mut ms);
        if ms.iter().any(|m| {
            !matches!(
                tc.st.meta(*m).instantiation,
                MetaInstantiation::OpenMeta(_) | MetaInstantiation::InstV(_)
            )
        }) {
            return Err(ni("printing a constraint that mentions a blocked meta (stInstantiateBlocking)"));
        }
        // `getConstraintsMentioning`: `instantiateFull` (and so `etaOnce`),
        // then `normalForm norm c`.
        let v = match style {
            ConstraintStyle::Warning => v,
            ConstraintStyle::OutputForm(norm, _) => with_meta_info(&mut tc, &env, |tc| normal_form(tc, norm, v))?,
        };
        let e = reify_term_in_meta(&mut tc, &env, opts, ps, v)?;
        Ok(a2c_in_meta(st, &env, opts, ps, &e)?.pretty())
    };
    let output_form = matches!(style, ConstraintStyle::OutputForm(..));
    let cmp_doc = |cmp: crate::monad::base::Comparison| match cmp {
        crate::monad::base::Comparison::CmpEq => text("="),
        crate::monad::base::Comparison::CmpLeq => text("=<"),
    };
    // `getRange c` (`instance HasRange Constraint`): `noRange` but for
    // `IsEmpty` and `FindInstance`.
    let mut range = crate::monad::base::RangeId::NONE;
    // `prettyCmp cmp x y = prettyTCMCtx TopCtx x <?> (cmp <+> prettyTCMCtx TopCtx y)`.
    let body = match &pc.constraint.value {
        // `ValueCmp cmp ty s t -> prettyCmp (prettyTCM cmp) s t <?> prettyTCM ty`.
        Constraint::ValueCmp { cmp, as_kind, ty, lhs, rhs } => {
            // Which terms upstream parks depends on which `catchConstraint`
            // (`compareTerm'`, `compareAtom`) caught the block, and on how
            // far the caller had reduced them; this port's conversion
            // parks at its own sites.  Two sides in weak head normal form
            // are what both park for a stuck comparison; a side that still
            // reduces may have been parked reduced upstream
            // (`interaction/Issue2286`: `?0 (x = n)` there, `f n` here),
            // so refuse.
            //
            // Orientation: when exactly one side is a blocked non-meta
            // application, upstream's `compareAtom` hands it to
            // `useInjectivity` *first* (`Conversion.hs:644-645`), whose
            // `fallback` parks `ValueCmp cmp ty blk neu`
            // (`Injectivity.hs:396`): for `CmpEq` the blocked side is on
            // the left whatever the original order.  This port parks the
            // original order (`compareAtom`'s `catchConstraint`), so a
            // `CmpEq` with the blocked side on the right is refused
            // (oracle row `RejGoalUnsolvedConstraint`).
            // A side `_F es` whose arguments mention another unsolved
            // meta, parked on `_F` alone: upstream's failed `assign`
            // blocks on the arguments' metas as well (`Fail/Issue2993`:
            // `blocked on any(_B_164, _F_180)`), so this port's blocker
            // is not the one `agda` prints.
            if let crate::syntax_internal::Blocker::UnblockOnMeta(b) = &pc.unblocker {
                for side in [lhs.get(), rhs.get()] {
                    let mut tc = Tc::new(st);
                    let v = with_meta_info(&mut tc, &env, |tc| {
                        crate::meta_vars::instantiate_full::instantiate_full(tc, side)
                    })?;
                    if let crate::syntax_internal::Term::MetaV(h, _) = tc.st.terms.view(v) {
                        let mut ms = Vec::new();
                        crate::meta_vars::all_metas_in(&mut tc, v, &mut ms);
                        if h == *b && ms.iter().any(|m| *m != h) {
                            return Err(ni(
                                "printing an unsolved comparison of a meta applied to \
                                 unsolved metas, parked on the head meta alone (upstream \
                                 blocks on the arguments' metas too)",
                            ));
                        }
                    }
                }
            }
            let mut blocked_app = [false; 2];
            for (k, side) in [lhs.get(), rhs.get()].into_iter().enumerate() {
                let mut tc = Tc::new(st);
                let (same, bl) = with_meta_info(&mut tc, &env, |tc| {
                    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, side)?;
                    let b = crate::reduce::whnf(tc, v)?;
                    let w = *b.value();
                    let is_meta =
                        matches!(tc.st.terms.view(w), crate::syntax_internal::Term::MetaV(..));
                    let blocked =
                        matches!(b, crate::syntax_internal::Blocked::Blocked(..)) && !is_meta;
                    Ok((w == v, blocked))
                })?;
                if !same {
                    return Err(ni(
                        "printing an unsolved comparison whose side still reduces \
                         (upstream may have parked it reduced)",
                    ));
                }
                blocked_app[k] = bl;
            }
            if *cmp == crate::monad::base::Comparison::CmpEq && !blocked_app[0] && blocked_app[1] {
                return Err(ni(
                    "printing an unsolved equation whose blocked side is on the right \
                     (upstream's useInjectivity fallback parks it on the left)",
                ));
            }
            let l = pt(st, ps, lhs.get())?;
            let r = pt(st, ps, rhs.get())?;
            let d = hang(l, 2, cmp_doc(*cmp).beside_sp(r));
            match as_kind {
                CompareAsKind::TermsOf => {
                    let t = pt(st, ps, ty.get().term)?;
                    hang(d, 2, text(":").beside_sp(t))
                }
                // `AsTypes -> empty`; `hang d 2 empty` is `d`.
                CompareAsKind::Types => d,
                CompareAsKind::Sizes => {
                    return Err(ni("printing an unsolved constraint compared as sizes"))
                }
            }
        }
        Constraint::SortCmp { cmp, lhs, rhs } | Constraint::LevelCmp { cmp, lhs, rhs } => {
            let l = pt(st, ps, lhs.get())?;
            let r = pt(st, ps, rhs.get())?;
            hang(l, 2, cmp_doc(*cmp).beside_sp(r))
        }
        // `IsEmpty r t -> "Is empty:" <?> prettyTCMCtx TopCtx t`.
        Constraint::IsEmpty(r, t) => {
            range = *r;
            let t = pt(st, ps, t.get().term)?;
            if output_form {
                // `IsEmptyType a -> "Is empty:" <+> pretty a`.
                text("Is empty:").beside_sp(t)
            } else {
                hang(text("Is empty:"), 2, t)
            }
        }
        // ```haskell
        // FindInstance _ m mcands -> do
        //   t <- getMetaTypeInContext m
        //   TelV tel _ <- telViewUpTo' (-1) notVisible t
        //   sep [ "Resolve instance argument" <?> prettyCmp ":" m t
        //       , addContext tel cands ]
        // ```
        //
        // `r` is `getMetaRange x` (`newInstanceMetaCtx`).
        Constraint::FindInstance { meta, candidates, .. } => {
            // `FindInstanceOF s t cs` reifies the meta's own type and lists
            // `Candidate:` rows; not ported.
            if output_form {
                return Err(ni("printing an instance constraint in the goal buffer (FindInstanceOF)"));
            }
            range = st.meta(*meta).info.range;
            let t = {
                let mut tc = Tc::new(st);
                with_meta_info(&mut tc, &env, |tc| {
                    crate::instance_arguments::meta_type_in_constraint_context(tc, *meta)
                })?
            };
            let head = hang(
                text("Resolve instance argument"),
                2,
                hang(meta_doc(st, *meta)?, 2, text(":").beside_sp(pt(st, ps, t.term)?)),
            );
            let cands = match candidates {
                // A search that parks before computing its candidates
                // files `Nothing` on the meta blocking it.  This port
                // also parks without a list, on `neverUnblock`, where its
                // fused peel added binders (`find_instance_`): upstream
                // has a list there, and `canDropRecursiveInstance`'s
                // `Nothing` cannot be told apart from it.
                None if pc.unblocker.is_never() => {
                    return Err(ni(
                        "printing an instance constraint stuck without its candidates \
                         (this port parks a goal with a telescope without them)",
                    ))
                }
                None => text("No candidates yet"),
                // The list is only stored when the goal's type is not a
                // `Pi` (`find_instance_`), so `tel` is empty and
                // `addContext tel` changes nothing.
                Some(cs) => {
                    let mut rows = Vec::with_capacity(cs.len());
                    for c in cs.iter() {
                        use agda_syntax::common::OverlapMode as O;
                        let overlap = match c.overlap {
                            O::FieldOverlap => text("overlap"),
                            O::Incoherent => text("[incoherent]"),
                            O::Overlappable => text("[overlappable]"),
                            O::Overlapping => text("[overlapping]"),
                            O::Overlaps => text("[overlaps]"),
                            O::DefaultOverlap => agda_syntax::common::pretty::empty(),
                        };
                        // `prettyTCM Candidate` (`Pretty.hs:715`).
                        let name = match c.kind {
                            crate::instance_arguments::CandidateKind::GlobalCandidate(q) => {
                                qname_doc(st, &env, opts, ps, q)?
                            }
                            crate::instance_arguments::CandidateKind::LocalCandidate => {
                                pt(st, ps, c.term.get())?
                            }
                        };
                        let ty = pt(st, ps, c.ty.get().term)?;
                        rows.push(hang(overlap.beside_sp(name).beside_sp(text(":")), 2, ty));
                    }
                    hang(text("Candidates"), 2, vcat(rows))
                }
            };
            sep([head, cands])
        }
        // `CheckDataSort q s -> hsep [ "Sort", prettyTCM s, "of",
        // prettyTCM q, "admits data/record definitions." ]`.
        Constraint::CheckDataSort { name, sort } => {
            let s = pt(st, ps, sort.get())?;
            // `DataSort q s -> "Sort" <+> pretty s <+> "allows data/record
            // definitions"`.
            if output_form {
                agda_syntax::common::pretty::hsep([text("Sort"), s, text("allows data/record definitions")])
            } else {
            let q = qname_doc(st, &env, opts, ps, *name)?;
            agda_syntax::common::pretty::hsep([
                text("Sort"),
                s,
                text("of"),
                q,
                text("admits data/record definitions."),
            ])
            }
        }
        // `UsableAtModality _ ms mod t -> "Is usable at" <+> text
        // (verbalize mod) <+> "modality:" <+> prettyTCM t`, for the
        // `verbalize` case `mod == defaultModality || mod ==
        // defaultCheckModality = "default"` only.
        Constraint::UsableAtModality { modality, term, .. } => {
            use agda_syntax::common::{default_check_modality, default_modality};
            if *modality != default_modality() && *modality != default_check_modality() {
                return Err(ni("printing a usability constraint at a non-default modality"));
            }
            text("Is usable at default modality:").beside_sp(pt(st, ps, term.get())?)
        }
        // `UnquoteTactic v _ _ -> do e <- reify v; prettyTCM (A.App
        // A.defaultAppInfo_ (A.Unquote A.exprNoRange) (defaultNamedArg
        // e))`.
        Constraint::UnquoteTactic { tac, .. } => {
            // `OfType tac goal`; `mentionsMeta` never keeps it.
            if output_form {
                return Err(ni("printing a tactic constraint in the goal buffer"));
            }
            let mut tc = Tc::new(st);
            // `prettyConstraint`'s `stInstantiateBlocking`.
            let v = with_meta_info(&mut tc, &env, |tc| {
                crate::meta_vars::instantiate_full::instantiate_blocking_full(tc, tac.get())
            })?;
            let mut ms = Vec::new();
            crate::meta_vars::all_metas_in(&mut tc, v, &mut ms);
            if ms.iter().any(|m| {
                !matches!(
                    tc.st.meta(*m).instantiation,
                    MetaInstantiation::OpenMeta(_) | MetaInstantiation::InstV(_)
                )
            }) {
                return Err(ni("printing a constraint that mentions a blocked meta (stInstantiateBlocking)"));
            }
            let e = reify_term_in_meta(&mut tc, &env, opts, ps, v)?;
            let e = super::reify::app(
                a::Expr::Unquote(Box::new(agda_syntax::info::expr_no_range())),
                super::reify::default_named(e),
            );
            a2c_in_meta(st, &env, opts, ps, &e)?.pretty()
        }
        // `reify (UnBlock m)` (`BasicOps.hs:452`), for the goal buffer and
        // `Cmd_constraints` (`prettyInterestingConstraints` drops every
        // `UnBlock` but a postponed constructor disambiguation, refused by
        // its caller):
        //
        // ```haskell
        // mi <- lookupMetaInstantiation m
        // m' <- reify (MetaV m [])
        // case mi of
        //   BlockedConst t -> do e <- reify t; return $ Assign m' e
        //   PostponedTypeCheckingProblem cl -> …
        // ```
        //
        // printed `Assign m e -> bin (pretty m) ":=" (pretty e)`, `toConcrete
        // (Assign m e) = noTakenNames $ Assign <$> toConcrete m <*>
        // toConcreteCtx TopCtx e`.  Only `BlockedConst` is ported.
        Constraint::UnBlock(m) if output_form => {
            let t = match &st.meta(*m).instantiation {
                MetaInstantiation::BlockedConst(t) => t.get(),
                MetaInstantiation::PostponedTypeCheckingProblem(_) => {
                    return Err(ni("printing an unsolved constraint on a postponed type-checking problem"))
                }
                // `OpenMeta{} -> __IMPOSSIBLE__`, `InstV{} -> __IMPOSSIBLE__`
                // (the UnBlock of a solved meta is gone upstream).
                _ => return Err(ni("printing an UnBlock constraint on a meta that is not blocked")),
            };
            let name = constraint_meta_doc(st, *m)?;
            let e = blocked_const_doc(st, &env, *m, t, opts, ps)?;
            sep([name, nest(2, text(":=").beside_sp(e))])
        }
        _ => return Err(ni("printing an unsolved constraint of this kind")),
    };
    if range.is_unknown() {
        return Err(ni("printing the range of an unsolved constraint whose range this port does not compute"));
    }
    let r = st.side.range(range).clone();
    if output_form {
        // `prettyRangeConstraint r pids unblock c`, `r` the `OutputForm`'s
        // `getRange c`: `prange r = text $ " [ at " ++ prettyShow r ++ " ]"`
        // unless empty.
        let prange = match r {
            agda_syntax::position::Range::None => agda_syntax::common::pretty::empty(),
            r => text(format!(" [ at {r} ]")),
        };
        return Ok(hang(body, 2, sep([prange, parens_non_empty(blocked)])));
    }
    // `prettyRangeConstraint noRange pids unblock c`: `c <?> sep [prange
    // r, parensNonEmpty $ sep [blockedOn unblock, prPids pids]]`, the
    // range empty.
    let suffix = sep([agda_syntax::common::pretty::empty(), parens_non_empty(blocked)]);
    let mut d = hang(body, 2, suffix);
    // `prettyConstraint`: `d $$ nest 4 ("[ at" <+> prettyTCM r <+> "]")`
    // unless `getRange c` is empty.
    if !matches!(r, agda_syntax::position::Range::None) {
        d = d.above(nest(
            4,
            text("[ at").beside_sp(agda_syntax::common::pretty::Pretty::pretty(&r)).beside_sp(text("]")),
        ));
    }
    Ok(d)
}

/// `prettyTCM (q :: QName)` (`Pretty.hs:330`): `definedAt (nameBindingSite
/// q) . hlNameKind nk . pretty <$> abstractToConcrete_ q`, the last
/// `lookupQName AmbiguousConProjs q`, in `env`'s scope.  With no
/// [`PrintState::def_site_files`] the name goes unannotated, as the terms'
/// names do ([`AbsToCon::def_site_files`]).
fn qname_doc(
    st: &TCState,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    q: crate::syntax_internal::QNameId,
) -> TCM<Doc> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken_names(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = ps.def_site_files.clone();
    a2c.meta_base = env.meta_base;
    let x = st.terms.qname(q).clone();
    let c = a2c.lookup_qname(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &x)?;
    Ok(match &ps.def_site_files {
        Some(files) => crate::interaction::abs_to_con::pretty_tcm_qname_in(st, q, c.pretty(), Some(files)),
        None => c.pretty(),
    })
}

/// `sep [blockedOn unblock, prPids pids]` (`Pretty/Constraint.hs:66`, and
/// `instance Pretty (OutputForm a b)`, `BasicOps.hs:520`, alike) with
/// `prettyTCM Blocker` (`Pretty.hs:482`):
///
/// ```haskell
/// prPids []    = empty
/// prPids [pid] = "belongs to problem" <+> prettyTCM pid
/// prPids pids  = "belongs to problems" <+> fsep (punctuate "," $ map prettyTCM pids)
/// comma | null pids = empty
///       | otherwise = ","
/// blockedOn (UnblockOnAll bs) | Set.null bs = empty
/// blockedOn (UnblockOnAny bs) | Set.null bs = "stuck" <> comma
/// blockedOn u = "blocked on" <+> (prettyTCM u <> comma)
/// ```
///
/// A problem prints by its number, as upstream numbers it
/// ([`TCState::problem_number`]), or the constraint is refused.
fn blocker_doc(
    st: &TCState,
    b: &crate::syntax_internal::Blocker,
    meta_doc: &dyn Fn(&TCState, MetaId) -> TCM<Doc>,
    pids: &[ProblemId],
) -> TCM<Doc> {
    use crate::syntax_internal::Blocker as B;
    use agda_syntax::common::pretty::{empty, fsep, punctuate};
    let pid_doc = |p: ProblemId| -> TCM<Doc> {
        st.problem_number(p).map(|n| text(n.to_string())).ok_or_else(|| {
            ni("printing a problem id of a module whose problem numbering is not known to be upstream's")
        })
    };
    fn go(
        st: &TCState,
        b: &B,
        meta_doc: &dyn Fn(&TCState, MetaId) -> TCM<Doc>,
        pid_doc: &dyn Fn(ProblemId) -> TCM<Doc>,
    ) -> TCM<Doc> {
        let set = |name: &str, bs: &[B]| -> TCM<Doc> {
            // `Set.toList`, by the derived `Ord Blocker`: the constructors
            // in declaration order (`UnblockOnAll`, `UnblockOnAny`,
            // `UnblockOnMeta`, `UnblockOnProblem`, `UnblockOnDef`), a
            // `MetaId` by number (one module's), a `ProblemId` by number.
            let mut ms: Vec<MetaId> = Vec::with_capacity(bs.len());
            let mut ps: Vec<ProblemId> = Vec::new();
            for b in bs {
                match b {
                    B::UnblockOnMeta(m) => ms.push(*m),
                    B::UnblockOnProblem(p) => ps.push(*p),
                    _ => return Err(ni("printing a nested blocker")),
                }
            }
            ms.sort_by_key(|m| m.id);
            ps.sort();
            ps.dedup();
            let mut ds = Vec::with_capacity(ms.len() + ps.len());
            for m in ms {
                ds.push(meta_doc(st, m)?);
            }
            for p in ps {
                ds.push(text("problem").beside_sp(pid_doc(p)?));
            }
            // `"all" <> parens (...)`: `parens`' are symbols.
            Ok(text(name).beside(agda_syntax::common::pretty::parens(fsep(punctuate(text(","), ds)))))
        };
        match b {
            B::UnblockOnMeta(m) => meta_doc(st, *m),
            B::UnblockOnAll(bs) => set("all", &bs.iter().cloned().collect::<Vec<_>>()),
            B::UnblockOnAny(bs) => set("any", &bs.iter().cloned().collect::<Vec<_>>()),
            // `prettyTCM (UnblockOnProblem p) = "problem" <+> pretty p`.
            B::UnblockOnProblem(p) => Ok(text("problem").beside_sp(pid_doc(*p)?)),
            B::UnblockOnDef(_) => Err(ni("printing a constraint blocked on a definition")),
        }
    }
    let comma = |d: Doc| if pids.is_empty() { d } else { d.beside(text(",")) };
    let blocked_on = match b {
        B::UnblockOnAll(bs) if bs.is_empty() => empty(),
        B::UnblockOnAny(bs) if bs.is_empty() => comma(text("stuck")),
        b => text("blocked on").beside_sp(comma(go(st, b, meta_doc, &pid_doc)?)),
    };
    let pr_pids = match pids {
        [] => empty(),
        [p] => text("belongs to problem").beside_sp(pid_doc(*p)?),
        ps => {
            let mut ds = Vec::with_capacity(ps.len());
            for p in ps {
                ds.push(pid_doc(*p)?);
            }
            text("belongs to problems").beside_sp(fsep(punctuate(text(","), ds)))
        }
    };
    Ok(sep([blocked_on, pr_pids]))
}

/// `stripPids` (`BasicOps.hs:732`, `Pretty/Constraint.hs:58`): the
/// problems of `c` that some constraint of `cs` is blocked on
/// (`interestingPids`, the `allBlockingProblems` of their unblockers), in
/// `Set.toList` order.
pub(crate) fn strip_pids(
    st: &TCState,
    cs: &[crate::monad::state::ConstraintId],
    c: crate::monad::state::ConstraintId,
) -> Vec<ProblemId> {
    let mut interesting = Vec::new();
    for c in cs {
        blocking_problems(&st.constraint(*c).unblocker, &mut interesting);
    }
    let mut out: Vec<ProblemId> =
        st.constraint(c).problems.iter().copied().filter(|p| interesting.contains(p)).collect();
    out.sort();
    out.dedup();
    out
}

/// `allBlockingProblems` (`Syntax/Internal/Blockers.hs:145`), appended to
/// `out`.
pub(crate) fn blocking_problems(b: &crate::syntax_internal::Blocker, out: &mut Vec<ProblemId>) {
    use crate::syntax_internal::Blocker;
    match b {
        Blocker::UnblockOnAll(bs) | Blocker::UnblockOnAny(bs) => {
            for b in bs.iter() {
                blocking_problems(b, out)
            }
        }
        Blocker::UnblockOnProblem(p) => out.push(*p),
        Blocker::UnblockOnMeta(_) | Blocker::UnblockOnDef(_) => {}
    }
}

/// `List.sortBy (compare `on` isBlocked)` (`stripConstraintPids`,
/// `prettyInterestingConstraints`): a stable sort putting the constraints
/// not blocked on a problem (`isBlocked = not . null . allBlockingProblems
/// . constraintUnblocker`) first.
pub(crate) fn sort_by_is_blocked(st: &TCState, cs: &mut [crate::monad::state::ConstraintId]) {
    cs.sort_by_key(|c| {
        let mut v = Vec::new();
        blocking_problems(&st.constraint(*c).unblocker, &mut v);
        !v.is_empty()
    });
}

/// `reify t` for `UnBlock m`'s `BlockedConst t` (`blockTermOnProblem`,
/// `MetaVars.hs:558`): upstream's `t` is `abstract tel v`, the blocked term
/// `v` closed over the context `tel` the meta was made in, and the
/// `UnBlock` constraint lives in the top context (`inTopContext $
/// addConstraint …`), so it prints as a lambda over `tel`.  This port keeps
/// `v` in the meta's context; it is closed over the meta's telescope here
/// (`teleLam`, every binder an `Abs`) and printed under no context, with the
/// constraint's scope, at the root checkpoint (`inTopContext`).
fn blocked_const_doc(
    st: &mut TCState,
    env: &MetaEnv,
    m: MetaId,
    v: crate::syntax_internal::TermId,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Doc> {
    use crate::monad::base::MetaInstantiation;
    use crate::syntax_internal::{Abs, AbsKind, Tier};
    let tel = {
        let ctx = st.meta(m).info.context;
        let entries = st.contexts.entries(ctx);
        let mut cx = crate::monad::context::Context::empty();
        for en in entries.into_iter().rev() {
            cx.push(en);
        }
        cx.to_telescope()
    };
    // `getContextTelescope` at the meta's making: its permutation is `idP
    // (size tel)`.
    if st
        .meta_aux(st.meta(m).aux)
        .and_then(|a| a.permutation.clone())
        .is_some_and(|p| p.len() != tel.len() || !p.iter().enumerate().all(|(i, &q)| q as usize == i))
    {
        return Err(ni("printing a blocked term whose meta is not over its whole context"));
    }
    // `checkLeftHandSide` enters a clause with its ambient context, the
    // module's parameters, re-originated `mapOrigin \case{ RecordSelf ->
    // RecordSelf ; _ -> Inserted }` (`Rules/LHS.hs:733`), and `teleLam`
    // passes a binder's origin on to its lambda: `lamView` then drops the
    // hidden ones (`_N := λ dir {x} {y} → …`, not `λ {ℓC} … dir …`).  This
    // port keeps the parameters' own origins in the context; the first
    // `getCurrentModuleFreeVars` entries of the meta's context are those.
    let gamma = {
        let iis = interaction_metas(st);
        let menv = meta_env(st, m, ps, &iis)?;
        let module = menv.site.module;
        let mut tc = Tc::new(st);
        with_meta_info(&mut tc, &menv, |tc| {
            Ok(module.map_or(0, |mm| crate::rules::decl::get_module_free_vars(tc, mm)))
        })?
    };
    if gamma > tel.entries.len() {
        return Err(ni("printing a blocked term whose context is smaller than its module's parameters"));
    }
    let mut t = v;
    for (i, e) in tel.entries.iter().enumerate().rev() {
        let mut info = st.terms.dom(e.dom).info;
        if i < gamma {
            let mut ai = st.terms.arg_info(info).clone();
            if ai.origin != agda_syntax::common::Origin::RecordSelf {
                ai.origin = agda_syntax::common::Origin::Inserted;
                info = st.terms.intern_arg_info(ai);
            }
        }
        t = st.terms.lam(Tier::Scratch, info, Abs { name: e.name, kind: AbsKind::Abs, body: t });
    }
    let s = st.terms.inf_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, 0);
    let ty = crate::syntax_internal::Type { sort: s, term: st.terms.sort_term(Tier::Scratch, s) };
    let top = MetaEnv {
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: crate::monad::context::CheckpointId::ROOT,
        ctx: Vec::new(),
        aligned: true,
        teletype: crate::telescope::Teletype { tel: crate::syntax_internal::Telescope::default(), ty },
        lets: Vec::new(),
        fold_upto: 0,
        site: crate::monad::state::MetaSite { vars: None, ..env.site.clone() },
        ..env.clone()
    };
    let mut tc = Tc::new(st);
    let t = with_meta_info(&mut tc, &top, |tc| crate::meta_vars::instantiate_full::instantiate_full(tc, t))?;
    let mut ms = Vec::new();
    crate::meta_vars::all_metas_in(&mut tc, t, &mut ms);
    if ms.iter().any(|m| {
        !matches!(tc.st.meta(*m).instantiation, MetaInstantiation::OpenMeta(_) | MetaInstantiation::InstV(_))
    }) {
        return Err(ni("printing a constraint that mentions a blocked meta (stInstantiateBlocking)"));
    }
    let e = reify_term_in_meta(&mut tc, &top, opts, ps, t)?;
    Ok(a2c_in_meta(st, &top, opts, ps, &e)?.pretty())
}

/// `enterClosure` for a constraint, as far as printing goes: the closure's
/// context and checkpoint, and the scope and names recorded for it
/// (`DisplaySites::constraint_sites`).
fn constraint_env(
    st: &mut TCState,
    c: crate::monad::state::ConstraintId,
    ps: &mut PrintState,
    iis: &FxHashMap<MetaId, InteractionId>,
) -> TCM<MetaEnv> {
    let pc = st.constraint(c).clone();
    let (scope, site) = {
        let d = st
            .display
            .as_deref()
            .ok_or_else(|| ni("printing a constraint without the interaction display table"))?;
        let (sid, site) = d
            .constraint_sites
            .get(&c)
            .cloned()
            .ok_or_else(|| ni("printing a constraint whose closure was not recorded"))?;
        let scope = d
            .scope(sid)
            .cloned()
            .ok_or_else(|| ni("printing a constraint whose scope was not recorded"))?;
        (scope, site)
    };
    let entries = st.contexts.entries(pc.constraint.context);
    let mut cx = crate::monad::context::Context::empty();
    for en in entries.into_iter().rev() {
        cx.push(en);
    }
    let tel = cx.to_telescope();
    let names: Vec<agda_utils::Symbol> = tel.entries.iter().map(|e| e.name).collect();
    let (ctx, aligned) = context_names(&scope, &site.vars, &names, ps);
    let lets = meta_lets(st, &site, &scope)?;
    if !lets.is_empty() && !aligned {
        return Err(ni(
            "printing under a let binding in a context whose variable names were not recorded entry for entry",
        ));
    }
    // `teletype.ty` is never read for a constraint; any type will do.
    let s = st.terms.inf_sort(crate::syntax_internal::Tier::Scratch, crate::syntax_internal::Univ::UType, 0);
    let ty = crate::syntax_internal::Type { sort: s, term: st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s) };
    let meta_base = crate::interaction::goals::meta_number_base(st);
    let display_origins = st.printing.display_origins.clone();
    let fold_upto = lets.len();
    Ok(MetaEnv {
        // Only `helper_function_type` reads it, never for a constraint.
        m: MetaId::new(u64::MAX, agda_syntax::top_level_module_name::ModuleNameHash::NONE),
        context: pc.constraint.context,
        checkpoint: pc.constraint.checkpoint,
        scope,
        site,
        ctx,
        aligned,
        teletype: crate::telescope::Teletype { tel, ty },
        meta_base,
        display_origins,
        iis: iis.clone(),
        lets,
        fold_upto,
    })
}

/// `elaborate_give norm`'s answer (`BasicOps.hs`): `locallyTC
/// ePrintMetasBare (const True) $ reify =<< reduceProjectionLike =<<
/// normalForm norm v`, for `v` (in `mi`'s context) the term the give
/// checked.
pub fn elaborated_give(
    st: &mut TCState,
    mi: MetaId,
    v: crate::syntax_internal::TermId,
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<a::Expr> {
    let iis = interaction_metas(st);
    let env = meta_env(st, mi, ps, &iis)?;
    let mut tc = Tc::new(st);
    let nv = with_meta_info(&mut tc, &env, |tc| {
        // `normalForm`: `AsIs` is the term itself (no `instantiateFull`,
        // no eta-contraction; `reify` instantiates as it goes).
        let v = watch_copatterns(tc, |tc| match norm {
            Rewrite::AsIs => Ok(v),
            Rewrite::Instantiated => crate::meta_vars::instantiate_full::instantiate_full(tc, v),
            Rewrite::HeadNormal => crate::reduce::reduce(tc, v),
            Rewrite::Simplified => crate::reduce::simplify_display(tc, v),
            Rewrite::Normalised => crate::reduce::normalise_display(tc, v),
        })?;
        reduce_projection_like(tc, v)
    })?;
    reify_term_in_meta_with(&mut tc, &env, opts, ps, nv, true)
}

/// `reduceProjectionLike` (`ProjectionLike.hs`): a relevant projection(-like)
/// function applied to its principal argument is reduced with only
/// `ProjectionReductions` allowed; anything else is left alone.
fn reduce_projection_like(
    tc: &mut Tc<'_>,
    v: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    use crate::syntax_internal::{Elim, Term};
    let Term::Def(f, _) = tc.st.terms.view(v) else { return Ok(v) };
    let Some(def) = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).cloned() else { return Ok(v) };
    // `isRelevantProjection f`, `projIndex isP > 0`.
    let proj = match &def.the_def {
        crate::monad::state::Defn::Function(fd) => fd.projection.clone(),
        _ => None,
    };
    let Some(p) = proj else {
        // With `makeProjection` ported and on, a function that is not
        // projection-like here is not one upstream either, unless the reason
        // is one of this port's own (`port_only`) or it would be made one now
        // (read from an interface written before makeProjection ran).  Under `--no-projection-like`
        // nothing is projection-like upstream.
        if !tc.st.pragma_options().projection_like {
            return Ok(v);
        }
        return match crate::projection_like::decide_projection_like(tc, f)? {
            crate::projection_like::Decision::No { port_only: false, .. } => Ok(v),
            _ => Err(ni(
                "reduceProjectionLike on a function upstream may make projection-like \
                 (this port did not)",
            )),
        };
    };
    if agda_syntax::common::is_irrelevant(&def.modality) || p.index == 0 {
        return Ok(v);
    }
    // `Apply a : es -> ProjectionView`; `[] -> LoneProjectionLike`.
    if !matches!(tc.st.terms.spine(v).first(), Some(Elim::Apply(..))) {
        return Ok(v);
    }
    // `onlyReduceProjections $ reduce v`.
    tc.scoped(
        |e| {
            e.allowed_reductions = crate::monad::base::AllowedReductions(
                e.allowed_reductions.0 & crate::monad::base::AllowedReductions::PROJECTION.0,
            )
        },
        |tc| crate::reduce::reduce(tc, v),
    )
}

/// `metaHelperType norm ii rng s` (`BasicOps.hs`), for arguments that are
/// all context variables in context order (`Just xs | xs `isSubsequenceOf`
/// cxtNames`): `telePiVisible tel a0`, with `tel` the hole's local context
/// (not the module's parameters) in which exactly `xs` are visible, reified
/// with `ePrintDomainFreePi`, `ePrintMetasBare`, no generalised arguments and
/// no let-folding, in the module parameters' context.  The printed type of
/// `h : _`.  Any other argument list (the `withFunctionType` path) refuses.
pub fn helper_function_type(
    st: &mut TCState,
    mi: MetaId,
    args: &[agda_syntax::common::NamedArg<a::Expr>],
    norm: Rewrite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<agda_syntax::concrete::Expr> {
    use crate::syntax_internal::{Abs, AbsKind, Tier, Type};
    let iis = interaction_metas(st);
    let env = meta_env(st, mi, ps, &iis)?;
    if !env.aligned {
        return Err(ni("a helper function for a hole whose context names are not the elaborator's"));
    }
    // `mapM (isVar . namedArg) args`, then `xs `isSubsequenceOf` cxtNames`.
    let mut xs: Option<Vec<NameId>> = Some(Vec::with_capacity(args.len()));
    for a in args {
        let mut e = &a.thing.thing;
        while let a::Expr::ScopedExpr(s) = e {
            e = &s.expr;
        }
        match (e, xs.as_mut()) {
            (a::Expr::Var(x), Some(v)) => v.push(x.id),
            _ => xs = None,
        }
    }
    let names: Vec<NameId> = env.ctx.iter().map(|x| x.id).collect();
    let xs = xs.filter(|xs| {
        let mut it = names.iter();
        xs.iter().all(|x| it.any(|n| n == x))
    });
    let n = env.teletype.tel.entries.len();
    let module = env.site.module;
    let mut tc = Tc::new(st);
    // `getCurrentModuleFreeVars`: the module's parameters, which are not
    // abstracted over.
    let free_vars = with_meta_info(&mut tc, &env, |tc| {
        let Some(m) = module else { return Ok(0) };
        Ok(crate::rules::decl::get_module_free_vars(tc, m))
    })?;
    if free_vars > n {
        return Err(ni("a helper function in a context smaller than its module's parameters"));
    }
    let escaped = (n - free_vars) as u32;
    // `escapeContext impossible (length contextForAbstracting)` (see
    // below): a checkpoint under the goal's.
    let mv_checkpoint = tc.st.meta(env.m).info.checkpoint;
    let base_checkpoint = if escaped == 0 {
        mv_checkpoint
    } else {
        let delta = crate::substitute::strengthen_s(&mut tc.st.terms, escaped, crate::substitute::id_s());
        tc.st.checkpoints.push(mv_checkpoint, delta)
    };
    let Some(xs) = xs else {
        // "If some arguments are not variables or not in the right order".
        let out = helper_with_function_type(&mut tc, &env, args, norm, free_vars, base_checkpoint)?;
        return print_helper_type(tc, &env, opts, ps, out, free_vars, base_checkpoint, module);
    };
    // `telePiVisible tel a0`, innermost entry first.
    let mut out: Type = env.teletype.ty;
    for j in (free_vars..n).rev() {
        let e = env.teletype.tel.entries[j].clone();
        let visible = xs.contains(&env.ctx[j].id);
        let free0 = crate::free::free_in(&mut tc.st.terms, 0, &out);
        if !visible && !free0 {
            // `notVisible u, NoAbs x t' <- b' = t'`.
            let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
            out = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, out);
            continue;
        }
        // `El (mkPiSort u b) $ Pi u b`, with `u` made visible or hidden.
        let mut dom = tc.st.terms.dom(e.dom).clone();
        let mut info = tc.st.terms.arg_info(dom.info).clone();
        info.hiding = if visible { agda_syntax::common::Hiding::NotHidden } else { agda_syntax::common::Hiding::Hidden };
        dom.info = tc.st.terms.intern_arg_info(info);
        let dom_sort = dom.sort.ok_or_else(|| ni("a context entry whose type carries no sort"))?;
        let dom_id = tc.st.terms.alloc_dom(Tier::Scratch, dom);
        // `b = tel <&> (`telePiVisible` t)`: a telescope's `Abs`, never
        // `NoAbs`, so a kept binder prints with its name.
        let kind = AbsKind::Abs;
        let sort = tc.st.terms.pi_sort(
            Tier::Scratch,
            dom_id,
            dom_sort,
            Abs { name: e.name, kind, body: out.sort },
        );
        let term = tc.st.terms.pi(Tier::Scratch, dom_id, Abs { name: e.name, kind, body: out });
        out = Type { sort, term };
    }
    print_helper_type(tc, &env, opts, ps, out, free_vars, base_checkpoint, module)
}

/// The helper's type, `runInPrintingEnvironment $ reify`'d: in the module
/// parameters' context (`escapeContext impossible (length
/// contextForAbstracting)`, whose checkpoint `base_checkpoint` is), with
/// `ePrintDomainFreePi`, `ePrintMetasBare`, no generalised arguments and no
/// let-folding; then `inTopContext $ prettyATop`.
#[allow(clippy::too_many_arguments)]
fn print_helper_type(
    mut tc: Tc<'_>,
    env: &MetaEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    out: crate::syntax_internal::Type,
    free_vars: usize,
    base_checkpoint: crate::monad::context::CheckpointId,
    module: Option<crate::monad::base::ModuleId>,
) -> TCM<agda_syntax::concrete::Expr> {
    let supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let mut opts2 = opts;
    // `withoutPrintingGeneralization`.
    opts2.show_generalized = false;
    // `escapeContext` is `updateContext (strengthenS impossible n) (drop n)`
    // (Monad/Context.hs): a new checkpoint under the goal's, whose
    // substitution every older checkpoint's is composed with.  What is
    // printed below lives there, and an `Open` thing (a module
    // application's display form) is opened from there.
    let mut r = Reifier {
        tc: &mut tc,
        ctx: env.ctx[..free_vars].to_vec(),
        opts: opts2,
        supply,
        scope: env.scope.clone(),
        interaction_of: env.iis.clone(),
        module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
            let mname = tc.st.terms.qname(x).module_name.clone();
            let mid = tc.st.side.intern_module(mname);
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).current_module = module,
                |tc| crate::rules::decl::get_module_free_vars(tc, mid),
            )
        }),
        base_ctx_len: free_vars,
        base_checkpoint,
        display_origins: env.display_origins.clone(),
        // `dontFoldLetBindings`.
        let_folds: Vec::new(),
        metas_bare: true,
        register_bare_metas: false,
        printing_pattern_lambdas: Vec::new(),
        domain_free_pi: true,
        underscore_binders: 0,
    };
    let e = r.reify_type(out, 0);
    ps.supply = std::mem::replace(
        &mut r.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        ),
    );
    drop(r);
    let e = e?;
    // `inTopContext $ prettyATop helperType`.
    let builtins = a2c_builtins_of(tc.st);
    let mut a2c = AbsToCon::make_env(env.scope.clone(), Vec::new(), builtins, opts.unicode, &mut ps.concrete_names);
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&tc.st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.def_site_files = ps.def_site_files.clone();
    a2c.meta_base = env.meta_base;
    a2c.expr_top(&e)
}

/// Does a binder named `w` occur in `t` (a `Pi` or `Lam` name, through
/// everything `onNamesTm` traverses: not into sorts, levels or a meta's
/// arguments)?
fn binds_w(tc: &mut Tc<'_>, t: crate::syntax_internal::TermId) -> bool {
    use crate::syntax_internal::{Elim, Term};
    let w = agda_utils::intern("w");
    tc.st.terms.force_deep(t);
    let mut seen: rustc_hash::FxHashSet<u32> = rustc_hash::FxHashSet::default();
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if !seen.insert(t.raw()) {
            continue;
        }
        let es: Vec<Elim> = match tc.st.terms.view(t) {
            Term::Lam(_, b) => {
                if b.name == w {
                    return true;
                }
                stack.push(b.body);
                continue;
            }
            Term::Pi(dom, b) => {
                if b.name == w {
                    return true;
                }
                stack.push(tc.st.terms.dom(dom).value);
                stack.push(b.body.term);
                continue;
            }
            Term::DontCare(v) => {
                stack.push(v);
                continue;
            }
            Term::Var(..) | Term::Def(..) | Term::Con(..) => tc.st.terms.spine(t).to_vec(),
            _ => continue,
        };
        for e in es {
            match e {
                Elim::Apply(_, v) => stack.push(v),
                Elim::IApply(x, y, r) => stack.extend([x, y, r]),
                Elim::Proj(..) => {}
            }
        }
    }
    false
}

/// `metaHelperType`'s other branch, "if some arguments are not variables or
/// not in the right order":
///
/// ```haskell
/// let tel = runIdentity . onNamesTel unW . contextToTel . Context $ contextForAbstracting
/// let a = runIdentity . onNames unW $ a0
/// vtys <- mapM (\ a -> fmap (Arg (getArgInfo a) . fmap OtherType) $ inferExpr $ namedArg a) args
/// TelV atel _ <- telView a
/// let arity = size atel
///     (delta1, delta2, _, a', vtys') = splitTelForWith tel a vtys
/// a <- runInPrintingEnvironment $ do
///   reify =<< cleanupType arity args =<< normalForm norm =<< fst <$> withFunctionType delta1 vtys' delta2 a' empty
/// ```
///
/// returning the type `cleanupType` makes, in the module parameters'
/// context.  `unW` renames a context variable or a binder of the goal named
/// `w`, so that `cleanupType`'s `renameVar` sees only the with-binders; this
/// port refuses such a context instead, and refuses a `w` binder anywhere but
/// on the result's top-level spine (`renameVars` walks the whole type).
fn helper_with_function_type(
    tc: &mut Tc<'_>,
    env: &MetaEnv,
    args: &[agda_syntax::common::NamedArg<a::Expr>],
    norm: Rewrite,
    free_vars: usize,
    base_checkpoint: crate::monad::context::CheckpointId,
) -> TCM<crate::syntax_internal::Type> {
    use crate::monad::builtin::EqualityView;
    use crate::syntax_internal::{Abs, AbsKind, Term, Tier, Type};
    let w = agda_utils::intern("w");
    let n = env.teletype.tel.entries.len();
    let tel = crate::syntax_internal::Tele { entries: env.teletype.tel.entries[free_vars..n].to_vec() };
    let a0 = env.teletype.ty;
    // `onNamesTel unW`, `onNames unW`: refused rather than renamed.
    let mut has_w = binds_w(tc, a0.term);
    for e in &tel.entries {
        let v = tc.st.terms.dom(e.dom).value;
        has_w = has_w || e.name == w || binds_w(tc, v);
    }
    if has_w {
        return Err(ni(
            "a helper function in a context or for a goal that binds a variable named w \
             (cleanupType's unW renaming is not ported)",
        ));
    }
    // `inferExpr` each argument in the hole.
    let scope = env.scope.clone();
    let vtys: Vec<agda_syntax::common::Arg<(crate::syntax_internal::TermId, EqualityView)>> =
        with_meta_info(tc, env, |tc| {
            crate::rules::term::set_scope(tc, &scope);
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                let (v, t) = crate::rules::term::infer_expr(tc, &a.thing.thing)?;
                out.push(agda_syntax::common::Arg::new(a.info.clone(), (v, EqualityView::OtherType(t))));
            }
            Ok(out)
        })?;
    // The escaped context: the module parameters, under the new checkpoint.
    let entries = tc.st.contexts.entries(env.context);
    let mut cx = crate::monad::context::Context::empty();
    for en in entries.into_iter().rev().take(free_vars) {
        cx.push(en);
    }
    let site = env.site.clone();
    tc.scoped(
        |e| {
            e.context = cx;
            e.current_checkpoint = base_checkpoint;
            e.cold = site.cold.clone();
        },
        |tc| {
            // `TelV atel _ <- telView a` (in the hole, i.e. under `tel`).
            let tel_c = tel.clone();
            let (atel, _) = tc.add_context_tele(&tel_c, |tc| crate::coverage::split::pi_view(tc, a0))?;
            let arity = atel.len();
            let (delta1, delta2, _perm, a1, vtys1) =
                crate::rules::with::split_tel_for_with(&mut tc.st.terms, &tel, a0, &vtys);
            let (t, _) =
                crate::rules::with::with_function_type(tc, &delta1, &vtys1, &delta2, a1, &Vec::new())?;
            let t = Type { sort: t.sort, term: normal_form(tc, norm, t.term)? };
            // `cleanupType arity args t`: `TelV ttel _ <- telView t`,
            // `n = size ttel - arity`.
            let (ttel, _) = crate::coverage::split::pi_view(tc, t)?;
            let Some(k) = ttel.len().checked_sub(arity) else {
                return crate::monad::base::impossible();
            };
            // `stripUnused n t`: peel the first `k` syntactic `Pi`s.
            let mut spine: Vec<(Type, crate::syntax_internal::DomId, agda_utils::Symbol, AbsKind)> = Vec::new();
            let mut cur = t;
            while spine.len() < k {
                let Term::Pi(dom, b) = tc.st.terms.view(cur.term) else { break };
                spine.push((cur, dom, b.name, b.kind));
                cur = b.body;
            }
            // `strip 0 = id`, `v -> v`: the rest is kept as it is.
            let mut body = cur;
            for &(outer, dom, name, kind) in spine.iter().rev() {
                let keep_pi = |tc: &mut Tc<'_>, dom, kind, body: Type| Type {
                    sort: outer.sort,
                    term: tc.st.terms.pi(Tier::Scratch, dom, Abs { name, kind, body }),
                };
                body = if name == w {
                    // `b | absName b == "w" -> I.Pi a b`.  The with-binder
                    // was made by `piAbstractTerm`'s `mkPi`, whose `mkAbs`
                    // is `NoAbs` when the variable does not occur; this
                    // port's `pi_abstract_term` always makes an `Abs`.
                    if kind == AbsKind::Abs && !crate::free::free_in(&mut tc.st.terms, 0, &body) {
                        let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
                        let b2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, body);
                        keep_pi(tc, dom, AbsKind::NoAbs, b2)
                    } else {
                        keep_pi(tc, dom, kind, body)
                    }
                } else if kind == AbsKind::NoAbs {
                    // `NoAbs _ b -> unEl b`.
                    Type { sort: outer.sort, term: body.term }
                } else if crate::free::free_in(&mut tc.st.terms, 0, &body) {
                    // `Abs s b | 0 `freeIn` b -> I.Pi (hide a) (Abs s b)`.
                    let mut d = tc.st.terms.dom(dom).clone();
                    let mut info = tc.st.terms.arg_info(d.info).clone();
                    info.hiding = agda_syntax::common::Hiding::Hidden;
                    d.info = tc.st.terms.intern_arg_info(info);
                    let dom2 = tc.st.terms.alloc_dom(Tier::Scratch, d);
                    keep_pi(tc, dom2, kind, body)
                } else {
                    // `otherwise -> strengthen impossible (unEl b)`.
                    let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
                    let b2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, body);
                    Type { sort: outer.sort, term: b2.term }
                };
            }
            // `evalState (renameVars …) args`: each binder named `w`, in
            // `onNamesTm`'s order, takes the next argument's name: a
            // variable's, else a named argument's, else `w`.  Only the
            // top-level `Pi` spine is renamed here; a `w` anywhere else is
            // refused.
            let mut names = args.iter();
            let mut tops: Vec<(Type, crate::syntax_internal::DomId, agda_utils::Symbol, AbsKind)> = Vec::new();
            let mut cur = body;
            while let Term::Pi(dom, b) = tc.st.terms.view(cur.term) {
                let v = tc.st.terms.dom(dom).value;
                if binds_w(tc, v) {
                    return Err(ni("a helper function type with a binder named w inside a domain"));
                }
                let name = if b.name == w {
                    let Some(arg) = names.next() else { return crate::monad::base::impossible() };
                    let mut e = &arg.thing.thing;
                    while let a::Expr::ScopedExpr(s) = e {
                        e = &s.expr;
                    }
                    match (e, &arg.thing.name) {
                        (a::Expr::Var(x), _) => agda_utils::intern(&x.concrete.to_string()),
                        (_, Some(nm)) => nm.thing.thing,
                        _ => w,
                    }
                } else {
                    b.name
                };
                tops.push((cur, dom, name, b.kind));
                cur = b.body;
            }
            if binds_w(tc, cur.term) {
                return Err(ni("a helper function type with a binder named w past its arguments"));
            }
            let mut out = cur;
            for &(outer, dom, name, kind) in tops.iter().rev() {
                out = Type {
                    sort: outer.sort,
                    term: tc.st.terms.pi(Tier::Scratch, dom, Abs { name, kind, body: out }),
                };
            }
            Ok(out)
        },
    )
}
