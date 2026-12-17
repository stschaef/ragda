//! Mirrors the goal-specific displays of `Agda.Interaction.BasicOps` and
//! `Agda.Interaction.EmacsTop`: `contextOfMeta` with `prettyResponseContext`
//! (`Cmd_context`), `prettyTypeOfMeta` (`Cmd_goal_type`), and the
//! `Goal_GoalType` buffer (`Cmd_goal_type_context` and its `_infer` and
//! `_check` variants), plus `typeInMeta` (`Cmd_infer`).
//!
//! # What refuses
//!
//! * A meta whose context names are not the elaborator's own
//!   ([`super::goals::MetaEnv::aligned`]): which of them are in scope, and so
//!   which are printed `(not in scope)`, is not known.
//! * A `let` in the hole's context (`mkLet` is not ported).
//! * A context entry with a non-default cohesion or polarity (the
//!   `attribute` prefix and the polarity extra are not ported).
//! * `--cubical` (`getIPBoundary`'s faces), and a constraint
//!   `getConstraintsMentioning` lists that is not printed as upstream does
//!   ([`GoalPrinter::constraints_mentioning`]).
//! * The `Simplified` rewrite mode ([`super::goals::normal_form`]).

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::pretty::{empty, fsep, parens, punctuate, text, vcat, Doc, Pretty};
use agda_syntax::common::{ArgInfo, Hiding, InteractionId, MetaId, Origin};
use agda_syntax::concrete::name::{LensInScope, Name as CName, NameInScope};
use rustc_hash::FxHashMap;

use super::abs_to_con::AbsToCon;
use super::goals::{
    a2c_builtins_of, a2c_in_meta, meta_env, normal_form, reify_term_in_meta, type_of_meta_doc,
    with_meta_info, MetaEnv, PrintState, Rewrite,
};
use super::reify::PrintOptions;
use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::state::TCState;

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// `ResponseContextEntry`.
pub struct ResponseContextEntry {
    /// `respOrigName`: the name's own concrete name.
    pub orig: CName,
    /// `respReifName`: the name it is printed as.
    pub reif: CName,
    pub info: ArgInfo,
    pub ty: a::Expr,
    /// `respLetValue`.
    pub value: Option<a::Expr>,
    /// `respInScope`.
    pub in_scope: NameInScope,
}

/// The modalities `prettyResponseContext` prints that are not ported.
fn check_modality(ai: &ArgInfo) -> TCM<()> {
    if ai.modality.cohesion != agda_syntax::common::Cohesion::Continuous {
        return Err(ni("a context entry with a cohesion attribute"));
    }
    if ai.modality.polarity.ann != agda_syntax::common::ModalPolarity::MixedPolarity {
        return Err(ni("a context entry with a polarity annotation"));
    }
    Ok(())
}

/// `isNoName`.
fn is_no_name(x: &a::Name) -> bool {
    matches!(x.concrete, CName::NoName { .. }) || x.concrete.to_raw_name() == "_"
}

/// The printing context of an interaction meta, from `lookupInteractionId`.
pub struct GoalPrinter<'a> {
    pub st: &'a mut TCState,
    pub opts: PrintOptions,
    pub ps: &'a mut PrintState,
    pub iis: FxHashMap<MetaId, InteractionId>,
    /// The `?`s of the expression a command elaborates, registered (in the
    /// state that is thrown away) before it is checked.
    pub new_points: Vec<agda_syntax::position::Range>,
}

impl GoalPrinter<'_> {
    /// `contextOfMeta ii norm`.
    pub fn context_of_meta(&mut self, m: MetaId, norm: Rewrite) -> TCM<Vec<ResponseContextEntry>> {
        let mut env = meta_env(self.st, m, self.ps, &self.iis)?;
        if !env.aligned {
            return Err(ni(
                "listing the context of a hole whose variable names were not recorded entry for entry",
            ));
        }
        let mv = self.st.meta(m).clone();
        // `flattenContext`: outermost first, each type raised into the whole
        // context.
        let mut entries = self.st.contexts.entries(mv.info.context);
        entries.reverse();
        let n = entries.len();
        if n != env.ctx.len() {
            return Err(ni("a meta whose type does not line up with its context"));
        }
        let mut out = Vec::new();
        // The types are the telescope recorded with the meta, which is what
        // its type is over (generalisation rewrites both together).
        let tel: Vec<_> = env.teletype.tel.entries.clone();
        for (i, en) in tel.iter().enumerate() {
            let dom = *self.st.terms.dom(en.dom);
            let ai = self.st.terms.arg_info(dom.info).clone();
            let name = env.ctx[i].clone();
            // `shouldHide ai n = not (isInstance ai) && (isNoName n ||
            // nameIsRecordName n)`.
            let is_instance = matches!(ai.hiding, Hiding::Instance(_));
            let record_name = name.is_record_name || ai.origin == Origin::RecordSelf;
            if !is_instance && (is_no_name(&name) || record_name) {
                continue;
            }
            check_modality(&ai)?;
            // A hole made while a signature's generalisable variables were
            // still packed into the `.GeneralizeTel` record: upstream's
            // generalisation re-creates such metas over the variables
            // themselves, which this port does not.
            let head = {
                let mut tc = Tc::new(self.st);
                crate::reduce::reduce(&mut tc, dom.value)?
            };
            if let crate::syntax_internal::Term::Def(q, _) = self.st.terms.view(head) {
                if self.st.terms.qname(q).name.concrete.to_raw_name() == ".GeneralizeTel" {
                    return Err(ni(
                        "listing the context of a hole made inside a generalisation telescope",
                    ));
                }
            }
            // `x <- abstractToConcrete_ name`.
            let reif = self.concrete_name(&env, &name);
            let in_scope = reif.is_in_scope();
            // `ty <- reifyUnblocked =<< normalForm norm t`.
            let t = crate::substitute::raise(
                &mut self.st.terms,
                crate::syntax_internal::Tier::Scratch,
                (n - i) as u32,
                dom.value,
            );
            let ty = self.reify_in(&env, norm, t)?;
            out.push(ResponseContextEntry {
                orig: name.concrete.clone(),
                reif,
                info: ai,
                ty,
                value: None,
                in_scope,
            });
        }
        // `mkLet`, for each of `Map.toAscList <$> viewTC eLetBindings`.
        for li in 0..env.lets.len() {
            let l = env.lets[li].clone();
            let mut ai = agda_syntax::common::default_arg_info();
            ai.modality = l.modality.clone();
            if l.instance {
                ai.hiding = Hiding::Instance(Default::default());
            }
            if !l.instance && (is_no_name(&l.name) || l.name.is_record_name) {
                continue;
            }
            check_modality(&ai)?;
            let reif = self.concrete_name(&env, &l.name);
            let in_scope = reif.is_in_scope();
            let ty = self.reify_in(&env, norm, l.ty)?;
            // `removeLetBindingsFrom name $ reifyUnblocked =<< normalForm
            // norm tm`: only the bindings before this one fold.  (A
            // `LetAxiom` prints no value; this port has none.)
            env.fold_upto = li;
            let value = self.reify_in(&env, norm, l.value);
            env.fold_upto = env.lets.len();
            out.push(ResponseContextEntry {
                orig: l.name.concrete.clone(),
                reif,
                info: ai,
                ty,
                value: Some(value?),
                in_scope,
            });
        }
        Ok(out)
    }

    /// `abstractToConcrete_ name`, in the hole's scope and context.
    fn concrete_name(&mut self, env: &MetaEnv, name: &a::Name) -> CName {
        let mut a2c = AbsToCon::make_env(
            env.scope.clone(),
            env.taken_names(),
            a2c_builtins_of(self.st),
            self.opts.unicode,
            &mut self.ps.concrete_names,
        );
        a2c.to_concrete_name(name)
    }

    fn reify_in(
        &mut self,
        env: &MetaEnv,
        norm: Rewrite,
        v: crate::syntax_internal::TermId,
    ) -> TCM<a::Expr> {
        let mut tc = Tc::new(self.st);
        let v = with_meta_info(&mut tc, env, |tc| normal_form(tc, norm, v))?;
        reify_term_in_meta(&mut tc, env, self.opts, self.ps, v)
    }

    /// `prettyResponseContext ii rev ctx`.
    pub fn pretty_response_context(
        &mut self,
        m: MetaId,
        rev: bool,
        ctx: &[ResponseContextEntry],
    ) -> TCM<Doc> {
        let env = meta_env(self.st, m, self.ps, &self.iis)?;
        // `mod <- currentModality`.
        let modality = env.site.cold.modality.clone();
        let mut rows: Vec<Vec<(String, Doc, Doc)>> = Vec::with_capacity(ctx.len());
        // ragda's `--rich-messages`: a context entry's name is a bound
        // variable linked to its binding site (`docs/rich-messages.md`).
        let rich = agda_syntax::common::pretty::rich_messages();
        let files = self.ps.def_site_files.clone();
        let label = |s: String, n: &CName| -> (String, Doc, Doc) {
            let d = if rich {
                let d = agda_syntax::common::pretty::hl_bound(text(&s));
                super::abs_to_con::defined_at_in(d, &agda_syntax::position::HasRange::range(n), files.as_ref())
            } else {
                text(&s)
            };
            (s, d, empty())
        };
        for en in ctx {
            let pretty_ctx_name = if en.orig == en.reif {
                en.reif.to_string()
            } else if en.orig.is_in_scope() == NameInScope::InScope {
                format!("{} = {}", en.orig, en.reif)
            } else {
                en.reif.to_string()
            };
            let mut extras: Vec<Doc> = Vec::new();
            if en.in_scope == NameInScope::NotInScope {
                extras.push(text("not in scope"));
            }
            if !agda_syntax::common::more_quantity(
                &en.info.modality.quantity,
                &modality.quantity,
            ) {
                extras.push(text("erased"));
            }
            let r = agda_syntax::common::inverse_compose_relevance(
                &modality.relevance,
                &en.info.modality.relevance,
            );
            match r {
                agda_syntax::common::Relevance::Relevant(_) => {}
                agda_syntax::common::Relevance::Irrelevant(_) => {
                    extras.push(text("irrelevant"))
                }
                agda_syntax::common::Relevance::ShapeIrrelevant(_) => {
                    extras.push(text("shape-irrelevant"))
                }
            }
            if matches!(en.info.hiding, Hiding::Instance(_)) {
                extras.push(text("instance"));
            }
            let ty = a2c_in_meta(self.st, &env, self.opts, self.ps, &en.ty)?.pretty();
            let ty = if extras.is_empty() {
                ty
            } else {
                ty.beside_sp(text(" ").beside_sp(parens(fsep(punctuate(text(","), extras)))))
            };
            let mut row = vec![{
                let (s, l, _) = label(pretty_ctx_name, &en.reif);
                (s, l, text(":").beside_sp(ty))
            }];
            // `[ (prettyShow x, "=" <+> val) | val <- maybeToList maybeVal ]`.
            if let Some(v) = &en.value {
                let val = a2c_in_meta(self.st, &env, self.opts, self.ps, v)?.pretty();
                let (s, l, _) = label(en.reif.to_string(), &en.reif);
                row.push((s, l, text("=").beside_sp(val)));
            }
            rows.push(row);
        }
        if rev {
            rows.reverse();
        }
        Ok(agda_syntax::common::pretty::align_docs(10, rows.into_iter().flatten().collect()))
    }

    /// `prettyTypeOfMeta norm ii`.
    pub fn pretty_type_of_meta(&mut self, m: MetaId, norm: Rewrite) -> TCM<Doc> {
        let iis = self.iis.clone();
        type_of_meta_doc(self.st, m, norm, self.opts, self.ps, &iis)
    }

    /// The check `cmd_goal_type_context_and` needs before it prints, for the
    /// section this port does not render: `getIPBoundary`'s faces.
    pub fn check_goal_sections(&mut self, _m: MetaId) -> TCM<()> {
        // `getIPBoundary`: the point's `ipBoundary`, as `tryAddBoundary`
        // recorded it (`crate::meta_vars::boundary`), unless a face could
        // not be decided.
        if self.st.ip_boundary_unknown {
            return Err(ni(
                "the goal buffer after a boundary face this port could not decide \
                 (isInteractionMetaB through a blocked meta)",
            ));
        }
        Ok(())
    }

    /// `getConstraintsMentioning norm m` (`BasicOps.hs:655`), each
    /// `OutputForm` printed by `prettyTCM` (`EmacsTop.hs`'s
    /// `constraintsDoc`):
    ///
    /// ```haskell
    /// getConstrs g f = do
    ///   cs <- stripConstraintPids . filter f <$> (mapM g =<< M.getAllConstraints)
    ///   cs <- … filterM (not . isRedundant) cs   -- the interaction point's boundary
    ///   forM cs $ \(PConstr s ub c) -> do
    ///     c <- normalForm norm c
    ///     case allApplyElims =<< hasHeadMeta (clValue c) of
    ///       Just as_m -> unifyElimsMeta m as_m c $ \ eqs c -> … reify …
    ///       _ -> do cl <- reify $ PConstr s ub c; enterClosure cl abstractToConcrete_
    /// ```
    ///
    /// Refused, besides what [`super::goals::constraint_doc`] refuses: an
    /// awake constraint; a constraint whose `mentionsMeta m` is not known
    /// here (see [`crate::meta_vars::mentions_meta`]; `ElimCmp`,
    /// `CheckLockedVars`); a problem id whose number is not known to be
    /// upstream's ([`TCState::problem_number`]).  Under `--cubical`
    /// `unifyElimsMeta` is ported only where it is the identity
    /// (`goals::unify_elims_meta_env`).
    /// `isRedundant` drops a face constraint already in the point's
    /// boundary (`crate::meta_vars::boundary::is_redundant_face`).
    pub fn constraints_mentioning(&mut self, m: MetaId, norm: Rewrite) -> TCM<Vec<Doc>> {
        use crate::monad::state::Constraint;
        if self.st.awake_constraint_count() > 0 {
            return Err(ni("the goal buffer with an awake constraint (getConstraintsMentioning)"));
        }
        let keys: Vec<Vec<(u32, bool)>> = self
            .st
            .interaction_points()
            .find(|(_, ip)| ip.meta == Some(m))
            .map(|(_, ip)| ip.boundary.keys().cloned().collect())
            .unwrap_or_default();
        // `getAllConstraints`: the sleeping ones most recently parked first.
        let mut cs: Vec<_> = self
            .st
            .sleeping_constraints()
            .filter(|c| self.st.constraint_is_live(*c))
            .collect();
        cs.sort_by_key(|c| std::cmp::Reverse(self.st.constraint_sleep_seq(*c)));
        let cubical = self.st.pragma_options().cubical.is_some();
        // `filter f`, `f = mentionsMeta m`.
        let mut mentioning = Vec::new();
        for c in cs {
            let pc = self.st.constraint(c).clone();
            // `filter (mentionsMeta m)` after `instantiateBlockingFull`.
            let mut terms: Vec<crate::syntax_internal::TermId> = Vec::new();
            let mut types: Vec<crate::syntax_internal::Type> = Vec::new();
            let always = match &pc.constraint.value {
                Constraint::ValueCmp { as_kind, ty, lhs, rhs, .. } => {
                    // `instance MentionsMeta CompareAs`: only `AsTermsOf a`.
                    if *as_kind == crate::monad::state::CompareAsKind::TermsOf {
                        types.push(ty.get());
                    }
                    terms.extend([lhs.get(), rhs.get()]);
                    false
                }
                Constraint::ValueCmpOnFace { phi, ty, lhs, rhs, .. } => {
                    types.push(ty.get());
                    terms.extend([phi.get(), lhs.get(), rhs.get()]);
                    false
                }
                Constraint::SortCmp { lhs, rhs, .. } | Constraint::LevelCmp { lhs, rhs, .. } => {
                    terms.extend([lhs.get(), rhs.get()]);
                    false
                }
                Constraint::IsEmpty(_, t) => {
                    types.push(t.get());
                    false
                }
                Constraint::CheckSizeLtSat(t) => {
                    terms.push(t.get());
                    false
                }
                Constraint::HasBiggerSort(s) | Constraint::HasPTSRule(s) => {
                    terms.push(s.get());
                    false
                }
                Constraint::CheckDataSort { sort, .. } => {
                    terms.push(sort.get());
                    false
                }
                Constraint::UsableAtModality { sort, term, .. } => {
                    if let Some(s) = sort {
                        terms.push(s.get());
                    }
                    terms.push(term.get());
                    false
                }
                // `UnquoteTactic tac hole goal -> False`.
                Constraint::UnquoteTactic { .. } => continue,
                Constraint::UnBlock(_)
                | Constraint::FindInstance { .. }
                | Constraint::ResolveInstanceHead { .. }
                | Constraint::CheckFunDef { .. }
                | Constraint::CheckMetaInst(_) => true,
                _ => {
                    return Err(ni(
                        "the goal buffer beside a constraint whose mention of the goal is not \
                         computed (getConstraintsMentioning)",
                    ))
                }
            };
            let mut tc = Tc::new(self.st);
            if !always {
                let mut roots = Vec::with_capacity(terms.len() + 2 * types.len());
                let mut sorts = Vec::new();
                for t in &terms {
                    roots.push(crate::meta_vars::instantiate_full::instantiate_full(&mut tc, *t)?);
                }
                for t in &types {
                    let t = crate::meta_vars::instantiate_full::instantiate_full_type(&mut tc, *t)?;
                    roots.push(t.term);
                    sorts.push(t.sort);
                }
                match crate::meta_vars::mentions_meta(&mut tc, &roots, &sorts, m) {
                    Some(true) => {}
                    Some(false) => continue,
                    None => {
                        return Err(ni(
                            "the goal buffer beside a constraint that may mention the goal \
                             through a blocked meta (getConstraintsMentioning)",
                        ))
                    }
                }
            }
            mentioning.push(c);
        }
        // `stripConstraintPids`: sorted by `isBlocked`, each constraint's
        // problems cut down to the ones some constraint here is blocked on.
        super::goals::sort_by_is_blocked(self.st, &mut mentioning);
        let mut docs = Vec::new();
        for &c in &mentioning {
            // `filterM (not . isRedundant)`.
            let mut tc = Tc::new(self.st);
            if crate::meta_vars::boundary::is_redundant_face(&mut tc, c, m, &keys)? {
                continue;
            }
            let pids = super::goals::strip_pids(self.st, &mentioning, c);
            docs.push(super::goals::constraint_doc(
                self.st,
                c,
                super::goals::ConstraintStyle::OutputForm(norm, true),
                cubical.then_some(m),
                &pids,
                self.opts,
                self.ps,
                &self.iis,
            )?);
        }
        Ok(docs)
    }

    /// `getIPBoundary norm ii` (`BasicOps.hs:770`): each recorded face as
    /// `pretty (IPFace' eqns rhs)`, in `Map` order.
    ///
    /// ```haskell
    /// as <- getContextArgs
    /// let c = abstractToConcrete_ <=< reifyUnblocked <=< normalForm norm
    ///     go (im, rhs) = do
    ///       rhs <- c (rhs `apply` as)
    ///       eqns <- forM (IntMap.toList im) $ \(a, b) -> do
    ///         a <- c (I.Var a [])
    ///         (,) a <$> c (if b then io else iz)
    ///       pure $ IPFace' eqns rhs
    /// traverse go $ MapS.toList (getBoundary (ipBoundary ip))
    /// ```
    pub fn ip_boundary(&mut self, m: MetaId, norm: Rewrite) -> TCM<Vec<Doc>> {
        use crate::syntax_internal::{Elim, Tier};
        let faces: Vec<(Vec<(u32, bool)>, crate::syntax_internal::TermId)> = self
            .st
            .interaction_points()
            .find(|(_, ip)| ip.meta == Some(m))
            .map(|(_, ip)| ip.boundary.iter().map(|(k, v)| (k.clone(), *v)).collect())
            .unwrap_or_default();
        if faces.is_empty() {
            return Ok(Vec::new());
        }
        let env = meta_env(self.st, m, self.ps, &self.iis)?;
        let tel = env.teletype.tel.clone();
        let mut out = Vec::with_capacity(faces.len());
        for (key, rhs) in faces {
            let rhs = {
                let mut tc = Tc::new(self.st);
                let v = with_meta_info(&mut tc, &env, |tc| {
                    let n = tel.len();
                    let mut es = Vec::with_capacity(n);
                    for (j, e) in tel.entries.iter().enumerate() {
                        let info = tc.st.terms.dom(e.dom).info;
                        let x = tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]);
                        es.push(Elim::Apply(info, x));
                    }
                    let t = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, rhs, &es);
                    normal_form(tc, norm, t)
                })?;
                self.print_in_meta(&env, v)?
            };
            out.push(self.face_doc(&env, norm, &key, rhs)?);
        }
        Ok(out)
    }

    /// `pretty (IPFace' eqs val)`: `prettyList_ [ pretty l <+> "=" <+>
    /// pretty r | (l, r) <- eqs ] <+> "⊢" <+> pretty val`, each `l` the
    /// face's variable and each `r` the endpoint, through `c`.
    fn face_doc(&mut self, env: &MetaEnv, norm: Rewrite, key: &[(u32, bool)], rhs: Doc) -> TCM<Doc> {
        use crate::conversion::cubical::{interval_unview, IntervalView};
        use crate::syntax_internal::Tier;
        let mut eqs = Vec::with_capacity(key.len());
        for (a, b) in key {
            let (x, e) = {
                let mut tc = Tc::new(self.st);
                with_meta_info(&mut tc, env, |tc| {
                    let x = tc.st.terms.var(Tier::Scratch, *a, &[]);
                    let x = normal_form(tc, norm, x)?;
                    let e = interval_unview(tc, if *b { IntervalView::IOne } else { IntervalView::IZero })
                        .ok_or_else(|| ni("an interval endpoint without the interval builtins"))?;
                    let e = normal_form(tc, norm, e)?;
                    Ok((x, e))
                })?
            };
            let l = self.print_in_meta(env, x)?;
            let r = self.print_in_meta(env, e)?;
            eqs.push(l.beside_sp(text("=")).beside_sp(r));
        }
        Ok(fsep(punctuate(text(","), eqs)).beside_sp(text("⊢")).beside_sp(rhs))
    }

    /// `abstractToConcrete_ <=< reifyUnblocked` of a term already in normal
    /// form, in the meta's context, pretty-printed.
    fn print_in_meta(&mut self, env: &MetaEnv, v: crate::syntax_internal::TermId) -> TCM<Doc> {
        let ae = {
            let mut tc = Tc::new(self.st);
            reify_term_in_meta(&mut tc, env, self.opts, self.ps, v)?
        };
        Ok(a2c_in_meta(self.st, env, self.opts, self.ps, &ae)?.pretty())
    }

    /// `Goal_GoalType norm aux ctx [] []`, rendered (`EmacsTop.hs`).
    ///
    /// Upstream elaborates `aux`'s expression before it collects the
    /// context, and prints it after the goal; the elaboration is in a state
    /// that is thrown away either way, so here both happen at printing.
    pub fn goal_type_doc(
        &mut self,
        m: MetaId,
        norm: Rewrite,
        aux: GoalAux<'_>,
        ctx: &[ResponseContextEntry],
        constraints: Vec<Doc>,
    ) -> TCM<Doc> {
        // `cmd_goal_type_context_and`: `ctx`, then `getIPBoundary`; the
        // `Have:` expression and its faces were computed before both
        // (`Cmd_goal_type_context_infer`).
        let aux_doc = match aux {
            GoalAux::GoalOnly => empty(),
            // `GoalAndHave expr bndry -> ("Have:" <+> doc) $$ vcat
            // (boundaryDoc ("Boundary (actual)") bndry)`.
            GoalAux::GoalAndHave(e) => {
                let (ty, faces) = self.type_and_faces_in_meta(m, norm, e)?;
                vcat(vec![text("Have:").beside_sp(ty), vcat(boundary_doc("Boundary (actual)", faces))])
            }
            GoalAux::GoalAndElaboration(e) => {
                text("Elaborates to:").beside_sp(self.elaborate_in_meta(m, norm, e)?)
            }
        };
        let bndry = self.ip_boundary(m, norm)?;
        let ctx_doc = self.pretty_response_context(m, true, ctx)?;
        let goal_doc = self.pretty_type_of_meta(m, norm)?;
        let mut parts = vec![
            text("Goal:").beside_sp(goal_doc),
            vcat(boundary_doc("Boundary (wanted)", bndry)),
            aux_doc,
        ];
        if !ctx_doc.is_empty() {
            parts.push(text(delimiter("Context")));
        }
        parts.push(ctx_doc);
        // `constraintsDoc`.
        if !constraints.is_empty() {
            parts.push(text(delimiter("Constraints")));
            parts.push(vcat(constraints));
        }
        Ok(vcat(parts))
    }

    /// `B.typeInMeta ii norm e`: infer `e`'s type in the hole and print it
    /// (`reifyUnblocked`, then `prettyATop`).
    ///
    /// `typeInCurrent`'s `wakeIrrelevantVars` makes the hole's irrelevant
    /// variables usable (test/interaction/InferIrrelevant).
    pub fn type_in_meta(&mut self, m: MetaId, norm: Rewrite, e: &a::Expr) -> TCM<Doc> {
        self.type_in_meta_with(m, norm, e, true)
    }

    /// `typeAndFacesInMeta ii norm expr` (`BasicOps.hs:817`): the type of
    /// `expr`, and `expr` on each face of the point's boundary.
    ///
    /// ```haskell
    /// (ex, ty) <- inferExpr expr
    /// ty <- normalForm norm ty
    /// let go im = do
    ///       let c = abstractToConcrete_ <=< reifyUnblocked <=< normalForm norm
    ///           fa = IntMap.toList im
    ///           face (i, m) = inplaceS i $ if m then io else iz
    ///           sub = foldr (\f s -> composeS (face f) s) idS fa
    ///       eqns <- forM fa $ \(a, b) -> do
    ///         a <- c (I.Var a [])
    ///         (,) a <$> c (if b then io else iz)
    ///       fmap (IPFace' eqns) . c =<< simplify (applySubst sub ex)
    /// faces <- traverse go $ MapS.keys (getBoundary (ipBoundary ip))
    /// ty <- reifyUnblocked ty
    /// ```
    fn type_and_faces_in_meta(&mut self, m: MetaId, norm: Rewrite, e: &a::Expr) -> TCM<(Doc, Vec<Doc>)> {
        use crate::conversion::cubical::{interval_unview, IntervalView};
        use crate::syntax_internal::{Subst, Tier};
        let keys: Vec<Vec<(u32, bool)>> = self
            .st
            .interaction_points()
            .find(|(_, ip)| ip.meta == Some(m))
            .map(|(_, ip)| ip.boundary.keys().cloned().collect())
            .unwrap_or_default();
        let mut env = meta_env(self.st, m, self.ps, &self.iis)?;
        let scope = env.scope.clone();
        let new_points = self.new_points.clone();
        let (t, face_terms) = {
            let mut tc = Tc::new(self.st);
            let r = with_meta_info(&mut tc, &env, |tc| {
                crate::rules::term::set_scope(tc, &scope);
                crate::meta_vars::register_interaction_points(tc, &new_points);
                let (ex, t) = crate::rules::term::infer_expr(tc, e)?;
                let t = normal_form(tc, norm, t.term)?;
                let mut faces = Vec::with_capacity(keys.len());
                for key in &keys {
                    // `sub = foldr (\f s -> composeS (face f) s) idS fa`:
                    // the faces are on distinct variables, so the
                    // composition sets each to its endpoint and keeps the
                    // rest.
                    let mut sub = crate::substitute::id_s();
                    for (i, b) in key.iter().rev() {
                        let u = interval_unview(tc, if *b { IntervalView::IOne } else { IntervalView::IZero })
                            .ok_or_else(|| ni("an interval endpoint without the interval builtins"))?;
                        // `inplaceS i u = singletonS i u `composeS` liftS
                        // (i + 1) (raiseS 1)`: variable `i` is `u`, the
                        // others stay.
                        let mut us: Vec<crate::syntax_internal::TermId> = (0..*i)
                            .map(|k| tc.st.terms.var(Tier::Scratch, k, &[]))
                            .collect();
                        us.push(u);
                        let run = tc.st.terms.push_subst_run(&us);
                        let tail = crate::substitute::raise_s(&mut tc.st.terms, i + 1);
                        let face = tc.st.terms.push_subst(Subst::Cons { terms: run, tail });
                        sub = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, face, sub);
                    }
                    let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, ex);
                    let v = crate::reduce::simplify(tc, v)?;
                    let v = normal_form(tc, norm, v)?;
                    faces.push(v);
                }
                Ok((t, faces))
            });
            env.iis = super::goals::interaction_metas(tc.st);
            r?
        };
        let mut faces = Vec::with_capacity(keys.len());
        for (key, v) in keys.iter().zip(face_terms) {
            let rhs = self.print_in_meta(&env, v)?;
            faces.push(self.face_doc(&env, norm, key, rhs)?);
        }
        let ty = self.print_in_meta(&env, t)?;
        Ok((ty, faces))
    }

    /// `typeInCurrent` (`wake`) or `typeAndFacesInMeta`'s type half (no
    /// `wakeIrrelevantVars`).
    fn type_in_meta_with(&mut self, m: MetaId, norm: Rewrite, e: &a::Expr, wake: bool) -> TCM<Doc> {
        let mut env = meta_env(self.st, m, self.ps, &self.iis)?;
        let mut tc = Tc::new(self.st);
        let scope = env.scope.clone();
        let new_points = self.new_points.clone();
        let t = with_meta_info(&mut tc, &env, |tc| {
            crate::rules::term::set_scope(tc, &scope);
            crate::meta_vars::register_interaction_points(tc, &new_points);
            let (_, t) = if wake {
                crate::rules::modality::wake_irrelevant_vars(tc, |tc| crate::rules::term::infer_expr(tc, e))?
            } else {
                crate::rules::term::infer_expr(tc, e)?
            };
            normal_form(tc, norm, t.term)
        })?;
        env.iis = super::goals::interaction_metas(tc.st);
        let ae = reify_term_in_meta(&mut tc, &env, self.opts, self.ps, t)?;
        Ok(a2c_in_meta(self.st, &env, self.opts, self.ps, &ae)?.pretty())
    }

    /// `Cmd_goal_type_context_check`'s elaboration: check `e` against the
    /// hole's type, and print `reify =<< normalForm norm term`.
    pub fn elaborate_in_meta(&mut self, m: MetaId, norm: Rewrite, e: &a::Expr) -> TCM<Doc> {
        let mut env = meta_env(self.st, m, self.ps, &self.iis)?;
        let goal = env.teletype.ty;
        let mut tc = Tc::new(self.st);
        let scope = env.scope.clone();
        let new_points = self.new_points.clone();
        let v = with_meta_info(&mut tc, &env, |tc| {
            crate::rules::term::set_scope(tc, &scope);
            crate::meta_vars::register_interaction_points(tc, &new_points);
            let v = crate::rules::term::check_expr(tc, e, goal)?;
            normal_form(tc, norm, v)
        })?;
        env.iis = super::goals::interaction_metas(tc.st);
        let ae = reify_term_in_meta(&mut tc, &env, self.opts, self.ps, v)?;
        Ok(a2c_in_meta(self.st, &env, self.opts, self.ps, &ae)?.pretty())
    }
}

/// `GoalTypeAux`, with the expression scope-checked.
#[derive(Clone, Copy, Debug)]
pub enum GoalAux<'e> {
    GoalOnly,
    GoalAndHave(&'e a::Expr),
    GoalAndElaboration(&'e a::Expr),
}

/// `boundaryDoc hd bndry` (`EmacsTop.hs:278`): nothing for no faces, else
/// the delimiter and the faces.
fn boundary_doc(hd: &str, bndry: Vec<Doc>) -> Vec<Doc> {
    if bndry.is_empty() {
        Vec::new()
    } else {
        vec![text(delimiter(hd)), vcat(bndry)]
    }
}

/// `delimiter s` (`Agda.Utils.String`).
pub fn delimiter(s: &str) -> String {
    let n = 54usize.saturating_sub(s.chars().count());
    format!("{} {s} {}", "\u{2014}".repeat(4), "\u{2014}".repeat(n))
}

#[allow(dead_code)]
fn _pretty<T: Pretty>(_: &T) {}
