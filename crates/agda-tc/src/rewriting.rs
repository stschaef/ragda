//! `Agda.TypeChecking.Rewriting`: checking `{-# REWRITE #-}` rules.
//!
//! # What is ported
//!
//! A rewrite rule extends definitional equality, so a rule this port
//! *accepts* without checking it exactly as upstream does can prove `⊥`.
//! A rule is added to the signature only if every check below decided it
//! legal and its left-hand side lies in the fragment [`PatternFrom`] builds
//! (`PVar` with bound-variable arguments, `PLam` at function types, `PBoundVar`, `PDef`, `PTerm`; no eta records, no path-typed `PLam`, no `PPi`/`PSort`); any
//! other rule is **refused** (`TCErr::NotImplemented`, exit 86).  The
//! matcher ([`rewrite`]) covers exactly that fragment, and refuses where
//! upstream would eta-expand.
//!
//! Upstream's validity
//! failures are the warning `IllegalRewriteRule` (`illegalRule`,
//! `Monad/Context.hs:630`), which is not in `errorWarnings`: the rule is
//! dropped and checking goes on.  Every check below that answers "illegal" is
//! upstream's own decision on the same input, so dropping the rule there is
//! exactly what `agda` does, and the module is checked without it.  A check
//! this port cannot decide exactly answers "refuse" instead of either "legal"
//! or "illegal".
//!
//! | upstream (`Rewriting.hs`) | here |
//! |---|---|
//! | `requireOptionRewriting` (`:94`) | ported |
//! | `getBuiltinRewriteRelations` (`:227`), erroring | ported (`NoBindingForBuiltin`) |
//! | `isEmptyFunction` (#1651, `:236`) | ported |
//! | the mutual-block check (#6643, `:240`) | ported |
//! | `checkIsRewriteRelation` (`:194`) | ported up to `DoesNotTargetRewriteRelation`; `B = A[us/Δ]` is not computed |
//! | `reduce lhs` under `InlineReductions` (`:290`) | ported |
//! | head: `checkAxFunOrCon` (`:420`) | ported for `Def` heads, except a `Primitive` head (this port cannot tell `PrimitiveSort` apart) and an `AbstractDefn`, which refuse |
//! | head: `Con` with `checkParametersAreGeneral` | refused |
//! | head: anything else, `LHSNotDefinitionOrConstructor` | ported |
//! | `ifNotAlreadyAdded` | ported (`DuplicateRewriteRule`) |
//! | `checkNoLhsReduction` (`:391`) | a change of head is `LHSReduces`; a same-head reduct whose spine changed needs `compareElims` and refuses |
//! | `patternFrom` and the variable checks (`:311-363`) | ported for the fragment; see [`PatternFrom`] and `check_rewrite_rule` |
//!
//! The context is required to be empty (no `where`, no parameterised
//! module): upstream's `gamma0 <- getContextTelescope` (`:281`) is folded
//! into the rule, and nothing here models that.

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::{DefSing, Defn, NLPSort, NLPType, NLPat, PElim, RewriteRule, TCWarning};
use crate::syntax_internal::{
    ArgInfoId, Blocked, Blocker, Elim, QNameId, Sort, Term, TermId, Tier, Type, Univ,
};

/// `addRewriteRules qs` (`Rewriting.hs:136`): check each rule, dropping the
/// illegal ones with their warning, then add the legal ones to the signature
/// (after all are checked, #3795).  A rule this port cannot decide refuses
/// the whole pragma.
///
/// `ranges[i]` is `getRange qs[i]`, the name as written in the pragma:
/// `checkRewriteRule q = … setCurrentRange q …` (`Rewriting.hs:225`), which
/// is where that rule's warnings are printed.  `frame` is the pragma's
/// `prettyTCM (CheckPragma …)`, when the caller can render it.
pub fn add_rewrite_rules(
    tc: &mut Tc<'_>,
    qs: &[QNameId],
    ranges: &[crate::monad::base::RangeId],
    frame: Option<std::rc::Rc<[QNameId]>>,
) -> TCM<()> {
    if !tc.st.policy().rewriting {
        return Err(TCErr::NotImplemented("REWRITE under a dialect without rewriting"));
    }
    // `rews <- mapMaybeM checkRewriteRule qs`.
    let mut rews = Vec::new();
    for (i, &q) in qs.iter().enumerate() {
        let range = ranges.get(i).copied();
        let checked = tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                if let Some(r) = range {
                    cold.range = r;
                }
                cold.warning_frame = frame.clone();
            },
            // `setCurrentRange q` for `envRange` as well: an error raised
            // without one (`getBuiltinRewriteRelations`'s
            // `NoBindingForBuiltin`) takes it from the call chain.
            |tc| match range {
                Some(r) => {
                    let r = tc.call_range_of(r);
                    tc.trace_range(r, |tc| check_rewrite_rule(tc, q))
                }
                None => check_rewrite_rule(tc, q),
            },
        )?;
        match checked {
            Checked::Illegal => {}
            Checked::Legal(r) => rews.push(r),
            Checked::Undecided(why) => return Err(TCErr::NotImplemented(why)),
        }
    }
    // ```haskell
    // forM_ rews $ \rew -> do
    //   let f = grHead rew
    //       matchables = getMatchables rew
    //   addRewriteRulesFor f [rew] matchables
    // ```
    //
    // `addRewriteRulesFor` (`Monad/State.hs:279`) does three things, and all
    // three are ported, because two of them are read outside the rewriter:
    //
    // 1. the rule goes into `sigRewriteRules` (newest first);
    // 2. `updateDefsForRewrites`: the head, if a function, becomes
    //    `NotInjective` (read by the injectivity inversion in conversion,
    //    which would otherwise solve metas by the clauses alone), and
    //    `setCopatternLHS` — vacuous here, no pattern has a projection;
    // 3. `setMatchableSymbols'`: every symbol the patterns match on records
    //    the head in its `defMatchable` (read by the occurs check's
    //    `isNeutral`, `Occurs.hs:845`, which must not treat such a symbol's
    //    applications as finally stuck).
    for r in rews.iter().cloned() {
        tc.st.log_own_rewrite_rule(r.clone());
        register_rule(&mut *tc.st, r)?;
    }
    // ```haskell
    // whenJustM (optConfluenceCheck <$> pragmaOptions) $ \confChk -> do
    //   whenJustM cubicalOption $ \_ -> warning ConfluenceForCubicalNotSupported
    //   when (confChk == GlobalConfluenceCheck) $
    //     forM_ (nubOn id $ map grHead rews) sortRulesOfSymbol
    //   checkConfluenceOfRules confChk rews
    // ```
    //
    // "(should be done after adding all rules, see #3795)".  The cubical and
    // global arms refuse inside `crate::confluence`.
    if let Some(chk) = tc.st.pragma_options().confluence_check {
        if tc.st.pragma_options().cubical.is_some() {
            // `whenJustM cubicalOption $ \_ -> warning ConfluenceForCubicalNotSupported`,
            // under the pragma's `CheckPragma` frame.
            let range = tc.env.cold.range;
            let context = tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).warning_frame = frame.clone(),
                |tc| pragma_frame(tc, "ConfluenceForCubicalNotSupported"),
            );
            tc.st.warn(TCWarning {
                deferred: false,
                terms: crate::monad::state::PrintedTerms::No,
                context: context.map(Into::into),
                name: "ConfluenceForCubicalNotSupported",
                range,
                message: "Confluence checking for --cubical is not yet supported, confluence \
                          checking might be incomplete"
                    .into(),
            });
        }
        if chk == crate::monad::options::ConfluenceCheck::GlobalConfluenceCheck {
            let mut heads: Vec<QNameId> = Vec::new();
            for r in &rews {
                if !heads.contains(&r.head) {
                    heads.push(r.head);
                }
            }
            for f in heads {
                crate::confluence::sort_rules_of_symbol(tc, f)?;
            }
        }
        crate::confluence::check_confluence_of_new_rules(tc, chk, &rews)?;
    }
    Ok(())
}

/// `addRewriteRulesFor (grHead rew) [rew] (getMatchables rew)`, the part
/// shared by a `REWRITE` pragma and by importing an image
/// (`importSignature`'s `fixupDefs`, `Interaction/Imports.hs:430`, which
/// replays `updateDefsForRewrites` because a rule may live in another module
/// than the definitions it modifies, #8218).
pub fn register_rule(st: &mut crate::monad::state::TCState, r: RewriteRule) -> TCM<()> {
    let head = r.head;
    let matchables = match get_matchables(&st.terms, &r.pats) {
        Some(ms) => ms,
        None => {
            return Err(TCErr::NotImplemented(
                "a rewrite rule whose matched symbols this build cannot enumerate \
                 (getMatchables through a sort or level)",
            ))
        }
    };
    // `setCopatternLHS = updateDefCopatternLHS (|| any grHasProjectionPattern
    // rews)` (`Monad/State.hs:301`): a head with a rule ending in a
    // projection may reduce once projected, so conversion does not read it
    // as neutral (`isNeutral`'s `usesCopatterns`, `Conversion.hs:333`).
    let has_proj = r.pats.iter().any(|e| matches!(e, PElim::Proj(..)));
    st.add_rewrite_rules(head, vec![r].into_boxed_slice());
    if has_proj {
        if let Some(d) = st.def_id(head) {
            if st.definition(d).is_some_and(|def| !def.copattern_lhs) {
                st.patch_defn(d, crate::monad::state::DefnPatch::DefCopatternLHS(true));
            }
        }
    }
    if let Some(d) = st.def_id(head) {
        if st
            .definition(d)
            .is_some_and(|def| matches!(def.the_def, Defn::Function(_)))
        {
            st.patch_defn(
                d,
                crate::monad::state::DefnPatch::FunInv(
                    crate::injectivity::FunctionInverse::NotInjective,
                ),
            );
        }
    }
    for g in matchables {
        let Some(d) = st.def_id(g) else { continue };
        let Some(mut set) = st.definition(d).map(|def| def.matchable.clone()) else {
            continue;
        };
        if set.insert(head) {
            st.patch_defn(d, crate::monad::state::DefnPatch::DefMatchable(set));
        }
    }
    Ok(())
}

/// `getMatchables` (`NonLinPattern.hs:335`): the symbols a rule's patterns
/// match on.  `PDef f` contributes `f`; `PTerm u` contributes
/// `getDefListNoMetas u`, every `Def` (and projection) in `u`.  `None` when
/// `u` reaches a sort or level this walk does not open; the caller refuses
/// then, since under-reporting a matchable symbol would make the occurs
/// check treat it as rigid.  Iterative.
pub(crate) fn get_matchables(t: &crate::syntax_internal::Terms, pats: &[PElim<NLPat>]) -> Option<Vec<QNameId>> {
    let mut out = Vec::new();
    let mut terms: Vec<TermId> = Vec::new();
    let mut stack: Vec<&NLPat> = Vec::new();
    // `instance GetMatchables (Elim' a)`: a projection `Proj _ f` is `f`.
    fn elims<'p>(es: &'p [PElim<NLPat>], out: &mut Vec<QNameId>) -> Vec<&'p NLPat> {
        let mut ps = Vec::new();
        for e in es {
            match e {
                PElim::Apply(_, p) => ps.push(p),
                PElim::Proj(_, q) => out.push(*q),
                // `Elim'`'s `Foldable`: the endpoints and the argument.
                PElim::IApply(x, y, r) => ps.extend([&**x, &**y, &**r]),
            }
        }
        ps
    }
    stack.extend(elims(pats, &mut out));
    while let Some(p) = stack.pop() {
        match p {
            NLPat::Var { .. } => {}
            NLPat::Def { f, args } => {
                out.push(*f);
                stack.extend(elims(args, &mut out));
            }
            // `PLam _ x -> getMatchables x`; `PBoundVar i es -> getMatchables es`.
            NLPat::Lam { body, .. } => stack.push(body),
            NLPat::BoundVar { args, .. } => stack.extend(elims(args, &mut out)),
            NLPat::Term(u) => terms.push(u.get()),
            // `getMatchables (a, b)`; an `NLPType` contributes its `unEl`
            // only (`GetMatchables NLPType`), a sort its level.
            NLPat::Pi { dom, cod, .. } => {
                stack.push(&dom.el);
                stack.push(&cod.el);
            }
            NLPat::Sort(s) => stack.extend(s.level()),
        }
    }
    while let Some(u) = terms.pop() {
        let push_spine = |terms: &mut Vec<TermId>, out: &mut Vec<QNameId>, es: &[Elim]| {
            for e in es {
                match *e {
                    Elim::Apply(_, v) => terms.push(v),
                    Elim::Proj(_, q) => out.push(q),
                    Elim::IApply(x, y, r) => terms.extend([x, y, r]),
                }
            }
        };
        match t.term(u) {
            Term::Def(d, _) => {
                out.push(d);
                push_spine(&mut terms, &mut out, t.spine(u));
            }
            Term::Con(..) | Term::Var(..) | Term::MetaV(..) => {
                push_spine(&mut terms, &mut out, t.spine(u))
            }
            Term::Lam(_, b) => terms.push(b.body),
            Term::Pi(dom, b) => {
                terms.push(t.dom(dom).value);
                terms.push(b.body.term);
            }
            Term::DontCare(v) => terms.push(v),
            Term::Lit(_) | Term::Dummy(..) => {}
            Term::Level(l) => terms.extend(t.level_plus(l).iter().map(|p| p.atom)),
            Term::Sort(s) => match t.sort(s) {
                Sort::Univ(_, l) => terms.extend(t.level_plus(l).iter().map(|p| p.atom)),
                Sort::Inf(..)
                | Sort::SizeUniv
                | Sort::LockUniv
                | Sort::LevelUniv
                | Sort::IntervalUniv => {}
                _ => return None,
            },
        }
    }
    Some(out)
}

/// What [`check_rewrite_rule`] can conclude.
enum Checked {
    /// `illegalRule`: the warning has been raised and the rule is dropped.
    Illegal,
    /// The rule, checked, ready for the signature.
    Legal(RewriteRule),
    /// A check this port does not decide.
    Undecided(&'static str),
}

/// `IllegalRewriteRuleReason`, by its warning name
/// (`illegalRewriteWarningName`, `Monad/Base.hs:5528`).
fn illegal(tc: &mut Tc<'_>, name: &'static str, message: String) -> TCM<Checked> {
    illegal_(tc, name, message, crate::monad::state::PrintedTerms::No)
}

/// [`illegal`], for a body that printed terms through `reify`
/// ([`rule_terms`]): `terms` is `PrintedTerms::Body` then.
fn illegal_(
    tc: &mut Tc<'_>,
    name: &'static str,
    message: String,
    terms: crate::monad::state::PrintedTerms,
) -> TCM<Checked> {
    let range = tc.env.cold.range;
    let context = pragma_frame(tc, name);
    tc.st.warn(TCWarning {
        // A name the body or the frame could not spell ([`in_scope_name`]).
        deferred: wants_scope(tc, name, context.is_none()),
        terms,
        context: context.map(Into::into),
        name,
        range,
        message: message.into_boxed_str(),
    });
    Ok(Checked::Illegal)
}

/// `prettyTCM (CheckPragma _ p)` (`Pretty/Call.hs:155`) for the REWRITE
/// pragma being checked (`ColdEnv::warning_frame`), as the frame of the
/// warning `name` raised under it: "when checking the pragma REWRITE x y".
/// Rendered only when every name prints as written ([`in_scope_name`]).
fn pragma_frame(tc: &Tc<'_>, name: &'static str) -> Option<String> {
    let qs = tc.env.cold.warning_frame.clone()?;
    let names: Option<Vec<String>> = qs.iter().map(|&q| in_scope_name(tc, name, q)).collect();
    names.map(|ns| format!("when checking the pragma REWRITE {}", ns.join(" ")))
}

/// Is the warning `name` being raised left deferred?  When its body met a
/// name it could not spell ([`in_scope_name`]), or the `CheckPragma` frame
/// could not be printed for the same reason (`no_frame`), and there is no
/// scope to print in (an imported module).
fn wants_scope(tc: &Tc<'_>, name: &'static str, no_frame: bool) -> bool {
    let flagged = tc.st.warning_wants_scope.take();
(flagged || no_frame) && crate::warning_pretty::printing_scope(tc, name).is_none()
}

/// `prettyTCM q` for a name in the body of the warning `warning`: the name as
/// the user would write it here.
///
/// It is what `abstractToConcrete` answers in the current scope
/// (`crate::warning_pretty::qname_in_scope`).  Where there is no scope to
/// print in (an imported module), only a name defined directly in the
/// current module is rendered (it is then unqualified); `None` for any other,
/// and the caller keeps its unresolved spelling rather than guess a
/// qualification.  That `None` is remembered in
/// `TCState::warning_wants_scope`, so that the warning being built is raised
/// deferred.
pub(crate) fn in_scope_name(tc: &Tc<'_>, warning: &'static str, q: QNameId) -> Option<String> {
    let here = tc.env.cold.current_module.and_then(|m| {
        let x = tc.st.terms.qname(q);
        (tc.st.side.module(m) == &x.module_name).then(|| x.name.concrete.to_string())
    });
    // A batch run spells a name of the current module without asking for
    // the scope, which it may have to fetch (`TCState::whole_scope`).
    if here.is_some() && tc.st.display.as_deref().is_none_or(|d| d.batch) {
        return here;
    }
    let scope = crate::warning_pretty::printing_scope(tc, warning);
    if let Some(scope) = &scope {
        if let Some(n) = crate::warning_pretty::qname_in_scope(tc, scope, q) {
            return Some(n);
        }
    }
    if here.is_none() && scope.is_none() {
        tc.st.warning_wants_scope.set(true);
    }
    here
}

/// `prettyTCM v` for terms of the rule being checked, in the context
/// `gamma0 gamma1` it lives in (`addContext gamma1`; `gamma0` is the current
/// context).  `None` when the warning is off, the printers refuse, or there
/// is no scope to print in.
fn rule_terms(
    tc: &mut Tc<'_>,
    warning: &'static str,
    gamma1: &crate::syntax_internal::Telescope,
    ts: &[TermId],
) -> Option<Vec<String>> {
    if tc.st.printing.enabled.as_ref().is_some_and(|on| !on(warning)) {
        return None;
    }
    let opts = tc.st.printing.print_opts?;
    let top = tc.st.printing.top_module;
    let n = gamma1.entries.len() as u32;
    tc.add_context_tele(gamma1, |tc| {
        let site = crate::error_pretty::current_site(tc);
        crate::error_pretty::terms_at(tc.st, top, &site, n, ts, opts).map_err(|e| { if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() { eprintln!("rule_terms: {e}"); } }).ok()
    })
}

/// `illegalRule s $ LHSReduces v v'` (`Rewriting.hs:420-433`): the rule's
/// left-hand side `v` reduces to `v'`.  agda 2.9.0 prints
///
/// ```text
/// q  is not a legal rewrite rule, since the left-hand side
/// v  reduces to  v'
/// ```
///
/// (`test/Succeed/RewriteLhsReduction.warn`; the newer source lays the two
/// terms out on lines of their own, `Pretty/Warning.hs:452`).
fn lhs_reduces(
    tc: &mut Tc<'_>,
    q: QNameId,
    gamma1: &crate::syntax_internal::Telescope,
    v: TermId,
    v2: TermId,
) -> TCM<Checked> {
    const W: &str = "RewriteLHSReduces";
    let printed = in_scope_name(tc, W, q).and_then(|n| {
        let ts = rule_terms(tc, W, gamma1, &[v, v2])?;
        Some(format!(
            "{n}  is not a legal rewrite rule, since the left-hand side \n{}  reduces to  {}",
            ts[0], ts[1]
        ))
    });
    match printed {
        Some(message) => illegal_(tc, W, message, crate::monad::state::PrintedTerms::Body),
        None => illegal(
            tc,
            W,
            format!("Left-hand side of rewrite rule {} reduces", tc.st.terms.qname(q)),
        ),
    }
}

/// `failureBlocked b` (`Rewriting.hs:270-275`): the left-hand side's
/// pattern hit a pattern violation, so the rule is illegal, by what blocks
/// it: metas, then problems, then definitions (`Pretty/Warning.hs:497-519`).
fn failure_blocked(tc: &mut Tc<'_>, q: QNameId, b: &Blocker) -> TCM<Checked> {
    let mut ms = Vec::new();
    b.blocking_metas(&mut ms);
    ms.sort();
    ms.dedup();
    let mut ps = Vec::new();
    b.blocking_problems(&mut ps);
    ps.sort();
    ps.dedup();
    let mut ds = Vec::new();
    b.blocking_defs(&mut ds);
    ds.dedup();
    // `prettyTCM m` of a `MetaId`: `NamedMeta`, numbered as the goal
    // buffers number it (`interaction::goals`).
    let meta_base = crate::interaction::goals::meta_number_base(&tc.st);
    let meta_name = |tc: &Tc<'_>, m: agda_syntax::common::MetaId| {
        let suggestion = tc.st.meta_suggestion(m);
        crate::interaction::abs_to_con::named_meta(suggestion, m.id.saturating_sub(meta_base))
    };
    if !ms.iter().all(|m| crate::interaction::goals::meta_number_printable(&tc.st, *m)) {
        return Ok(Checked::Undecided(
            "a rewrite rule blocked on a meta whose number this port does not reproduce",
        ));
    }
    let (name, what, items): (&'static str, String, Vec<String>) = if !ms.is_empty() {
        (
            "RewriteContainsUnsolvedMetaVariables",
            format!("it contains the unsolved meta {}:", if ms.len() == 1 { "variable" } else { "variables" }),
            ms.iter().map(|m| meta_name(tc, *m)).collect(),
        )
    } else if !ps.is_empty() {
        (
            "RewriteBlockedOnProblems",
            format!("it is blocked on {}:", if ps.len() == 1 { "problem" } else { "problems" }),
            ps.iter().map(|p| format!("{}", p.0)).collect(),
        )
    } else if !ds.is_empty() {
        (
            "RewriteRequiresDefinitions",
            format!("it requires the {} of:", if ds.len() == 1 { "definition" } else { "definitions" }),
            ds.iter().map(|d| tc.st.terms.qname(*d).to_string()).collect(),
        )
    } else {
        // `otherwise = __IMPOSSIBLE__`.
        return Ok(Checked::Undecided("failureBlocked on an empty blocker (__IMPOSSIBLE__)"));
    };
    let n = in_scope_name(tc, name, q).unwrap_or_else(|| tc.st.terms.qname(q).to_string());
    // ```haskell
    // (fsep . concat) [ illegalSince q, pwords "it contains the unsolved meta"
    //                 , [ pluralS ms "variable" <> colon ] ]
    //   <?> fsep (fmap prettyTCM $ Set1.toList ms)
    // ```
    // (`Pretty/Warning.hs:497-519`), with `illegalSince q = [ prettyTCM q, "" ]
    // ++ pwords "is not a legal rewrite rule, since"`: the empty word is the
    // double space.
    use agda_syntax::common::pretty::{fsep, pwords, render, text};
    let mut ws = vec![text(n), text("")];
    ws.extend(pwords("is not a legal rewrite rule, since"));
    ws.extend(pwords(&what));
    let msg = render(&fsep(ws).hang_2(fsep(items.into_iter().map(text))));
    illegal(tc, name, msg)
}

/// `typeError . IlltypedRewriteRule` from `errNotPi`, `errNotPath`,
/// `errNotProjOf` and `errNotConOf` (`NonLinPattern.hs:392-436`): a hard
/// error, which `patternFrom`'s `catchPatternErr` does not catch.  `ts` are
/// printed in the current context and handed to `prose`; when they cannot be
/// printed the body is a plain description (the tag is upstream's either way).
fn illtyped_rewrite_rule<T>(tc: &mut Tc<'_>, ts: &[TermId], prose: impl Fn(&[String]) -> String) -> TCM<T> {
    let printed = (|| {
        let opts = tc.st.printing.print_opts?;
        let top = tc.st.printing.top_module;
        let n = tc.env.context.len();
        let site = crate::error_pretty::current_site(tc);
        crate::error_pretty::terms_at(tc.st, top, &site, n, ts, opts).ok()
    })();
    let body = match printed {
        Some(ss) => format!("{}\nDo you have any non-confluent rewrite rules?", prose(&ss)),
        None => "A rewrite rule's left-hand side is ill-typed.\nDo you have any non-confluent rewrite rules?"
            .to_string(),
    };
    crate::rules::type_error(
        tc,
        crate::monad::base::TypeError::GenericError(format!("IlltypedRewriteRule: {body}").into_boxed_str()),
    )
}

/// `VariablesNotBoundByLHS xs` (`Pretty/Warning.hs:416`).
fn not_bound_message(
    tc: &mut Tc<'_>,
    q: QNameId,
    _gamma0: &crate::syntax_internal::Telescope,
    gamma1: &crate::syntax_internal::Telescope,
    xs: &[u32],
) -> (String, crate::monad::state::PrintedTerms) {
    use crate::monad::state::PrintedTerms;
    // `fsep (map (prettyTCM . var) ys)` in the context `gamma0 gamma1`: a
    // binder named `_` prints as the fresh `x`, as `prettyTCM` does
    // (`test/Succeed/Issue1980`).
    let vars = rule_var_names(tc, "RewriteVariablesNotBoundByLHS", gamma1, xs);
    match (in_scope_name(tc, "RewriteVariablesNotBoundByLHS", q), vars) {
        (Some(n), Some(vars)) => (
            format!(
                "{n}  is not a legal rewrite rule, since the following {} not bound by the \
                 left hand side:\n  {vars}",
                if xs.len() == 1 { "variable is" } else { "variables are" },
            ),
            PrintedTerms::Body,
        ),
        _ => (
            format!("Rewrite rule {} does not bind all of its variables", tc.st.terms.qname(q)),
            PrintedTerms::No,
        ),
    }
}

/// `prettyTCM . var` for the rule's variables, ascending
/// (`VarSet.toAscList`), in the context `gamma0 gamma1`, printed as
/// `prettyTCM` does ([`rule_terms`]); `None` where the printers refuse.
fn rule_var_names(
    tc: &mut Tc<'_>,
    w: &'static str,
    gamma1: &crate::syntax_internal::Telescope,
    xs: &[u32],
) -> Option<String> {
    let mut ys = xs.to_vec();
    ys.sort_unstable();
    let ts: Vec<TermId> = ys.iter().map(|&x| tc.st.terms.var(Tier::Scratch, x, &[])).collect();
    let ss = rule_terms(tc, w, gamma1, &ts)?;
    Some(ss.join(" "))
}

/// `isEmptyFunction` (`Monad/Signature.hs`): a function with no clauses yet.
fn is_empty_function(d: &Defn) -> bool {
    matches!(d, Defn::Function(fd) if fd.clauses.is_empty())
}

/// Whether `q` is a function under check with a clause already checked: for
/// upstream it has that clause in the signature (`addClauses name [c]`,
/// `Rules/Def.hs:292`) and is not `isEmptyFunction`, even where this port
/// has not published it.  See `rules::def::clause_started`.
fn clauses_started(tc: &Tc<'_>, q: QNameId) -> bool {
    tc.env.cold.fun_clauses_started.as_deref().is_some_and(|v| v.contains(&q))
}

/// `checkRewriteRule q` (`Rewriting.hs:224`), up to `patternFrom`.
fn check_rewrite_rule(tc: &mut Tc<'_>, q: QNameId) -> TCM<Checked> {
    // `lift requireOptionRewriting`.  The scope checker drops the pragma when
    // the option is off, so this is reached only by a pragma that the scope
    // checker saw under the option and the type checker does not, which
    // cannot happen in one module; kept because it is upstream's guard.
    if !tc.st.pragma_options().rewriting {
        return Err(TCErr::NotImplemented(
            "NeedOptionRewriting (Rewriting.hs:96) after the scope checker accepted the pragma",
        ));
    }
    // `rels <- lift getBuiltinRewriteRelations`: a hard error when there is
    // no `BUILTIN REWRITE`.
    let rels = crate::monad::builtin::get_builtin_rewrite_relations_(tc)?;
    // `gamma0 <- getContextTelescope` (`Rewriting.hs:281`): a pragma in a
    // parameterised module or a `where` block makes a rule over the whole
    // context, `gamma = gamma0 `abstract` gamma1`; the rule itself is global.
    let gamma0 = tc.context_telescope();
    let Some(dq) = tc.st.def_id(q) else {
        return Ok(Checked::Undecided("a REWRITE pragma naming a name with no definition"));
    };
    let (def_ty, empty_fn, is_abstract) = {
        let def = tc.st.definition(dq).ok_or(TCErr::NotImplemented(
            "a REWRITE pragma naming a name with no definition",
        ))?;
        (
            def.ty.get(),
            is_empty_function(&def.the_def) && !clauses_started(tc, q),
            matches!(def.the_def, Defn::AbstractDefn(_)),
        )
    };
    if is_abstract {
        return Ok(Checked::Undecided(
            "a REWRITE rule that is an abstract definition (getConstInfo's view of it \
             depends on the abstract mode)",
        ));
    }
    // `def <- instantiateDef =<< getConstInfo q`, and `gamma1 <-
    // instantiateFull gamma1` (`Rewriting.hs:212`): the rule's telescope and
    // type must hold no solved metavariable, or the stored rule names metas
    // of this run (and its interface image is not importable).
    let def_ty = crate::meta_vars::instantiate_full::instantiate_full_type(tc, def_ty)?;
    // Issue 1651: `when (isEmptyFunction $ theDef def) $ illegalRule …
    // BeforeFunctionDefinition`.
    if empty_fn {
        return illegal(
            tc,
            "RewriteBeforeFunctionDefinition",
            format!(
                "Rewrite rule from function {} cannot be added before the function \
                 definition",
                tc.st.terms.qname(q)
            ),
        );
    }
    // Issue 6643: every other member of the mutual block that contains `q`
    // must be defined already.
    if let Some(mb) = tc.env.cold.mutual_block {
        let names: Vec<QNameId> = tc.st.mutual_block(mb).iter().copied().collect();
        if names.contains(&q) {
            for r in names {
                let empty = tc
                    .st
                    .def_id(r)
                    .and_then(|d| tc.st.definition(d))
                    .is_some_and(|d| is_empty_function(&d.the_def))
                    && !clauses_started(tc, r);
                if empty {
                    return illegal(
                        tc,
                        "RewriteBeforeMutualFunctionDefinition",
                        format!(
                            "Rewrite rule from function {} cannot be added before the \
                             definition of mutual function {}",
                            tc.st.terms.qname(q),
                            tc.st.terms.qname(r)
                        ),
                    );
                }
            }
        }
    }

    // `checkIsRewriteRelation (GlobalRewrite def) (defType def)`.
    //
    // ```haskell
    // TelV gamma1 core <- telView $ t
    // case unEl core of
    //   Def rel es@(_:_:_) | rel `elem` rels -> do … (us, [lhs, rhs]) = splitAt (n - 2) vs …
    //   _ -> illegalRule q DoesNotTargetRewriteRelation
    // ```
    // `def <- instantiateDef =<< getConstInfo q`: `q`'s type relative to the
    // current context, i.e. applied to `freeVarsToApply q` (the parameters
    // of the modules around both `q` and the pragma).
    let def_ty = {
        let qn = tc.st.terms.qname(q).clone();
        let vs = crate::rules::decl::free_vars_to_apply(tc, &qn)?;
        let mut args = Vec::with_capacity(vs.len());
        for e in &vs {
            let Some(v) = e.is_apply() else {
                return crate::monad::base::impossible();
            };
            args.push(v);
        }
        match crate::telescope::pi_apply_m(tc, def_ty, &args)? {
            Some(t) => t,
            None => return crate::monad::base::impossible(),
        }
    };
    let (gamma1, core) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, def_ty)?;
    let target = match tc.st.terms.view(core.term) {
        Term::Def(rel, _) if rels.contains(&rel) => {
            let es: Vec<Elim> = tc.st.terms.spine(core.term).to_vec();
            if es.len() >= 2 {
                // "Because of the type of rel (Γ → sort), all es are
                // applications" (`allApplyElims`, an `__IMPOSSIBLE__`).
                let vs: Option<Vec<TermId>> = es
                    .iter()
                    .map(|e| match e {
                        Elim::Apply(_, v) => Some(*v),
                        _ => None,
                    })
                    .collect();
                match vs {
                    Some(vs) => Some((rel, vs)),
                    None => {
                        return Ok(Checked::Undecided(
                            "a rewrite relation applied to a non-Apply elimination \
                             (Rewriting.hs:204 __IMPOSSIBLE__)",
                        ))
                    }
                }
            } else {
                None
            }
        }
        _ => None,
    };
    let Some((rel_of, vs)) = target else {
        // `DoesNotTargetRewriteRelation -> [ prettyTCM q, "" ] ++ pwords
        // "does not target rewrite relation"` (`Pretty/Warning.hs:519`).
        let msg = match in_scope_name(tc, "RewriteDoesNotTargetRewriteRelation", q) {
            Some(n) => format!("{n}  does not target rewrite relation"),
            None => format!(
                "Rewrite rule {} does not target a rewrite relation",
                tc.st.terms.qname(q)
            ),
        };
        return illegal(tc, "RewriteDoesNotTargetRewriteRelation", msg);
    };
    let lhs = crate::meta_vars::instantiate_full::instantiate_full(tc, vs[vs.len() - 2])?;

    // `checkRewriteRule'`: "Unfold inlined definitions on the LHS."
    // `lhs <- modifyAllowedReductions (const $ SmallSet.singleton
    // InlineReductions) $ reduce lhs` — outside `addContext gamma1`, as
    // upstream does it.
    let lhs = tc.scoped(
        |e| e.allowed_reductions = crate::monad::base::AllowedReductions::INLINE,
        |tc| crate::reduce::reduce(tc, lhs),
    )?;

    // The head: `(f , hd , t , pars , es)` (`Rewriting.hs:293-311`).  For a
    // `Def` head `t` is `defType` and `pars` is empty; a constructor head is
    // below, and `t` is the constructor's type at the parameters.
    let mut con_head: Option<(Type, Vec<u32>)> = None;
    let head = match tc.st.terms.view(lhs) {
        Term::Def(f, _) => f,
        Term::Con(c, _, _) => {
            // ```haskell
            // Con c ci vs -> do
            //   ~(Just ((_ , _ , pars) , t)) <- getFullyAppliedConType c b
            //   pars <- addContext gamma1 $ checkParametersAreGeneral c pars
            // ```
            // `b` is the relation's type at `us` (`checkIsRewriteRelation`'s
            // `B = A[us/Δ]`): the domain of `rel us`.
            let cname = tc.st.terms.con_head(c).name;
            let Some(rel_ty) = tc.st.def_id(rel_of).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
            else {
                return Ok(Checked::Undecided("a rewrite relation with no definition"));
            };
            let us: Vec<TermId> = vs[..vs.len() - 2].to_vec();
            let found = tc.add_context_tele(&gamma1, |tc| -> TCM<Option<(Vec<TermId>, Type, bool)>> {
                let Some(t) = crate::telescope::pi_apply_m(tc, rel_ty, &us)? else {
                    return Ok(None);
                };
                let tr = crate::reduce::reduce(tc, t.term)?;
                let Term::Pi(dom, _) = tc.st.terms.view(tr) else {
                    return Ok(None);
                };
                let b = tc.st.terms.dom(dom).as_type();
                // Are the data type's arguments all visible?  `prettyTCM` of
                // a parameter (an `Arg`) prints its hiding, which only the
                // visible case reproduces below.
                let visible = {
                    let h = crate::reduce::whnf(tc, b.term)?.ignore();
                    match tc.st.terms.view(h) {
                        Term::Def(_, es) => {
                            let es: Vec<Elim> = tc.st.terms.elims(Tier::of(h.raw()), es).to_vec();
                            es.iter().all(|e| {
                                matches!(e, Elim::Apply(ai, _)
                                    if tc.st.terms.arg_info(*ai).hiding == agda_syntax::common::Hiding::NotHidden)
                            })
                        }
                        _ => false,
                    }
                };
                Ok(crate::rules::lhs::fully_applied_con_type(tc, c, b)?.map(|(_, pars, ct)| (pars, ct, visible)))
            })?;
            let Some((pars, ct, visible)) = found else {
                return Ok(Checked::Undecided(
                    "a constructor rewrite rule whose type is not the constructor's data type \
                     (getFullyAppliedConType's lazy pattern, Rewriting.hs:301)",
                ));
            };
            // `checkParametersAreGeneral`: every parameter a variable, `Var i
            // []`, and all distinct; otherwise `ConstructorParametersNotGeneral`.
            let mut is: Vec<u32> = Vec::with_capacity(pars.len());
            let mut general = true;
            for &p in &pars {
                match tc.st.terms.view(p) {
                    Term::Var(i, _) if tc.st.terms.spine(p).is_empty() => is.push(i),
                    _ => {
                        general = false;
                        break;
                    }
                }
            }
            if general {
                let mut seen = std::collections::BTreeSet::new();
                general = is.iter().all(|i| seen.insert(*i));
            }
            if !general {
                // `ConstructorParametersNotGeneral c vs` (`Pretty/Warning.hs:490`),
                // raised under `addContext gamma1` (`Rewriting.hs:302`).
                const W: &str = "RewriteConstructorParametersNotGeneral";
                let names = match (visible, in_scope_name(tc, W, q), in_scope_name(tc, W, cname)) {
                    (true, Some(n), Some(c)) => Some((n, c)),
                    _ => None,
                };
                let printed = names.and_then(|(n, c)| {
                    let ps = rule_terms(tc, W, &gamma1, &pars)?;
                    Some(format!(
                        "{n}  is not a legal rewrite rule, since the constructor parameters\n\
                         are not fully general:\n  Constructor:  {c}\n  {}:  {}",
                        if ps.len() == 1 { "Parameter" } else { "Parameters" },
                        ps.join("; ")
                    ))
                });
                if let Some(message) = printed {
                    return illegal_(tc, W, message, crate::monad::state::PrintedTerms::Body);
                }
                return illegal(
                    tc,
                    "RewriteConstructorParametersNotGeneral",
                    format!(
                        "{}  is not a legal rewrite rule, since the constructor parameters \
                         are not fully general:\n  Constructor:  {}",
                        tc.st.terms.qname(q),
                        tc.st.terms.qname(cname)
                    ),
                );
            }
            con_head = Some((ct, is));
            cname
        }
        // `Var x es | isLocalRewrite s` is the local-rewriting arm; a global
        // rule with any other head is `LHSNotDefinitionOrConstructor`.
        _ => {
            return illegal(
                tc,
                "RewriteLHSNotDefinitionOrConstructor",
                format!(
                    "Left hand side of rewrite rule {} is not a definition or constructor",
                    tc.st.terms.qname(q)
                ),
            )
        }
    };
    // `checkAxFunOrCon f def`.
    let head_class = tc.st.def_id(head).and_then(|d| tc.st.definition(d)).map(|d| match &d.the_def {
        Defn::Axiom { .. } | Defn::Constructor(_) => HeadClass::Ok,
        Defn::Function(fd) => match &fd.projection {
            // `projProper proj == Nothing`: a projection-like function.
            Some(p) if p.orig.is_none() => HeadClass::ProjectionLike,
            // A proper projection: `__IMPOSSIBLE__` upstream.
            Some(_) => HeadClass::Undecided,
            None => HeadClass::Ok,
        },
        Defn::Datatype(_) | Defn::Record(_) | Defn::DataOrRecSig { .. } => HeadClass::TypeConstructor,
        // `Primitive{} -> return ()` but `PrimitiveSort{} -> illegalHead`
        // (`Rewriting.hs:458,464`).  This port's `Defn::Primitive` is both;
        // a `PrimitiveSort` is the one named after a `BuiltinId`, not a
        // `PrimitiveId` (`rules::builtin`'s `BuiltinDescriptor::Sort` arm,
        // and `reduce`'s `primitive_of`).
        Defn::Primitive(pd) => {
            if agda_syntax::builtin::PrimitiveId::by_id(agda_utils::resolve(pd.name)).is_some() {
                HeadClass::Ok
            } else {
                HeadClass::TypeConstructor
            }
        }
        // `AbstractDefn{}` is legal upstream; refused for the abstract-mode
        // reason above.
        Defn::AbstractDefn(_) | Defn::GeneralizableVar { .. } => HeadClass::Undecided,
    });
    match head_class {
        None | Some(HeadClass::Undecided) => {
            return Ok(Checked::Undecided(
                "a rewrite rule whose head is a primitive, an abstract definition or a \
                 proper projection (checkAxFunOrCon, Rewriting.hs:420)",
            ))
        }
        Some(HeadClass::ProjectionLike) => {
            // `HeadSymbolIsProjectionLikeFunction f` (`Pretty/Warning.hs:463`).
            let msg = match (in_scope_name(tc, "RewriteHeadSymbolIsProjectionLikeFunction", q), in_scope_name(tc, "RewriteHeadSymbolIsProjectionLikeFunction", head)) {
                (Some(n), Some(hd)) => format!(
                    "{n}  is not a legal rewrite rule, since the head symbol  {hd}  is a \
                     projection-like function.\n\
                     You can turn off the projection-like optimization for {hd} with the \
                     pragma\n  {{-# NOT_PROJECTION_LIKE {hd} #-}}\n\
                     or globally with the flag --no-projection-like"
                ),
                _ => format!(
                    "The head symbol {} of the left-hand side of rewrite rule {} is a \
                     projection-like function",
                    tc.st.terms.qname(head),
                    tc.st.terms.qname(q)
                ),
            };
            return illegal(tc, "RewriteHeadSymbolIsProjectionLikeFunction", msg);
        }
        Some(HeadClass::TypeConstructor) => {
            return illegal(
                tc,
                "RewriteHeadSymbolIsTypeConstructor",
                format!(
                    "The head symbol {} of the left-hand side of rewrite rule {} is a \
                     type constructor",
                    tc.st.terms.qname(head),
                    tc.st.terms.qname(q)
                ),
            )
        }
        Some(HeadClass::Ok) => {}
    }
    // `checkAxFunOrCon`'s `Function` arm, under a confluence check
    // (`Rewriting.hs:451`):
    //
    // ```haskell
    // whenM (isJust . optConfluenceCheck <$> pragmaOptions) $ do
    //   let simpleClause cl = (patternsToElims (namedClausePats cl) , clauseBody cl)
    //   cls <- instantiateFull $ map simpleClause $ funClauses def
    //   unless (noMetas cls) $ illegalRule s $ HeadSymbolContainsMetas f
    // ```
    if tc.st.pragma_options().confluence_check.is_some() && head_has_metas(tc, head)? {
        return illegal(
            tc,
            "RewriteHeadSymbolContainsMetas",
            format!(
                "The definition of the head symbol {} of the left-hand side of rewrite rule {} \
                 contains unsolved metavariables",
                tc.st.terms.qname(head),
                tc.st.terms.qname(q)
            ),
        );
    }

    // `ifNotAlreadyAdded (GlobalRewrite def) (RewDefHead f)`: a rule
    // already among `f`'s is `DuplicateRewriteRule`.
    if tc.st.visible_rewrite_rules(head).iter().any(|r| r.name == q) {
        // `DuplicateRewriteRule -> pwords "Rewrite rule" ++ [ "", prettyTCM q,
        // "" ] ++ pwords "has already been added"` (`Pretty/Warning.hs:537`).
        let msg = match in_scope_name(tc, "DuplicateRewriteRule", q) {
            Some(n) => format!("Rewrite rule  {n}  has already been added"),
            None => format!("Rewrite rule {} has already been added", tc.st.terms.qname(q)),
        };
        return illegal(tc, "DuplicateRewriteRule", msg);
    }

    // `addContext gamma1 $ checkNoLhsReduction telStart f hd es`.
    //
    // ```haskell
    // v' <- reduce v
    // es' <- case (f, v') of
    //   (RewDefHead f, Def f' es') | f == f' -> return es'
    //   …
    //   _ -> fail                       -- LHSReduces
    // unless (null es && null es') $ do … compareElims … unless ok fail
    // ```
    //
    // "Skip this check when global confluence check is enabled, as redundant
    // rewrite rules may be required to prove confluence" (`Rewriting.hs:415`).
    let global_confluence = tc.st.pragma_options().confluence_check
        == Some(crate::monad::options::ConfluenceCheck::GlobalConfluenceCheck);
    if !global_confluence {
    let reduced = tc.add_context_tele(&gamma1, |tc| crate::reduce::reduce(tc, lhs))?;
    // `(RewDefHead f, Con c' _ es') | f == conName c' -> return es'`.
    let same_head = match tc.st.terms.view(reduced) {
        Term::Def(f2, _) => con_head.is_none() && f2 == head,
        Term::Con(c2, _, _) => con_head.is_some() && tc.st.terms.con_head(c2).name == head,
        _ => false,
    };
    if !same_head {
        return lhs_reduces(tc, q, &gamma1, lhs, reduced);
    }
    let es: Vec<Elim> = tc.st.terms.spine(lhs).to_vec();
    let es2: Vec<Elim> = tc.st.terms.spine(reduced).to_vec();
    // ```haskell
    // unless (null es && null es') $ do
    //   a   <- lift $ computeRewHeadType telStart f es es'
    //   pol <- getPolarity' CmpEq f
    //   ok  <- lift $ dontAssignMetas $ tryConversion $
    //            compareElims pol [] a (headToTerm telStart f []) es es'
    //   unless ok fail
    // ```
    // Identical spines are equal whatever the comparison does (its first
    // step is syntactic equality), so only differing ones are compared.
    if !(es.is_empty() && es2.is_empty()) && es != es2 {
        if con_head.is_some() {
            // `headToTerm` is `Def f []` and `computeRewHeadType` the
            // constructor's whole type, parameters included, against a
            // `Con` spine that has none: the comparison runs at shifted
            // types upstream.  Not reproduced.
            return Ok(Checked::Undecided(
                "checkNoLhsReduction for a constructor head whose reduct has a different \
                 spine (compareElims at the constructor's full type, Rewriting.hs:431)",
            ));
        }
        let ok = tc.add_context_tele(&gamma1, |tc| -> TCM<bool> {
            let a = crate::conversion::atom::compute_elim_head_type(tc, head, &es, &es2)?;
            let pol = crate::conversion::atom::polarity_of(tc, crate::monad::base::Comparison::CmpEq, head);
            let hd = tc.st.terms.def(Tier::Scratch, head, &[]);
            tc.scoped(
                |e| e.flags.set_assign_metas(false),
                |tc| {
                    crate::conversion::try_conversion(tc, |tc| {
                        crate::conversion::elims::compare_elims(tc, &pol, &[], a, hd, &es, &es2)
                    })
                },
            )
        })?;
        if !ok {
            return lhs_reduces(tc, q, &gamma1, lhs, reduced);
        }
    }
    }

    let rhs = crate::meta_vars::instantiate_full::instantiate_full(tc, vs[vs.len() - 1])?;
    // `telStart = size rewGamma`, `rewGamma = gamma` for a global rule.
    let k0 = (gamma0.entries.len() + gamma1.entries.len()) as u32;

    // `dontUnfold`'s `prp == Right True` (`Reduce.hs:741`): upstream never
    // rewrites a head whose type is a proposition.  This port's reducer does
    // not make that test, so such a rule is refused rather than applied
    // where upstream would not apply it.
    //
    // A constructor head is rewritten by `unfoldDefinitionStep`'s
    // `Constructor` arm, which comes before `dontUnfold` is consulted, so
    // there is no such test for it; its patterns are built at `t`, the
    // constructor's type at the parameters.
    let head_ty = match &con_head {
        Some((ct, _)) => *ct,
        None => match tc.st.def_id(head).and_then(|d| tc.st.definition(d)) {
            Some(d) => d.ty.get(),
            None => return Ok(Checked::Undecided("a rewrite rule head with no definition")),
        },
    };
    if con_head.is_none() {
        let (_, core) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, head_ty)?;
        let s = crate::conversion::sorts::reduce_sort(tc, core.sort)?;
        let fibrant_type = match s {
            Blocked::NotBlocked(_, s) => matches!(
                tc.st.terms.view_sort(s),
                // `SSet` is not a proposition either (`isPropM`'s `isProp`
                // is `Prop` only): such heads rewrite (Succeed/Issue5944,
                // SST, Issue7034-2).
                Sort::Univ(Univ::UType | Univ::USSet, _) | Sort::Inf(Univ::UType | Univ::USSet, _)
            ),
            Blocked::Blocked(..) => false,
        };
        if !fibrant_type {
            return Ok(Checked::Undecided(
                "a rewrite rule whose head's type does not end in Set ℓ, SSet ℓ or Setω \
                 (Reduce.hs:741 dontUnfold on Prop, and the other sorts)",
            ));
        }
    }

    // ```haskell
    // ps <- fromRightM failureBlocked $ lift $ catchPatternErr (pure . Left) $
    //   Right <$> patternFrom NeverSing NeverSing telStart 0 (t , headToTerm telStart f) es
    // ```
    let es_lhs: Vec<Elim> = tc.st.terms.spine(lhs).to_vec();
    let mut pf = PatternFrom { k0, k1: 0, depth: 0, blocker: None };
    let pats = match tc.add_context_tele(&gamma1, |tc| {
        let hd = bare_head(tc, lhs);
        pf.elims(tc, DefSing::Never, DefSing::Never, head_ty, hd, &es_lhs)
    })? {
        Ok(ps) => ps,
        // By value, not by address: a `const` is inlined at each use, and
        // whether two uses share one address is up to the optimiser (they
        // did in a release build and did not in a debug one).
        Err(why) if why == PF_BLOCKED => match pf.blocker.take() {
            Some(b) => return failure_blocked(tc, q, &b),
            None => return Ok(Checked::Undecided(why)),
        },
        Err(why) => return Ok(Checked::Undecided(why)),
    };

    // The two variable properties (`Rewriting.hs:331-363`).
    let mut never = std::collections::BTreeSet::new();
    let mut maybe = std::collections::BTreeSet::new();
    nl_pat_vars(&pats, &mut never, &mut maybe);
    let bound: std::collections::BTreeSet<u32> = never.union(&maybe).copied().collect();
    let fv = |tc: &mut Tc<'_>, t: TermId| -> std::collections::BTreeSet<u32> {
        crate::free::free_var_list(&mut tc.st.terms, &t)
            .into_iter()
            .filter(|&x| x < k0)
            .collect()
    };
    let fv_lhs = fv(tc, lhs);
    let fv_rhs = fv(tc, rhs);
    // "All variables occurring in the rewrite must be bound somewhere."
    if fv_lhs.union(&fv_rhs).any(|x| !bound.contains(x)) {
        let xs: Vec<u32> = fv_lhs.union(&fv_rhs).copied().filter(|x| !bound.contains(x)).collect();
        let (msg, pt) = not_bound_message(tc, q, &gamma0, &gamma1, &xs);
        return illegal_(tc, "RewriteVariablesNotBoundByLHS", msg, pt);
    }
    // #5238: every variable the *proof* uses must occur on the left.
    // `usedVars` is all of `telVars` for a postulate, an abstract
    // definition, a constructor or a primitive, and `usedArgs def` (the
    // non-`Unused` `defArgOccurrences`) for a function.  For a function this
    // port tests the stricter all-variables condition, and refuses rather
    // than drops when only that one fails: the occurrences it would need are
    // not established to be upstream's.
    let q_is_function = tc
        .st
        .def_id(q)
        .and_then(|d| tc.st.definition(d))
        .is_some_and(|d| matches!(d.the_def, Defn::Function(_)));
    // "For rewrite rules on constructors, we consider parameters to be bound
    // even though they don't appear in the lhs, since they can be
    // reconstructed": `usedVars \\ (boundVars ∪ pars)`.
    let pars: Vec<u32> = con_head.as_ref().map(|(_, is)| is.clone()).unwrap_or_default();
    if (0..k0).any(|x| !bound.contains(&x) && !pars.contains(&x)) {
        if q_is_function {
            // `usedArgs def` (`Rewriting.hs:470-476`): the variables whose
            // `defArgOccurrences` entry is not `Unused`, the first entry
            // naming the outermost variable (`downFrom (size occs)`).  A
            // variable *used* by the proof and not bound on the left is
            // `VariablesNotBoundByLHS`, as upstream; that only ever drops a
            // rule.  When every unbound variable is `Unused` upstream keeps
            // the rule, and that reading of absence is not trusted here: it
            // stays a refusal.
            let occs: Vec<crate::positivity::occurrence::Occurrence> = tc
                .st
                .def_id(q)
                .and_then(|d| tc.st.definition(d))
                .map(|d| d.arg_occurrences.clone())
                .unwrap_or_default();
            if occs.len() == k0 as usize {
                let used_unbound: Vec<u32> = (0..k0)
                    .filter(|x| !bound.contains(x) && !pars.contains(x))
                    .filter(|&x| {
                        occs[(k0 - 1 - x) as usize] != crate::positivity::occurrence::Occurrence::Unused
                    })
                    .collect();
                if !used_unbound.is_empty() {
                    let (msg, pt) = not_bound_message(tc, q, &gamma0, &gamma1, &used_unbound);
                    return illegal_(tc, "RewriteVariablesNotBoundByLHS", msg, pt);
                }
            }
            return Ok(Checked::Undecided(
                "a rewrite rule defined by a function whose left-hand side does not \
                 bind every variable (usedArgs, Rewriting.hs:376, needs \
                 defArgOccurrences)",
            ));
        }
        let xs: Vec<u32> =
            (0..k0).filter(|x| !bound.contains(x) && !pars.contains(x)).collect();
        let (msg, pt) = not_bound_message(tc, q, &gamma0, &gamma1, &xs);
        return illegal_(tc, "RewriteVariablesNotBoundByLHS", msg, pt);
    }
    // `unlessNull (boundVars ∩ pars) failureNonLinearPars` (#4755): a
    // parameter of a constructor head may not also be bound by the pattern.
    if pars.iter().any(|x| bound.contains(x)) {
        return illegal(
            tc,
            "RewriteVariablesBoundMoreThanOnce",
            format!(
                "{}  is not a legal rewrite rule, since a parameter is bound more than \
                 once on the left hand side",
                tc.st.terms.qname(q)
            ),
        );
    }
    //
    // #5929: a variable of the right-hand side bound only in a context that
    // may become definitionally singular is a warning (`unsafeRule`), and the
    // rule is kept.
    if fv_rhs.iter().any(|x| !never.contains(x)) {
        let range = tc.env.cold.range;
        // `VariablesBoundInSingleton xs` (`Pretty/Warning.hs:437`), with
        // `xs = freeVarsRhs \\ neverSingPatVars`.
        let xs: Vec<u32> = fv_rhs.iter().copied().filter(|x| !never.contains(x)).collect();
        let vars = rule_var_names(tc, "RewriteVariablesBoundInSingleton", &gamma1, &xs);
        let printed_vars = vars.is_some();
        let message = match (in_scope_name(tc, "RewriteVariablesBoundInSingleton", q), vars) {
            (Some(n), Some(vars)) => format!(
                "I am not certain that the rewrite rule  {n}  is safe because it appears \
                 that the following {} only bound in contexts which might become \
                 definitionally singular:\n  {vars}\n\
                 This warning can be silenced with\n  -WnoRewriteVariablesBoundInSingleton\n\
                 but be aware that this rewrite might behave strangely in the presence of \
                 e.g. eta records with no fields",
                if xs.len() == 1 { "variable is" } else { "variables are" },
            ),
            _ => format!(
                "Rewrite rule {} binds some variables in possibly definitionally \
                 singular contexts",
                tc.st.terms.qname(q)
            ),
        };
        let context = pragma_frame(tc, "RewriteVariablesBoundInSingleton");
        tc.st.warn(TCWarning {
            terms: if printed_vars { crate::monad::state::PrintedTerms::Body } else { crate::monad::state::PrintedTerms::No },
            deferred: wants_scope(tc, "RewriteVariablesBoundInSingleton", context.is_none()),
            context: context.map(Into::into),
            name: "RewriteVariablesBoundInSingleton",
            range,
            message: message.into_boxed_str(),
        });
    }

    // The rule, promoted: it outlives this declaration.
    // `gamma1 <- instantiateFull gamma1` (`Rewriting.hs:212`): the domains are
    // their own nodes, so instantiating the type does not reach them.  Then
    // `gamma0 `abstract` gamma1`: `gamma1` was built in context `gamma0`, so
    // the two concatenate.
    let gamma1 = crate::meta_vars::instantiate_full::instantiate_full_tele(tc, &gamma1)?;
    let gamma0 = crate::meta_vars::instantiate_full::instantiate_full_tele(tc, &gamma0)?;
    let mut tel = gamma0;
    tel.entries.extend(gamma1.entries);
    crate::promote_state::tele(&mut tc.st.terms, &mut tel);
    let pats = promote_pats(tc, pats);
    let rhs = tc.st.terms.promote(rhs);
    let ty = tc.st.terms.promote_ty(def_ty);
    Ok(Checked::Legal(RewriteRule {
        name: q,
        tel,
        head,
        pats,
        rhs,
        ty,
        top: tc.st.tc_name_space,
        // `setCurrentRange q` (`checkRewriteRule`): the name in the pragma.
        range: tc.st.side.range(tc.env.cold.range).clone(),
    }))
}

/// A pattern while [`PatternFrom`] builds it: [`NLPat`] with scratch terms.
enum Pat {
    Var { sing: DefSing, i: u32, bvs: Box<[(ArgInfoId, u32)]> },
    Lam { info: ArgInfoId, name: agda_utils::Symbol, body: Box<Pat> },
    BoundVar { i: u32, args: Box<[PElim<Pat>]> },
    Def { f: QNameId, args: Box<[PElim<Pat>]> },
    Term(TermId),
    Pi { info: ArgInfoId, name: agda_utils::Symbol, dom: Box<NLPType<Pat>>, cod: Box<NLPType<Pat>> },
    Sort(Box<NLPSort<Pat>>),
}

/// Map the level pattern of an `NLPSort`.
fn map_sort<P, Q>(s: NLPSort<P>, f: &mut impl FnMut(P) -> Q) -> NLPSort<Q> {
    match s {
        NLPSort::Univ(u, l) => NLPSort::Univ(u, Box::new(f(*l))),
        NLPSort::Inf(u, n) => NLPSort::Inf(u, n),
        NLPSort::SizeUniv => NLPSort::SizeUniv,
        NLPSort::LockUniv => NLPSort::LockUniv,
        NLPSort::LevelUniv => NLPSort::LevelUniv,
        NLPSort::IntervalUniv => NLPSort::IntervalUniv,
    }
}

/// Promote every `PTerm` of a pattern list into an [`NLPat`].  Recursive,
/// but no deeper than [`MAX_PATTERN_DEPTH`], which `PatternFrom` enforces.
fn promote_pats(tc: &mut Tc<'_>, pats: Vec<PElim<Pat>>) -> Box<[PElim<NLPat>]> {
    fn elim(tc: &mut Tc<'_>, e: PElim<Pat>) -> PElim<NLPat> {
        match e {
            PElim::Apply(a, p) => PElim::Apply(a, go(tc, p)),
            PElim::Proj(o, q) => PElim::Proj(o, q),
            PElim::IApply(x, y, r) => {
                PElim::IApply(Box::new(go(tc, *x)), Box::new(go(tc, *y)), Box::new(go(tc, *r)))
            }
        }
    }
    fn ty(tc: &mut Tc<'_>, t: NLPType<Pat>) -> NLPType<NLPat> {
        let sort = map_sort(t.sort, &mut |p| go(tc, p));
        let el = go(tc, t.el);
        NLPType { sort, el }
    }
    fn go(tc: &mut Tc<'_>, p: Pat) -> NLPat {
        match p {
            Pat::Pi { info, name, dom, cod } => NLPat::Pi {
                info,
                name,
                dom: Box::new(ty(tc, *dom)),
                cod: Box::new(ty(tc, *cod)),
            },
            Pat::Sort(s) => NLPat::Sort(Box::new(map_sort(*s, &mut |p| go(tc, p)))),
            Pat::Var { sing, i, bvs } => NLPat::Var { sing, i, bvs },
            Pat::Term(t) => NLPat::Term(tc.st.terms.promote(t)),
            Pat::Lam { info, name, body } => NLPat::Lam { info, name, body: Box::new(go(tc, *body)) },
            Pat::BoundVar { i, args } => NLPat::BoundVar {
                i,
                args: args.into_vec().into_iter().map(|e| elim(tc, e)).collect(),
            },
            Pat::Def { f, args } => NLPat::Def {
                f,
                args: args.into_vec().into_iter().map(|e| elim(tc, e)).collect(),
            },
        }
    }
    pats.into_iter().map(|e| elim(tc, e)).collect()
}

/// `nlPatVars` (`NonLinPattern.hs:296`): the pattern variables, split by
/// whether their context may become definitionally singular.  `PVar s i`
/// under `k` pattern lambdas is variable `i - k` of the rule.  Iterative.
fn nl_pat_vars(
    pats: &[PElim<Pat>],
    never: &mut std::collections::BTreeSet<u32>,
    maybe: &mut std::collections::BTreeSet<u32>,
) {
    let mut stack: Vec<(u32, &Pat)> = pats.iter().flat_map(|e| e.pats()).map(|p| (0, p)).collect();
    while let Some((k, p)) = stack.pop() {
        match p {
            Pat::Var { sing: DefSing::Never, i, .. } => {
                never.insert(i - k);
            }
            // `singleton (AlwaysSing, x) = __IMPOSSIBLE__`; `PatternFrom`
            // never builds one, see its `PVar` arm.
            Pat::Var { i, .. } => {
                maybe.insert(i - k);
            }
            Pat::Lam { body, .. } => stack.push((k + 1, body)),
            Pat::BoundVar { args, .. } | Pat::Def { args, .. } => {
                stack.extend(args.iter().flat_map(|e| e.pats()).map(|p| (k, p)))
            }
            Pat::Term(_) => {}
            // `PPi a b -> nlPatVarsUnder k (a, b)`, `b` under one more binder;
            // an `NLPType` is its sort's level and its `unEl`.
            Pat::Pi { dom, cod, .. } => {
                stack.extend(dom.sort.level().map(|l| (k, l)));
                stack.push((k, &dom.el));
                stack.extend(cod.sort.level().map(|l| (k + 1, l)));
                stack.push((k + 1, &cod.el));
            }
            Pat::Sort(s) => stack.extend(s.level().map(|l| (k, l))),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* patternFrom                                                                */
/* -------------------------------------------------------------------------- */

/// How deep `patternFrom` and the matcher may nest before refusing.  A rule's
/// left-hand side is written by hand; this bounds the Rust stack, as
/// user-sized data requires.
const MAX_PATTERN_DEPTH: u32 = 32;

/// `patternFrom r0 r1 k0 k1`.  The context is the rule's telescope (`gamma0`
/// is empty) extended by one entry per pattern lambda entered; `k1` counts
/// those, and `k0` is the telescope's size plus `k1`, so a variable `x` is a
/// pattern variable iff `k1 <= x < k0` (`isPatternVar`).
///
/// `Err(why)` is a refusal: the left-hand side leaves the fragment, or
/// upstream would raise `IlltypedRewriteRule` or a pattern violation there.
struct PatternFrom {
    k0: u32,
    k1: u32,
    depth: u32,
    /// The blocker of the pattern violation that ended the walk, when the
    /// refusal is [`PF_BLOCKED`]: `abortIfBlocked` or `blockOnMetasIn`
    /// (`NonLinPattern.hs:381`), which `checkRewriteRule'`'s `failureBlocked`
    /// turns into an illegal rule (`Rewriting.hs:270`).
    blocker: Option<Blocker>,
}

/// The refusal a [`PatternFrom`] walk ends with on a pattern violation; the
/// blocker is in [`PatternFrom::blocker`].
const PF_BLOCKED: &str = "patternFrom: a pattern violation (abortIfBlocked / blockOnMetasIn)";

type Pf<A> = TCM<Result<A, &'static str>>;

fn max_sing(a: DefSing, b: DefSing) -> DefSing {
    if a >= b {
        a
    } else {
        b
    }
}

/// `isEtaVar u a` for the shapes this port decides: a plain bound variable
/// is itself; a term that could be an eta-expanded variable (a lambda or a
/// record constructor) is refused; anything else is not a variable.
fn bound_var_of(tc: &Tc<'_>, u: TermId, k1: u32) -> Result<Option<u32>, &'static str> {
    match tc.st.terms.term(u) {
        Term::Var(j, _) if tc.st.terms.spine(u).is_empty() => Ok((j < k1).then_some(j)),
        Term::Lam(..) | Term::Con(..) => {
            Err("a pattern-variable argument that may be an eta-expanded variable (isEtaVar)")
        }
        _ => Ok(None),
    }
}

/// `isEtaRecordType a` (`Records.hs`) on a type already in whnf: the record
/// name and its parameters, when `a` is an eta record applied to
/// arguments only.
fn is_eta_record_type(tc: &mut Tc<'_>, a: TermId) -> Option<(QNameId, Vec<Elim>)> {
    let Term::Def(d, _) = tc.st.terms.view(a) else {
        return None;
    };
    if !crate::conversion::is_eta_record(tc, d) {
        return None;
    }
    let es: Vec<Elim> = tc.st.terms.spine(a).to_vec();
    if !es.iter().all(|e| matches!(e, Elim::Apply(..))) {
        return None;
    }
    Some((d, es))
}

/// `hd []`: a `Def`, `Con` or `Var` application with its spine dropped.
fn bare_head(tc: &mut Tc<'_>, v: TermId) -> TermId {
    match tc.st.terms.view(v) {
        Term::Def(f, _) => tc.st.terms.def(Tier::Scratch, f, &[]),
        Term::Con(c, ci, _) => tc.st.terms.con(Tier::Scratch, c, ci, &[]),
        Term::Var(i, _) => tc.st.terms.var(Tier::Scratch, i, &[]),
        _ => v,
    }
}

impl PatternFrom {
    /// `patternViolation b`.
    fn block<A>(&mut self, b: Blocker) -> Result<A, &'static str> {
        self.blocker = Some(b);
        Err(PF_BLOCKED)
    }

    /// `blockOnMetasIn` (`NonLinPattern.hs:381`): `Ok` when `ms` is empty,
    /// else a violation blocked on all of them (`unblockOnAllMetasIn`).
    fn block_on_metas(&mut self, ms: Vec<agda_syntax::common::MetaId>) -> Result<(), &'static str> {
        if ms.is_empty() {
            return Ok(());
        }
        self.block(Blocker::all(ms.into_iter().map(Blocker::UnblockOnMeta)))
    }

    /// `instance PatternFrom Elims PElims` (`NonLinPattern.hs:62-86`), for
    /// `Apply` and `Proj`; `hd` is the head the eliminations apply to
    /// (`(t, hd)`), extended as they are consumed.
    fn elims(
        &mut self,
        tc: &mut Tc<'_>,
        r0: DefSing,
        r1: DefSing,
        mut t: Type,
        mut hd: TermId,
        es: &[Elim],
    ) -> Pf<Vec<PElim<Pat>>> {
        self.depth += 1;
        if self.depth > MAX_PATTERN_DEPTH {
            return Ok(Err("a rewrite rule left-hand side nested too deeply"));
        }
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            let (info, u) = match *e {
                Elim::Apply(info, u) => (info, u),
                // ```haskell
                // (Proj o f : es) -> do
                //   (a,b) <- assertProjOf f t
                //   let u = hd []
                //       t' = b `absApp` u
                //   hd' <- applyDef o f (argFromDom a $> u)
                //   ps  <- patternFrom r0 r1 k0 k1 (t',applyE hd') es
                //   return $ Proj o f : ps
                // ```
                // `assertProjOf` reads `getDefType f t` after
                // `abortIfBlocked t`; `projectTyped` is `getDefType` plus
                // `applyDef` and the `absApp`.
                Elim::Proj(o, f) => {
                    if let Blocked::Blocked(b, _) = crate::reduce::whnf(tc, t.term)? {
                        return Ok(self.block(b));
                    }
                    let Some((hd2, t2)) = crate::conversion::elims::project_typed(tc, hd, t, o, f)? else {
                        // `errNotProjOf f t` (`NonLinPattern.hs:418`).
                        let fd = tc.st.terms.def(Tier::Scratch, f, &[]);
                        return illtyped_rewrite_rule(tc, &[fd, t.term], |s| {
                            format!("{} should be a projection from type {} but it isn't.", s[0], s[1])
                        });
                    };
                    out.push(PElim::Proj(o, f));
                    hd = hd2;
                    t = t2;
                    continue;
                }
                // ```haskell
                // (IApply x y i : es) -> do
                //   (s, q, l, b, u, v) <- assertPath t
                //   let t' = El s $ unArg b `apply` [ defaultArg i ]
                //   let hd' = hd . (IApply x y i:)
                //   interval <- primIntervalType
                //   p   <- patternFrom r0 r1 k0 k1 interval i
                //   ps  <- patternFrom r0 r1 k0 k1 (t',hd') es
                //   return $ IApply (PTerm x) (PTerm y) p : ps
                // ```
                Elim::IApply(x, y, i) => {
                    // `assertPath t = abortIfBlocked t >>= pathView`.
                    let tr = match crate::reduce::whnf(tc, t.term)? {
                        Blocked::NotBlocked(_, v) => v,
                        Blocked::Blocked(b, _) => return Ok(self.block(b)),
                    };
                    let crate::monad::builtin::PathView::PathType { sort, ty, .. } =
                        crate::monad::builtin::path_view(tc, Type { sort: t.sort, term: tr })
                    else {
                        // `errNotPath t` (`NonLinPattern.hs:405`).
                        return illtyped_rewrite_rule(tc, &[tr], |s| {
                            format!("{} should be a path type, but it isn't.", s[0])
                        });
                    };
                    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
                    let p = match self.term(tc, r0, r1, interval, i)? {
                        Ok(p) => p,
                        Err(w) => return Ok(Err(w)),
                    };
                    out.push(PElim::IApply(Box::new(Pat::Term(x)), Box::new(Pat::Term(y)), Box::new(p)));
                    let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                    let term = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, ty.1, &[Elim::Apply(info, i)]);
                    t = Type { sort, term };
                    hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[*e]);
                    continue;
                }
            };
            // `(a, b) <- assertPi t`.
            let tr = match crate::reduce::whnf(tc, t.term)? {
                Blocked::NotBlocked(_, v) => v,
                Blocked::Blocked(b, _) => return Ok(self.block(b)),
            };
            let Term::Pi(dom, b) = tc.st.terms.view(tr) else {
                // `errNotPi t` (`NonLinPattern.hs:392`).
                return illtyped_rewrite_rule(tc, &[tr], |s| {
                    format!("{} should be a function type, but it isn't.", s[0])
                });
            };
            let a = tc.st.terms.dom(dom).as_type();
            // `instance PatternFrom (Arg a) (Arg b)`:
            // `r1' = r1 `maxDefSing` relToDefSing (getRelevance u)`.
            let r1a = if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(info)) {
                DefSing::Always
            } else {
                r1
            };
            let p = match self.term(tc, r0, r1a, a, u)? {
                Ok(p) => p,
                Err(w) => return Ok(Err(w)),
            };
            out.push(PElim::Apply(info, p));
            t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, u);
            hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[Elim::Apply(info, u)]);
        }
        self.depth -= 1;
        Ok(Ok(out))
    }

    /// `isDefSing k0 k1 a` (`Irrelevance.hs:336`).
    ///
    /// Iterative: `Pi` is a tail call, and the eta-record arm's
    /// `foldr minDefSing AlwaysSing` over the fields is a minimum, so the
    /// answer is the minimum over every leaf of the walk, with a work list of
    /// `(type, k1)` in place of the recursion (records nest to user depth).
    /// As upstream, a field's type is examined with the record's `k0`/`k1`
    /// unchanged, although it lives under the preceding fields.
    fn is_def_sing(&mut self, tc: &mut Tc<'_>, a: Type) -> Pf<DefSing> {
        let k0 = self.k0;
        let mut out = DefSing::Always;
        let mut work: Vec<(Type, u32)> = vec![(a, self.k1)];
        let mut steps = 0u32;
        while let Some((a, k1)) = work.pop() {
            steps += 1;
            if steps > 10_000 {
                return Ok(Err("a pattern position whose type nests records too deeply"));
            }
            let leaf = match self.is_def_sing_step(tc, a, k0, k1, &mut work)? {
                Ok(l) => l,
                Err(w) => return Ok(Err(w)),
            };
            if let Some(l) = leaf {
                out = std::cmp::min(out, l);
            }
        }
        Ok(Ok(out))
    }

    /// One node of [`Self::is_def_sing`]: `Some(answer)` at a leaf, `None`
    /// when the node pushed its children.
    fn is_def_sing_step(
        &mut self,
        tc: &mut Tc<'_>,
        mut a: Type,
        k0: u32,
        mut k1: u32,
        work: &mut Vec<(Type, u32)>,
    ) -> Pf<Option<DefSing>> {
        loop {
            let s = match crate::conversion::sorts::reduce_sort(tc, a.sort)? {
                Blocked::NotBlocked(_, s) => s,
                Blocked::Blocked(b, _) => return Ok(self.block(b)),
            };
            // "Strict propositions are always definitional singletons."
            if matches!(tc.st.terms.view_sort(s), Sort::Univ(Univ::UProp, _) | Sort::Inf(Univ::UProp, _)) {
                return Ok(Ok(Some(DefSing::Maybe)));
            }
            return Ok(Ok(Some(match tc.st.terms.view(a.term) {
                // `isPatternVar k0 k1 x`.
                Term::Var(x, _) if k0 > x && x >= k1 => DefSing::Maybe,
                Term::Var(..) => DefSing::Never,
                Term::Def(d, _) => {
                    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
                        return Ok(Err("a pattern position typed by an unknown name"));
                    };
                    match &def.the_def {
                        Defn::Datatype(_) | Defn::Axiom { .. } | Defn::DataOrRecSig { .. } => {
                            DefSing::Never
                        }
                        Defn::Record(_) if !crate::conversion::is_eta_record(tc, d) => {
                            DefSing::Never
                        }
                        // ```haskell
                        // YesEta -> do
                        //   let Just vs = allApplyElims es
                        //   sings <- traverse (isDefSing' k0 k1) $ tel `apply` vs
                        //   pure $ foldr minDefSing AlwaysSing sings
                        // ```
                        Defn::Record(rd) => {
                            let tel = rd.tel.clone();
                            let es: Vec<Elim> = tc.st.terms.spine(a.term).to_vec();
                            let Some(vs) = crate::conversion::all_apply_elims(&es) else {
                                return Ok(Err("an eta record type applied to a projection (allApplyElims)"));
                            };
                            let vs: Vec<TermId> = vs.iter().map(|(_, v)| *v).collect();
                            if vs.len() > tel.entries.len() {
                                return Ok(Err("an eta record type applied to too many parameters"));
                            }
                            let ftel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel, &vs);
                            for e in ftel.entries.iter().rev() {
                                let dom = *tc.st.terms.dom(e.dom);
                                // `isDefSing'`: an irrelevant field is `AlwaysSing`.
                                if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(dom.info)) {
                                    continue;
                                }
                                if dom.sort.is_none() {
                                    return Ok(Err("a record field without a sort annotation"));
                                }
                                work.push((dom.as_type(), k1));
                            }
                            return Ok(Ok(None));
                        }
                        Defn::AbstractDefn(_) | Defn::Function(_) | Defn::Primitive(_) => {
                            DefSing::Maybe
                        }
                        _ => return Ok(Err("a pattern position typed by an impossible head")),
                    }
                }
                // `Pi _ (unAbs -> b) -> isDefSing k0 (k1 + 1) b`.  Upstream
                // passes `k0` unchanged; so does this.
                Term::Pi(_, b) => {
                    a = b.body;
                    k1 += 1;
                    continue;
                }
                Term::Sort(_) => DefSing::Never,
                _ => return Ok(Err("a pattern position whose type is not a type")),
            })));
        }
    }

    /// `instance PatternFrom Term NLPat`, for the fragment.
    fn term(&mut self, tc: &mut Tc<'_>, r0: DefSing, r1: DefSing, t: Type, v: TermId) -> Pf<Pat> {
        self.depth += 1;
        if self.depth > MAX_PATTERN_DEPTH {
            return Ok(Err("a rewrite rule left-hand side nested too deeply"));
        }
        let r = self.term_go(tc, r0, r1, t, v);
        self.depth -= 1;
        r
    }

    fn term_go(&mut self, tc: &mut Tc<'_>, r0: DefSing, r1: DefSing, t: Type, v: TermId) -> Pf<Pat> {
        // `t <- abortIfBlocked t`.
        let tt = match crate::reduce::whnf(tc, t.term)? {
            Blocked::NotBlocked(_, x) => x,
            Blocked::Blocked(b, _) => return Ok(self.block(b)),
        };
        let t = Type { sort: t.sort, term: tt };
        // `etaRecord <- isEtaRecordType t`.
        let eta_record = is_eta_record_type(tc, t.term);
        // `r1 <- maxDefSing r1 <$> isDefSing k0 k1 t`.
        let r1 = match self.is_def_sing(tc, t)? {
            Ok(s) => max_sing(r1, s),
            Err(w) => return Ok(Err(w)),
        };
        // `(Pi a b , _)`: a pattern lambda.
        //
        // ```haskell
        // let body = raise 1 v `apply` [ Arg (domInfo a) $ var 0 ]
        // p <- addContext a (patternFrom r0 r1 (k0 + 1) (k1 + 1) (absBody b) body)
        // return $ PLam (domInfo a) $ Abs (absName b) p
        // ```
        if let Term::Pi(dom, b) = tc.st.terms.view(t.term) {
            let info = tc.st.terms.dom(dom).info;
            let v1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, v);
            let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let body = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v1, &[Elim::Apply(info, x0)]);
            let tel = crate::syntax_internal::Tele {
                entries: vec![crate::syntax_internal::TeleEntry { name: b.name, dom }],
            };
            // `absBody b`: a `NoAbs` codomain raised under the binder.
            let cod = cod_under(tc, b);
            self.k0 += 1;
            self.k1 += 1;
            let p = tc.add_context_tele(&tel, |tc| self.term(tc, r0, r1, cod, body));
            self.k0 -= 1;
            self.k1 -= 1;
            return Ok(match p? {
                Ok(p) => Ok(Pat::Lam { info, name: b.name, body: Box::new(p) }),
                Err(w) => Err(w),
            });
        }
        // ```haskell
        // _ | Left ((a,b),(x,y)) <- pview t -> do
        //   let body = raise 1 v `applyE` [ IApply (raise 1 $ x) (raise 1 $ y) $ var 0 ]
        //   p <- addContext a (patternFrom r0 r1 (k0 + 1) (k1 + 1) (absBody b) body)
        //   return $ PLam (domInfo a) $ Abs (absName b) p
        // ```
        if let Some((dom, cod, body)) = path_as_pi_body(tc, t, v)? {
            let info = tc.st.terms.dom(dom).info;
            let name = agda_utils::Symbol::from("i");
            let tel = crate::syntax_internal::Tele {
                entries: vec![crate::syntax_internal::TeleEntry { name, dom }],
            };
            self.k0 += 1;
            self.k1 += 1;
            let p = tc.add_context_tele(&tel, |tc| self.term(tc, r0, r1, cod, body));
            self.k0 -= 1;
            self.k1 -= 1;
            return Ok(match p? {
                Ok(p) => Ok(Pat::Lam { info, name, body: Box::new(p) }),
                Err(w) => Err(w),
            });
        }
        // `v <- modifyAllowedReductions (SmallSet.delete
        // RewriteNoMatchReductions) $ unLevel =<< abortIfBlocked v`.
        let allowed = tc
            .env
            .allowed_reductions
            .without(crate::monad::base::AllowedReductions::REWRITE_NO_MATCH);
        let v = match crate::reduce::whnf_with(tc, v, allowed)? {
            Blocked::NotBlocked(_, x) => x,
            Blocked::Blocked(b, _) => return Ok(self.block(b)),
        };
        let v = crate::conversion::levels::un_level(&tc.st.terms, v);
        // `done = blockOnMetasIn v >> return (PTerm v)`.
        let done = |this: &mut Self, tc: &mut Tc<'_>, v: TermId| -> Result<Pat, &'static str> {
            let mut ms = Vec::new();
            crate::meta_vars::all_metas_in(tc, v, &mut ms);
            this.block_on_metas(ms)?;
            Ok(Pat::Term(v))
        };
        let always = r1 == DefSing::Always;
        let (k0, k1) = (self.k0, self.k1);
        // ```haskell
        // (_ , _ ) | Just (d, pars) <- etaRecord -> do
        //   RecordDefn def <- theDef <$> getConstInfo d
        //   metelcivs <- etaExpandRecord_ d pars def v
        //   case metelcivs of
        //     Nothing -> done -- Issue #8636: cannot eta-expand
        //     Just (tel, c, ci, vs) -> do
        //       ct <- assertConOf c t
        //       PDef (conName c) <$> patternFrom r1 r1 k0 k1 (ct , Con c ci) (map Apply vs)
        // ```
        // After the `Var` arms (a variable at a record type stays a pattern
        // or bound variable) and before every other: a constructor at an eta
        // record type is a `PDef` even when `r1` is `AlwaysSing`, and a
        // neutral term is expanded into its projections (whose patterns this
        // port then refuses, `PDef` with a `Proj` elimination).
        if let (Some((d, pars)), false) = (&eta_record, matches!(tc.st.terms.view(v), Term::Var(..))) {
            let Some(ex) = crate::conversion::atom::eta_expand_record_full(tc, false, *d, pars, v)? else {
                return Ok(done(self, tc, v));
            };
            let Some((_, _, ct)) = crate::rules::lhs::fully_applied_con_type(tc, ex.con, t)? else {
                return Ok(Err("assertConOf failed (IlltypedRewriteRule)"));
            };
            let es: Vec<Elim> = ex.args.iter().map(|(i, u)| Elim::Apply(*i, *u)).collect();
            let cname = tc.st.terms.con_head(ex.con).name;
            let hd = tc.st.terms.con(Tier::Scratch, ex.con, agda_syntax::common::ConOrigin::ConOSystem, &[]);
            let ps = match self.elims(tc, r1, r1, ct, hd, &es)? {
                Ok(ps) => ps,
                Err(w) => return Ok(Err(w)),
            };
            return Ok(Ok(Pat::Def { f: cname, args: ps.into_boxed_slice() }));
        }
        // `case (unEl t , stripDontCare v) of` (`NonLinPattern.hs:141`): the
        // arms see through a `DontCare` (a `Prop` argument, checkExpr's
        // `irrelevantIfProp`); `done` keeps the term as it was.
        let v0 = v;
        let v = match tc.st.terms.view(v) {
            Term::DontCare(u) => u,
            _ => v,
        };
        match tc.st.terms.view(v) {
            Term::Var(i, _) => {
                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                if i < k1 {
                    // A bound variable: `PBoundVar i <$> patternFrom r1 r1 k0
                    // k1 (t , Var i) es`.
                    let Some(ti) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                        return Ok(Err("a bound variable outside the context"));
                    };
                    let ps = match { let hd = bare_head(tc, v); self.elims(tc, r1, r1, ti, hd, &es)? } {
                        Ok(ps) => ps,
                        Err(w) => return Ok(Err(w)),
                    };
                    return Ok(Ok(Pat::BoundVar { i, args: ps.into_boxed_slice() }));
                }
                if i >= k0 {
                    return Ok(Err("a rewrite rule left-hand side mentioning an outer variable"));
                }
                // `Just vs <- allApplyElims es`: a Miller pattern.
                let mut vs = Vec::with_capacity(es.len());
                for e in &es {
                    match *e {
                        Elim::Apply(info, u) => vs.push((info, u)),
                        // `isApplyElim (IApply _ _ r) = Just $! defaultArg r`
                        // (`Syntax/Internal/Elim.hs:41`).
                        Elim::IApply(_, _, r) => {
                            let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                            vs.push((info, r))
                        }
                        _ => return Ok(done(self, tc, v0)),
                    }
                }
                // `TelV tel rest <- telViewPath =<< typeOfBV i`;
                // `unless (natSize tel >= natSize vs) … errNotPi`.
                let Some(ti) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                    return Ok(Err("a pattern variable outside the context"));
                };
                let (tel, _, _) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, vs.len(), ti)?;
                if tel.entries.len() < vs.len() {
                    return Ok(Err("a pattern variable applied beyond its Pi type (errNotPi)"));
                }
                let mut bvs: Vec<(ArgInfoId, u32)> = Vec::with_capacity(vs.len());
                let mut all = true;
                for (info, u) in &vs {
                    let mut ms = Vec::new();
                    crate::meta_vars::all_metas_in(tc, *u, &mut ms);
                    if let Err(w) = self.block_on_metas(ms) {
                        return Ok(Err(w));
                    }
                    match bound_var_of(tc, *u, k1) {
                        Ok(Some(j)) => bvs.push((*info, j)),
                        Ok(None) => all = false,
                        Err(w) => return Ok(Err(w)),
                    }
                }
                let distinct = {
                    let mut seen = std::collections::BTreeSet::new();
                    bvs.iter().all(|(_, j)| seen.insert(*j))
                };
                if !all || !distinct {
                    return Ok(done(self, tc, v0));
                }
                // `ok = not (isAlwaysSing r1) || VarSet.fromList bvs == VarSet.full k1`.
                let ok = !always || {
                    let set: std::collections::BTreeSet<u32> = bvs.iter().map(|(_, j)| *j).collect();
                    set == (0..k1).collect()
                };
                if ok {
                    Ok(Ok(Pat::Var { sing: r0, i, bvs: bvs.into_boxed_slice() }))
                } else {
                    Ok(done(self, tc, v0))
                }
            }
            Term::Lam(..) => Ok(Err("a lambda at a non-function type (errNotPi)")),
            Term::Lit(_) | Term::Level(_) => Ok(done(self, tc, v0)),
            Term::Def(f, _) => {
                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let no_match = crate::monad::builtin::get_primitive_name(
                    tc.st,
                    agda_syntax::builtin::PrimitiveId::PrimRewriteNoMatch,
                );
                if no_match == Some(f) {
                    // `Def f (l : a : Apply x : es) | isRewriteNoMatch f ->
                    //    return $ PTerm $ applyE (unArg x) es`.
                    return match es.as_slice() {
                        [_, _, Elim::Apply(_, x), rest @ ..] => {
                            let w = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, *x, rest);
                            Ok(Ok(Pat::Term(w)))
                        }
                        _ => Ok(Err("an under-applied primRewriteNoMatch in a rule")),
                    };
                }
                if always {
                    return Ok(done(self, tc, v0));
                }
                // ```haskell
                // Def lsuc [] <- primLevelSuc
                // Def lmax [] <- primLevelMax
                // case es of
                //   [x]     | f == lsuc -> done
                //   [x , y] | f == lmax -> done
                // ```
                // (`NonLinPattern.hs:195`).  A level built from `lsuc`/`_⊔_`
                // is not a constructor form: matching it as `PDef _⊔_ [a, b]`
                // misses every instance where `a ⊔ b` has been normalised
                // (`a ⊔ a` is `a`), so it is a `PTerm`, compared by conversion
                // once its variables are bound (`Succeed/Issue2299`).
                let lsuc = crate::monad::builtin::get_primitive_name(
                    tc.st,
                    agda_syntax::builtin::PrimitiveId::PrimLevelSuc,
                );
                let lmax = crate::monad::builtin::get_primitive_name(
                    tc.st,
                    agda_syntax::builtin::PrimitiveId::PrimLevelMax,
                );
                let level_op = (es.len() == 1 && lsuc == Some(f))
                    || (es.len() == 2 && lmax == Some(f));
                if level_op {
                    return Ok(done(self, tc, v0));
                }
                let Some(ft) = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
                else {
                    return Ok(Err("a rewrite rule pattern headed by an unknown name"));
                };
                let ps = match { let hd = bare_head(tc, v); self.elims(tc, r1, r1, ft, hd, &es)? } {
                    Ok(ps) => ps,
                    Err(w) => return Ok(Err(w)),
                };
                Ok(Ok(Pat::Def { f, args: ps.into_boxed_slice() }))
            }
            Term::Con(c, _, _) => {
                if always {
                    return Ok(done(self, tc, v0));
                }
                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                // `ct <- assertConOf c t`.
                let Some((_, _, ct)) = crate::rules::lhs::fully_applied_con_type(tc, c, t)? else {
                    // `errNotConOf c t` (`NonLinPattern.hs:430`).
                    let ch = tc.st.terms.con(Tier::Scratch, c, agda_syntax::common::ConOrigin::ConOSystem, &[]);
                    return illtyped_rewrite_rule(tc, &[ch, t.term], |s| {
                        format!("{} should be a constructor of type {} but it isn't.", s[0], s[1])
                    });
                };
                let cname = tc.st.terms.con_head(c).name;
                let ps = match { let hd = bare_head(tc, v); self.elims(tc, r1, r1, ct, hd, &es)? } {
                    Ok(ps) => ps,
                    Err(w) => return Ok(Err(w)),
                };
                Ok(Ok(Pat::Def { f: cname, args: ps.into_boxed_slice() }))
            }
            // ```haskell
            // (_ , Pi a b) | isAlwaysSing r1 -> done
            // (_ , Pi a b) -> do
            //   pa <- patternFrom r0 r1 k0 k1 () a
            //   pb <- addContext a (patternFrom r0 r1 (k0 + 1) (k1 + 1) () $ absBody b)
            //   return $ PPi pa (Abs (absName b) pb)
            // ```
            Term::Pi(dom, b) => {
                if always {
                    return Ok(done(self, tc, v0));
                }
                let d = *tc.st.terms.dom(dom);
                if d.sort.is_none() {
                    return Ok(Err("a Pi pattern whose domain has no sort annotation"));
                }
                let pa = match self.ty_pat(tc, r0, r1, d.as_type())? {
                    Ok(p) => p,
                    Err(w) => return Ok(Err(w)),
                };
                // `absBody`: a `NoAbs` body is raised into the extended scope.
                let body = match b.kind {
                    crate::syntax_internal::AbsKind::Abs => b.body,
                    crate::syntax_internal::AbsKind::NoAbs => {
                        let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
                    }
                };
                let tel = crate::syntax_internal::Tele {
                    entries: vec![crate::syntax_internal::TeleEntry { name: b.name, dom }],
                };
                self.k0 += 1;
                self.k1 += 1;
                let pb = tc.add_context_tele(&tel, |tc| self.ty_pat(tc, r0, r1, body));
                self.k0 -= 1;
                self.k1 -= 1;
                let pb = match pb? {
                    Ok(p) => p,
                    Err(w) => return Ok(Err(w)),
                };
                Ok(Ok(Pat::Pi { info: d.info, name: b.name, dom: Box::new(pa), cod: Box::new(pb) }))
            }
            // `(_ , Sort s) -> PSort <$> patternFrom r0 r1 k0 k1 () s`.
            Term::Sort(s) => Ok(match self.sort_pat(tc, r0, r1, s)? {
                Ok(p) => Ok(Pat::Sort(Box::new(p))),
                Err(w) => Err(w),
            }),
            _ => Ok(Err("a rewrite rule pattern that is a metavariable, a dummy or DontCare")),
        }
    }

    /// `instance PatternFrom Type NLPType`:
    /// `NLPType <$> patternFrom () (getSort a) <*> patternFrom (sort $ getSort a) (unEl a)`.
    fn ty_pat(&mut self, tc: &mut Tc<'_>, r0: DefSing, r1: DefSing, a: Type) -> Pf<NLPType<Pat>> {
        let sort = match self.sort_pat(tc, r0, r1, a.sort)? {
            Ok(s) => s,
            Err(w) => return Ok(Err(w)),
        };
        let st = Type {
            sort: tc.st.terms.univ_sort_of(Tier::Scratch, a.sort),
            term: tc.st.terms.sort_term(Tier::Scratch, a.sort),
        };
        let el = match self.term(tc, r0, r1, st, a.term)? {
            Ok(p) => p,
            Err(w) => return Ok(Err(w)),
        };
        Ok(Ok(NLPType { sort, el }))
    }

    /// `instance PatternFrom Sort NLPSort` (`NonLinPattern.hs:96`).
    fn sort_pat(&mut self, tc: &mut Tc<'_>, r0: DefSing, r1: DefSing, s: crate::syntax_internal::SortId) -> Pf<NLPSort<Pat>> {
        // `s <- abortIfBlocked s`.
        let s = match crate::conversion::sorts::reduce_sort(tc, s)? {
            Blocked::NotBlocked(_, s) => s,
            Blocked::Blocked(b, _) => return Ok(self.block(b)),
        };
        Ok(Ok(match tc.st.terms.view_sort(s) {
            Sort::Univ(u, l) => match self.level_pat(tc, r0, r1, l)? {
                Ok(p) => NLPSort::Univ(u, Box::new(p)),
                Err(w) => return Ok(Err(w)),
            },
            Sort::Inf(u, n) => NLPSort::Inf(u, n),
            Sort::SizeUniv => NLPSort::SizeUniv,
            Sort::LockUniv => NLPSort::LockUniv,
            Sort::LevelUniv => NLPSort::LevelUniv,
            Sort::IntervalUniv => NLPSort::IntervalUniv,
            // `PiSort`, `FunSort`, `UnivSort`, `MetaS`, `DefS`, `DummyS`:
            // upstream's `__IMPOSSIBLE__`.
            _ => return Ok(Err("a rewrite rule pattern at a sort that is not a universe")),
        }))
    }

    /// `instance PatternFrom Level NLPat`: `patternFrom levelType
    /// (reallyUnLevelView l)`, for the shapes this port decides.  A single
    /// pattern variable `x` is `PVar x []` (the `Var` arm); a closed level
    /// and an `lsuc`/`_⊔_` form are `done`, a `PTerm` (`lsuc`, `lmax` and,
    /// for `lzero`, a `PDef lzero []`, which matches exactly when the
    /// `PTerm` converts).  Any other atom refuses.
    fn level_pat(&mut self, tc: &mut Tc<'_>, r0: DefSing, r1: DefSing, l: crate::syntax_internal::LevelId) -> Pf<Pat> {
        let lv = tc.st.terms.level(l);
        let ps: Vec<crate::syntax_internal::PlusLevel> = tc.st.terms.level_plus(l).to_vec();
        let v = tc.st.terms.level_term(Tier::Scratch, l);
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(tc, v, &mut ms);
        if let Err(w) = self.block_on_metas(ms) {
            return Ok(Err(w));
        }
        let (k0, k1) = (self.k0, self.k1);
        if lv.constant == 0 && ps.len() == 1 && ps[0].n == 0 {
            let a = ps[0].atom;
            return Ok(match tc.st.terms.view(a) {
                Term::Var(i, _) if tc.st.terms.spine(a).is_empty() => {
                    if i < k1 {
                        Err("a level pattern that is a bound variable (PBoundVar at Level)")
                    } else if i >= k0 {
                        Err("a rewrite rule left-hand side mentioning an outer variable")
                    } else if r1 == DefSing::Always && k1 > 0 {
                        Ok(Pat::Term(v))
                    } else {
                        Ok(Pat::Var { sing: r0, i, bvs: Box::new([]) })
                    }
                }
                _ => Err("a level pattern whose atom is not a variable (PDef at Level)"),
            });
        }
        Ok(Ok(Pat::Term(v)))
    }
}

/* -------------------------------------------------------------------------- */
/* rewriting during reduction: Rewriting.hs `rewrite`, NonLinMatch.hs         */
/* -------------------------------------------------------------------------- */

thread_local! {
    /// How many `rewrite` calls are active on this thread.  The matcher
    /// reduces, and reduction may rewrite, so nesting follows the term.
    static REWRITE_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The bound on [`REWRITE_DEPTH`]; past it the reduction is refused.
const MAX_REWRITE_DEPTH: u32 = 64;

/// What [`rewrite`] concluded.
pub enum Rewrote {
    /// `YesReduction`: the reduct, already applied to the leftover spine.
    Yes(TermId),
    /// `NoReduction`: no rule fired.  The blocker is what the rules that
    /// were blocked are waiting for (`Blocker::always()` if none was), and
    /// `underapplied` says some rule wanted more arguments.
    No { blocker: Blocker, underapplied: bool },
}

/// `rewrite block hd rules es` (`Rewriting.hs:533`) for a `Def f` head:
/// try `f`'s rules in order on `f es`.
pub fn rewrite(tc: &mut Tc<'_>, f: QNameId, es: &[Elim]) -> TCM<Rewrote> {
    rewrite_at(tc, f, None, es)
}

/// `rewrite` for a constructor head, `unfoldDefinitionStep`'s `Constructor`
/// arm (`Reduce.hs:748`): `c es` with `c`'s rules.  The head's type is
/// `getLocalHeadType (Con c ci [])` (`NonLinMatch.hs:487`): the
/// constructor's type applied to `freeVarsToApply c`, and to dummy terms
/// for the remaining parameters, which a `Con` spine does not carry
/// (#3211, #4755).
pub fn rewrite_con(tc: &mut Tc<'_>, c: crate::syntax_internal::ConHeadId, es: &[Elim]) -> TCM<Rewrote> {
    let cname = tc.st.terms.con_head(c).name;
    if tc.st.rewrite_rules(cname).is_empty() || !tc.st.pragma_options().rewriting {
        return Ok(Rewrote::No { blocker: Blocker::always(), underapplied: false });
    }
    let Some(t) = con_head_type(tc, cname)? else {
        return Ok(Rewrote::No { blocker: Blocker::always(), underapplied: false });
    };
    rewrite_at(tc, cname, Some(t), es)
}

/// `getTypedHead (Con c ci [])` (`NonLinMatch.hs:487`): the constructor's
/// type applied to `freeVarsToApply c` and to dummy terms for the remaining
/// parameters (#3211, #4755).  `None` when `cname` is not a constructor.
pub(crate) fn con_head_type(tc: &mut Tc<'_>, cname: QNameId) -> TCM<Option<Type>> {
    let Some((t0, npars)) = tc.st.def_id(cname).and_then(|d| tc.st.definition(d)).and_then(|d| match &d.the_def {
        Defn::Constructor(cd) => Some((d.ty.get(), cd.n_pars as usize)),
        _ => None,
    }) else {
        return Ok(None);
    };
    let qn = tc.st.terms.qname(cname).clone();
    let vs = crate::rules::decl::free_vars_to_apply(tc, &qn)?;
    let mut args: Vec<TermId> = Vec::with_capacity(npars);
    for e in &vs {
        let Some(v) = e.is_apply() else {
            return crate::monad::base::impossible();
        };
        args.push(v);
    }
    // `ws = replicate (npars - size vs) __DUMMY_TERM__`.
    while args.len() < npars {
        let d = tc.st.terms.dummy(Tier::Scratch, agda_utils::Symbol::from("rewriting.conHeadParameter"), &[]);
        args.push(d);
    }
    if args.len() > npars {
        return crate::monad::base::impossible();
    }
    let Some(t) = crate::telescope::pi_apply_m(tc, t0, &args)? else {
        return crate::monad::base::impossible();
    };
    Ok(Some(t))
}

/// `rewrite block hd rules es` with the head's type given (`Some`) or read
/// from its definition (`None`, a `Def` head).
fn rewrite_at(tc: &mut Tc<'_>, f: QNameId, head_ty: Option<Type>, es: &[Elim]) -> TCM<Rewrote> {
    let rules: Vec<RewriteRule> = tc.st.visible_rewrite_rules(f);
    let mut blocker = Blocker::always();
    let mut underapplied = false;
    // `rewritingAllowed <- anyRewritingOption`.
    if rules.is_empty() || !tc.st.pragma_options().rewriting {
        return Ok(Rewrote::No { blocker, underapplied });
    }
    let depth = REWRITE_DEPTH.with(|d| {
        let n = d.get() + 1;
        d.set(n);
        n
    });
    let res = (|| -> TCM<Rewrote> {
        if depth > MAX_REWRITE_DEPTH {
            return Err(TCErr::NotImplemented(
                "rewriting nested more deeply than this build's bound",
            ));
        }
        let Some(t) = head_ty.or_else(|| tc.st.def_id(f).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())) else {
            return Ok(Rewrote::No { blocker: blocker.clone(), underapplied });
        };
        for rew in &rules {
            let n = rew.pats.len();
            if es.len() < n {
                underapplied = true;
                continue;
            }
            // `instantiateRewriteRules` (`Monad/Signature.hs:1509`): the rule
            // applied to `freeVarsToApply (grName rew)`, so that inside the
            // module that declared it the module's parameters are the
            // current context's variables, not pattern variables
            // (Fail/Issue1652).
            let pre: Vec<TermId> = if rew.tel.entries.is_empty() {
                Vec::new()
            } else {
                let qn = tc.st.terms.qname(rew.name).clone();
                let vs = crate::rules::decl::free_vars_to_apply(tc, &qn)?;
                let mut pre = Vec::with_capacity(vs.len());
                for e in &vs {
                    let Some(v) = e.is_apply() else {
                        return crate::monad::base::impossible();
                    };
                    pre.push(v);
                }
                // `checkIApplyConfluence` here still runs the boundary check
                // in a top context (the pre-#8520 shape, Issue8519), where
                // the module-parameter substitution names variables outside
                // the context.  agda 2.9.0 has the fix; refuse rather than
                // compare against a dangling variable.
                let cx = tc.env.context.len() as u32;
                if pre.iter().any(|&v| {
                    crate::free::free_var_list(&mut tc.st.terms, &v).into_iter().any(|x| x >= cx)
                }) {
                    return Err(TCErr::NotImplemented(
                        "instantiating a rewrite rule with module parameters that are not \
                         in the current context (checkIApplyConfluence, #8520)",
                    ));
                }
                if pre.len() > rew.tel.entries.len() {
                    return Err(TCErr::NotImplemented(
                        "a rewrite rule applied to more module parameters than its \
                         telescope has (Apply GlobalRewriteRule)",
                    ));
                }
                pre
            };
            match non_lin_match(tc, rew, t, &es[..n], &pre)? {
                Matched::Yes(sub) => {
                    let rhs = crate::substitute::apply_subst_term(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        sub,
                        rew.rhs.get(),
                    );
                    let w = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, rhs, &es[n..]);
                    return Ok(Rewrote::Yes(w));
                }
                Matched::No(Some(b)) => {
                    blocker = if blocker.is_always() { b } else { Blocker::any([blocker.clone(), b]) };
                }
                Matched::No(None) => {}
            }
        }
        Ok(Rewrote::No { blocker: blocker.clone(), underapplied })
    })();
    REWRITE_DEPTH.with(|d| d.set(d.get() - 1));
    res
}

/// `Either Blocked_ Substitution`.
enum Matched {
    Yes(crate::syntax_internal::SubstId),
    /// `Left b`: `Some` when blocked on something, `None` for a plain
    /// mismatch.
    No(Option<Blocker>),
}

/// The context `k` of lambda-bound variables, innermost last.
type Bound = std::rc::Rc<Vec<crate::syntax_internal::TeleEntry>>;

fn bound_tel(k: &Bound) -> crate::syntax_internal::Telescope {
    crate::syntax_internal::Tele { entries: (**k).clone() }
}

/// A renaming still to be applied to a pattern of the rule: the `raise 1
/// ps` of the eta-expanding arms of `NonLinMatch.hs` (`:330,377`), lifted
/// under the pattern binders entered since.  `None` is the identity, the
/// rule's own patterns as stored.
type Sh = Option<crate::syntax_internal::SubstId>;

/// `lookupS rho i` for a renaming: the variable `i` becomes.
fn sh_var(tc: &mut Tc<'_>, sh: Sh, i: u32) -> TCM<u32> {
    let Some(rho) = sh else { return Ok(i) };
    let u = crate::substitute::lookup(&mut tc.st.terms, Tier::Scratch, rho, i);
    match tc.st.terms.view(u) {
        Term::Var(j, _) if tc.st.terms.spine(u).is_empty() => Ok(j),
        _ => crate::monad::base::impossible(),
    }
}

/// `liftS 1 rho`: under one more pattern binder.
fn sh_lift(tc: &mut Tc<'_>, sh: Sh) -> Sh {
    sh.map(|rho| crate::substitute::lift_s(&mut tc.st.terms, 1, rho))
}

/// `raise 1 . applySubst rho`.
fn sh_raise(tc: &mut Tc<'_>, sh: Sh) -> Sh {
    let r1 = crate::substitute::raise_s(&mut tc.st.terms, 1);
    Some(match sh {
        None => r1,
        Some(rho) => crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, r1, rho),
    })
}

fn sh_term(tc: &mut Tc<'_>, sh: Sh, u: TermId) -> TermId {
    match sh {
        None => u,
        Some(rho) => crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u),
    }
}

/// A pattern as the matcher sees it: one of the rule's under a renaming, a
/// `PTerm` it built itself (`PTerm (var 0)` of the function-type arms), or a
/// `PDef`/`PBoundVar` whose arguments it extended (`raise 1 ps ++ [Apply
/// (PTerm (var 0))]`, `ps ++ [Proj fld]`).
#[derive(Clone)]
enum TP<'a> {
    Pat(&'a NLPat, Sh),
    /// `PTerm u`, `u` already in the current context.
    Term(TermId),
    Def(QNameId, PList<'a>),
    /// The index is final (the renaming already applied).
    BoundVar(u32, PList<'a>),
}

#[derive(Clone)]
enum PItem<'a> {
    Apply(ArgInfoId, TP<'a>),
    Proj(QNameId),
    /// `IApply x y p`: only `p` is matched (`NonLinMatch.hs:176`).
    IApply(TP<'a>),
}

/// The eliminations of a `PDef`/`PBoundVar`: the rule's own under a
/// renaming, or a list the matcher built.
#[derive(Clone)]
enum PList<'a> {
    Slice(&'a [PElim<NLPat>], Sh),
    Items(std::rc::Rc<[PItem<'a>]>),
}

impl<'a> PList<'a> {
    fn len(&self) -> usize {
        match self {
            PList::Slice(ps, _) => ps.len(),
            PList::Items(xs) => xs.len(),
        }
    }

    fn get(&self, j: usize) -> PItem<'a> {
        match self {
            PList::Slice(ps, sh) => match &ps[j] {
                PElim::Apply(i, p) => PItem::Apply(*i, TP::Pat(p, *sh)),
                PElim::Proj(_, f) => PItem::Proj(*f),
                PElim::IApply(_, _, p) => PItem::IApply(TP::Pat(p, *sh)),
            },
            PList::Items(xs) => xs[j].clone(),
        }
    }

    fn to_vec(&self) -> Vec<PItem<'a>> {
        (0..self.len()).map(|j| self.get(j)).collect()
    }
}

/// `raise 1` of a pattern list.  The lists the matcher raises are a `PDef`'s
/// or `PBoundVar`'s own arguments, whose items are the rule's patterns and
/// `PTerm`s; a list of `mkField` patterns is matched, never raised.
fn raise_items<'a>(tc: &mut Tc<'_>, ps: &PList<'a>) -> TCM<Vec<PItem<'a>>> {
    let mut out = Vec::with_capacity(ps.len() + 1);
    for j in 0..ps.len() {
        out.push(match ps.get(j) {
            PItem::Proj(f) => PItem::Proj(f),
            PItem::IApply(TP::Pat(p, sh)) => {
                let sh = sh_raise(tc, sh);
                PItem::IApply(TP::Pat(p, sh))
            }
            PItem::IApply(_) => return crate::monad::base::impossible(),
            PItem::Apply(i, TP::Pat(p, sh)) => {
                let sh = sh_raise(tc, sh);
                PItem::Apply(i, TP::Pat(p, sh))
            }
            PItem::Apply(i, TP::Term(u)) => {
                PItem::Apply(i, TP::Term(crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, u)))
            }
            PItem::Apply(_, TP::Def(..) | TP::BoundVar(..)) => return crate::monad::base::impossible(),
        });
    }
    Ok(out)
}

/// The fields of the record `d`, as `argFromDom` of `_recFields`.
fn record_fields(tc: &mut Tc<'_>, d: QNameId) -> Option<Vec<(ArgInfoId, QNameId)>> {
    let fields: Vec<_> = match tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| &x.the_def) {
        Some(Defn::Record(rd)) => rd.fields.to_vec(),
        _ => return None,
    };
    Some(fields.into_iter().map(|f| (tc.st.terms.intern_arg_info(f.info.clone()), f.thing)).collect())
}

/// `pathViewAsPi'whnf t` at a path type `PathP A x y` (`t` reduced): the
/// interval domain, the codomain `El (raise 1 s) (raise 1 A `apply` [var
/// 0])` under it, and `raise 1 v `applyE` [IApply (raise 1 x) (raise 1 y)
/// (var 0)]` (`NonLinPattern.hs:146`, `NonLinMatch.hs:365`).  `None` when
/// `t` is not a path type.
fn path_as_pi_body(tc: &mut Tc<'_>, t: Type, v: TermId) -> TCM<Option<(crate::syntax_internal::DomId, Type, TermId)>> {
    let crate::monad::builtin::PathView::PathType { sort, ty, lhs, rhs, .. } = crate::monad::builtin::path_view(tc, t)
    else {
        return Ok(None);
    };
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(interval.sort),
            value: interval.term,
        },
    );
    let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
    let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
    let a1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, ty.1);
    let x1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, lhs.1);
    let y1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, rhs.1);
    let v1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
    let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let cod_t = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, a1, &[Elim::Apply(info, x0)]);
    let body = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v1, &[Elim::IApply(x1, y1, x0)]);
    Ok(Some((dom, Type { sort: s1, term: cod_t }, body)))
}

/// The codomain of a `Pi` under its binder (a `NoAbs` body raised).
fn cod_under(tc: &mut Tc<'_>, b: crate::syntax_internal::Abs<Type>) -> Type {
    match b.kind {
        crate::syntax_internal::AbsKind::Abs => b.body,
        crate::syntax_internal::AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

/// One unit of the matcher's work list.
enum Task<'a> {
    /// `match r gamma k t p v` for a term.
    Term { irr: bool, k: Bound, t: Type, p: TP<'a>, v: TermId },
    /// `match r gamma k (t, hd) ps es`; `hd` is `hd []`, the head the
    /// eliminations apply to (read by a `Proj`).
    Elims { irr: bool, k: Bound, t: Type, hd: TermId, ps: PList<'a>, es: Vec<Elim> },
    /// `instance Match NLPType Type`.
    Ty { irr: bool, k: Bound, p: &'a NLPType<NLPat>, sh: Sh, v: Type },
    /// `instance Match NLPSort Sort`.
    Sort { irr: bool, k: Bound, p: &'a NLPSort<NLPat>, sh: Sh, s: crate::syntax_internal::SortId },
}

/// `nonLinMatch gamma (t, hd) ps es` (`NonLinMatch.hs:438`), for the
/// fragment [`PatternFrom`] builds.  An explicit work list replaces the
/// recursion of the `Match` instances.  Reduction under `k` needs no
/// context; conversion does, and runs under `addContext k` as upstream's.
///
/// `pre` are the arguments `instantiateRewriteRule` applies the rule to: they
/// replace the outermost `pre.len()` variables of `grContext`.  Upstream's
/// `apply` substitutes `PTerm`s for those variables
/// (`Substitute.hs:279`); here they are bound in `sub` from the start, and
/// an occurrence of one in a pattern is the postponed equation its `PTerm`
/// would have made, so the checks happen in upstream's order.
fn non_lin_match(
    tc: &mut Tc<'_>,
    rew: &RewriteRule,
    t: Type,
    es: &[Elim],
    pre: &[TermId],
) -> TCM<Matched> {
    let mut sub: rustc_hash::FxHashMap<u32, (bool, TermId)> = Default::default();
    let ntel = rew.tel.entries.len() as u32;
    let npre = pre.len() as u32;
    // Variable `j` of `grContext` is entry `ntel - 1 - j`; the first `npre`
    // entries are instantiated.
    let pre_bound = |j: u32| j >= ntel - npre;
    for (pos, &v) in pre.iter().enumerate() {
        sub.insert(ntel - 1 - pos as u32, (false, v));
    }
    // `PostponedEquation k a lhs rhs`.
    let mut eqs: Vec<(Bound, Type, TermId, TermId)> = Vec::new();
    let k0: Bound = std::rc::Rc::new(Vec::new());
    let hd0 = crate::confluence::head_term(tc, rew.head, &[]);
    let mut work: Vec<Task<'_>> = vec![Task::Elims {
        irr: false,
        k: k0,
        t,
        hd: hd0,
        ps: PList::Slice(&rew.pats, None),
        es: es.to_vec(),
    }];
    while let Some(task) = work.pop() {
        match task {
            // `instance Match [Elim' NLPat] Elims` (`NonLinMatch.hs:155-206`).
            Task::Elims { irr, k, mut t, mut hd, ps, es } => {
                if ps.len() != es.len() {
                    return Ok(Matched::No(None));
                }
                let mut next: Vec<Task<'_>> = Vec::with_capacity(ps.len());
                for (j, e) in es.iter().enumerate() {
                    let (pinfo, p) = match ps.get(j) {
                        PItem::Apply(i, p) => (i, p),
                        // ```haskell
                        // (IApply x y p , IApply u v i) -> addContext k (pathView =<< reduce t) >>= \case
                        //   PathType s q l b _u _v -> do
                        //     interval <- fromRight __IMPOSSIBLE__ <$> runExceptT primIntervalType
                        //     match r gamma k interval p i
                        //     let t' = El s $ unArg b `apply` [ defaultArg i ]
                        //     let hd' = hd . (IApply u v i:)
                        //     match r gamma k (t',hd') ps vs
                        //   t -> mzero
                        // (IApply{} , _    ) -> __IMPOSSIBLE__ -- TODO
                        // ```
                        PItem::IApply(p) => {
                            let Elim::IApply(_, _, i) = *e else {
                                return Err(TCErr::NotImplemented(
                                    "matching an interval application pattern against another \
                                     elimination (NonLinMatch.hs __IMPOSSIBLE__)",
                                ));
                            };
                            let tr = crate::reduce::whnf_type(tc, t.term)?.ignore();
                            let crate::monad::builtin::PathView::PathType { sort, ty, .. } =
                                crate::monad::builtin::path_view(tc, Type { sort: t.sort, term: tr })
                            else {
                                return Ok(Matched::No(None));
                            };
                            let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
                            next.push(Task::Term { irr, k: k.clone(), t: interval, p, v: i });
                            let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                            let term = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, ty.1, &[Elim::Apply(info, i)]);
                            t = Type { sort, term };
                            hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[*e]);
                            continue;
                        }
                        // ```haskell
                        // (Proj o f, Proj o' f') | f == f' -> do
                        //   addContext k (getDefType f =<< reduce t) >>= \case
                        //     Just (El _ (Pi a b)) -> do
                        //       let u = hd []
                        //           t' = b `absApp` u
                        //       hd' <- addContext k $ applyE <$> applyDef o f (argFromDom a $> u)
                        //       match r gamma k (t',hd') ps vs
                        //     _ -> no
                        // (Proj _ f, Proj _ f') | otherwise -> mzero
                        // (Proj{} , Apply{}) -> no
                        // ```
                        PItem::Proj(f) => {
                            match *e {
                                Elim::Proj(o, f2) if f2 == f => {
                                    let tel = bound_tel(&k);
                                    let r = tc.add_context_tele(&tel, |tc| {
                                        crate::conversion::elims::project_typed(tc, hd, t, o, f)
                                    })?;
                                    match r {
                                        Some((hd2, t2)) => {
                                            hd = hd2;
                                            t = t2;
                                            continue;
                                        }
                                        None => return Ok(Matched::No(None)),
                                    }
                                }
                                // A mismatch of projections is `mzero`, of
                                // `Apply` against `Proj` is `no` (not
                                // blocked here, where `r` is relevant or not).
                                Elim::Proj(..) | Elim::Apply(..) => return Ok(Matched::No(None)),
                                Elim::IApply(..) => {
                                    return Err(TCErr::NotImplemented(
                                        "matching a rewrite rule against an interval application \
                                         (NonLinMatch.hs __IMPOSSIBLE__)",
                                    ))
                                }
                            }
                        }
                    };
                    let v = match *e {
                        Elim::Apply(_, v) => v,
                        // `(Apply{}, Proj{}) -> no`.
                        Elim::Proj(..) => return Ok(Matched::No(None)),
                        // `(_ , IApply{}) -> __IMPOSSIBLE__`.
                        Elim::IApply(..) => {
                            return Err(TCErr::NotImplemented(
                                "matching a rewrite rule against an interval application \
                                 (NonLinMatch.hs __IMPOSSIBLE__)",
                            ))
                        }
                    };
                    let tr = crate::reduce::whnf_type(tc, t.term)?.ignore();
                    let Term::Pi(dom, b) = tc.st.terms.view(tr) else {
                        // "application at non-pi type (possible
                        // non-confluence?)": `mzero`.
                        return Ok(Matched::No(None));
                    };
                    let a = tc.st.terms.dom(dom).as_type();
                    // `r' = r `composeRelevance` getRelevance p`.
                    let irr2 = irr || agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(pinfo));
                    next.push(Task::Term { irr: irr2, k: k.clone(), t: a, p, v });
                    t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, v);
                    hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[*e]);
                }
                // Left to right, as upstream.
                work.extend(next.into_iter().rev());
            }
            // ```haskell
            // match r gamma k _ (NLPType sp p) (El s a) = workOnTypes $ do
            //   match r gamma k () sp s
            //   match r gamma k (sort s) p a
            // ```
            Task::Ty { irr, k, p, sh, v } => {
                let st = Type {
                    sort: tc.st.terms.univ_sort_of(Tier::Scratch, v.sort),
                    term: tc.st.terms.sort_term(Tier::Scratch, v.sort),
                };
                work.push(Task::Term { irr, k: k.clone(), t: st, p: TP::Pat(&p.el, sh), v: v.term });
                work.push(Task::Sort { irr, k, p: &p.sort, sh, s: v.sort });
            }
            // `instance Match NLPSort Sort` (`NonLinMatch.hs:214`).  Its `no`
            // is a plain mismatch whatever the relevance.
            Task::Sort { irr, k, p, sh, s } => {
                let (s, b) = match crate::conversion::sorts::reduce_sort(tc, s)? {
                    Blocked::NotBlocked(_, s) => (s, None),
                    Blocked::Blocked(b, s) => (s, Some(b)),
                };
                let node = tc.st.terms.view_sort(s);
                match (p, node) {
                    (NLPSort::Univ(u, lp), Sort::Univ(u2, l)) if *u == u2 => {
                        // `instance Match NLPat Level`: the level as a term
                        // at the builtin `Level` type.
                        let lt = crate::monad::builtin::level_type(tc)?;
                        let lv = tc.st.terms.level_term(Tier::Scratch, l);
                        work.push(Task::Term { irr, k, t: lt, p: TP::Pat(lp, sh), v: lv });
                    }
                    (NLPSort::Inf(u, n), Sort::Inf(u2, n2)) if *u == u2 && *n == n2 => {}
                    (NLPSort::SizeUniv, Sort::SizeUniv)
                    | (NLPSort::LockUniv, Sort::LockUniv)
                    | (NLPSort::LevelUniv, Sort::LevelUniv)
                    | (NLPSort::IntervalUniv, Sort::IntervalUniv) => {}
                    (_, Sort::UnivSort(..) | Sort::PiSort(..) | Sort::FunSort(..)) => {
                        return Ok(Matched::No(b));
                    }
                    (_, Sort::MetaS(m, _)) => return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m)))),
                    _ => return Ok(Matched::No(None)),
                }
            }
            // `instance Match NLPat Term`.
            Task::Term { irr, k, t, p, v } => {
                let n = k.len() as u32;
                let (v, vblock) = match crate::conversion::whnf_term_site(tc, true, v)? {
                    Blocked::NotBlocked(_, x) => (x, None),
                    Blocked::Blocked(b, x) => (x, Some(b)),
                };
                let (tt, tblock) = match crate::reduce::whnf_type(tc, t.term)? {
                    Blocked::NotBlocked(_, x) => (x, None),
                    Blocked::Blocked(b, x) => (x, Some(b)),
                };
                let t = Type { sort: t.sort, term: tt };
                let b = match (vblock, tblock) {
                    (None, None) => None,
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (Some(x), Some(y)) => Some(Blocker::any([x, y])),
                };
                // `prop <- isPropM t`; `r = if prop then irrelevant else r0`.
                let prop = match crate::conversion::sorts::reduce_sort(tc, t.sort)? {
                    Blocked::NotBlocked(_, s) => matches!(
                        tc.st.terms.view_sort(s),
                        Sort::Univ(Univ::UProp, _) | Sort::Inf(Univ::UProp, _)
                    ),
                    Blocked::Blocked(..) => {
                        return Err(TCErr::NotImplemented(
                            "matching a rewrite rule at a type whose sort is blocked \
                             (NonLinMatch.hs isPropM, fromRight __IMPOSSIBLE__)",
                        ))
                    }
                };
                let irr = irr || prop;
                // `no = if isIrrelevant r then yes else matchingBlocked b`.
                let no = |b: Option<Blocker>| if irr { None } else { Some(Matched::No(b)) };
                // `etaRecord <- addContext k $ isEtaRecordType t`.
                let eta_record = is_eta_record_type(tc, t.term);
                // A `PDef`/`PBoundVar` of the rule, with its renaming pushed
                // into its arguments.
                let p = match p {
                    TP::Pat(NLPat::Def { f, args }, sh) => TP::Def(*f, PList::Slice(args, sh)),
                    TP::Pat(NLPat::BoundVar { i, args }, sh) => {
                        let i = sh_var(tc, sh, *i)?;
                        TP::BoundVar(i, PList::Slice(args, sh))
                    }
                    p => p,
                };
                match p {
                    TP::Pat(NLPat::Def { .. } | NLPat::BoundVar { .. }, _) => {
                        return crate::monad::base::impossible()
                    }
                    TP::Pat(NLPat::Var { i, bvs, .. }, sh) => {
                        let i = sh_var(tc, sh, *i)?;
                        // `applyBV` (`Substitute.hs:1085`) leaves `bvs` as
                        // they are under a renaming, which is right for the
                        // variables bound inside the renamed pattern only.
                        if sh.is_some() {
                            for (_, j) in bvs.iter() {
                                if sh_var(tc, sh, *j)? != *j {
                                    return Err(TCErr::NotImplemented(
                                        "a higher-order rewrite rule variable applied to a \
                                         variable bound outside a subpattern the matcher \
                                         eta-expanded (applyBV under raise)",
                                    ));
                                }
                            }
                        }
                        if i >= n && pre_bound(i - n) {
                            // `applyBV (PTerm u) ys = PTerm (u `apply` map var ys)`
                            // and `PTerm u` is `tellEq` unless irrelevant (#8231).
                            if !irr {
                                let es: Vec<Elim> = bvs
                                    .iter()
                                    .map(|(info, j)| Elim::Apply(*info, tc.st.terms.var(Tier::Scratch, *j, &[])))
                                    .collect();
                                let u = tc.st.terms.var(Tier::Scratch, i, &es);
                                eqs.push((k.clone(), t, u, v));
                            }
                            continue;
                        }
                        if n == 0 {
                            // `tellSub r i t v`.
                            if let Some(fail) = tell_sub(tc, &mut sub, irr, i, t, v)? {
                                return Ok(Matched::No(fail));
                            }
                            continue;
                        }
                        // ```haskell
                        // let allowedVars = VarSet.fromList vars
                        //     badVars = VarSet.complement n allowedVars
                        //     perm = Perm n $ reverse vars
                        //     tel = permuteContext perm k
                        // ok <- addContext k $ reallyFree badVars v
                        // case ok of
                        //   Right (Just v) -> tellSub r (i-n) (telePi tel …) (teleLam tel $ renameP impossible perm v)
                        // ```
                        //
                        // `reallyFree` reduces `v` to get rid of a bad
                        // variable.  When every remaining occurrence is
                        // under a meta the match is *blocked* on those metas
                        // (`Left b -> block b`), not a mismatch: reporting a
                        // plain mismatch made `F _m` (against `F (λ _ → c)`)
                        // look neutral, and conversion decomposed
                        // `F _m = F g` where agda postpones
                        // (RejPLamConstBlockedDecomposes).  A rigid
                        // occurrence is `no ""`, which carries the blocker
                        // of `v`'s and `t`'s own reduction.
                        let mut bad_vars = crate::free::VarSet::new();
                        for x in 0..n {
                            if !bvs.iter().any(|(_, j)| *j == x) {
                                bad_vars.insert(x as usize);
                            }
                        }
                        // A bad variable under a meta that is already
                        // solved: agda 2.9.0's `reallyFree` blocks on that
                        // meta, and conversion's `addConstraint` then hits
                        // `__IMPOSSIBLE__` (exit 120, RejEtaArmAgdaCrashes:
                        // a sort meta applied to the bound variable).
                        // Whether agda's term still holds the solved meta
                        // depends on its elaboration; refuse whenever this
                        // one's does.
                        let fm = crate::free::free_var_map(&mut tc.st.terms, &v);
                        if crate::free::flexible_vars(&fm).iter().any(|(x, ms)| {
                            bad_vars.member(*x as usize) && ms.iter().any(|m| !tc.st.is_open_meta(*m))
                        }) {
                            return Err(TCErr::NotImplemented(
                                "matching a higher-order rewrite rule variable where a bound \
                                 variable occurs under a solved metavariable (reallyFree blocks \
                                 on it; agda 2.9.0 hits __IMPOSSIBLE__)",
                            ));
                        }
                        let v = match crate::free::reduce::really_free(tc, &bad_vars, v)? {
                            Ok(Some(v)) => v,
                            Ok(None) => {
                                if let Some(r) = no(b.clone()) {
                                    return Ok(r);
                                }
                                continue;
                            }
                            // `block b' = matchingBlocked (b <> b')`.
                            Err(b2) => {
                                if irr {
                                    continue;
                                }
                                let blk = match b.clone() {
                                    None => b2,
                                    Some(b1) => Blocker::all([b1, b2]),
                                };
                                return Ok(Matched::No(Some(blk)));
                            }
                        };
                        let m = bvs.len() as u32;
                        let rho = rename_bvs(tc, n, &bvs[..], m);
                        let body = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
                        let mut lam = body;
                        for (info, j) in bvs.iter().rev() {
                            let name = k[(n - 1 - *j) as usize].name;
                            let kind = crate::substitute::binder_kind(&mut tc.st.terms, lam);
                            lam = tc.st.terms.lam(
                                Tier::Scratch,
                                *info,
                                crate::syntax_internal::Abs { name, kind, body: lam },
                            );
                        }
                        let gi = i - n;
                        match sub.get(&gi).copied() {
                            None => {
                                sub.insert(gi, (irr, lam));
                            }
                            Some(_) if irr => {}
                            Some((true, _)) => {
                                sub.insert(gi, (irr, lam));
                            }
                            Some((false, v_old)) => {
                                // A second binding: `equal (telePi tel t') v'
                                // v_old`, in the outer context, with `tel =
                                // permuteContext perm k` and `t' = renameP
                                // impossible perm t`.
                                let a = permuted_pi(tc, &k, &bvs[..], t)?;
                                if let Some(fail) = equal(tc, a, lam, v_old)? {
                                    return Ok(Matched::No(fail));
                                }
                            }
                        }
                    }
                    TP::Pat(NLPat::Term(u), sh) => {
                        if !irr {
                            let u = sh_term(tc, sh, u.get());
                            eqs.push((k.clone(), t, u, v));
                        }
                    }
                    TP::Term(u) => {
                        if !irr {
                            eqs.push((k.clone(), t, u, v));
                        }
                    }
                    // ```haskell
                    // PPi pa pb -> case v of
                    //   Pi a b -> do
                    //     match r gamma k () pa a
                    //     k' <- extendContext k (absName b) a
                    //     match r gamma k' () (absBody pb) (absBody b)
                    //   v -> maybeBlock v
                    // ```
                    TP::Pat(NLPat::Pi { dom: pa, cod: pb, .. }, sh) => match tc.st.terms.view(v) {
                        Term::Pi(dom, b2) => {
                            let d = *tc.st.terms.dom(dom);
                            if d.sort.is_none() {
                                return Err(TCErr::NotImplemented(
                                    "matching a Pi pattern against a domain without a sort",
                                ));
                            }
                            let body = cod_under(tc, b2);
                            let mut k2 = (*k).clone();
                            k2.push(crate::syntax_internal::TeleEntry { name: b2.name, dom });
                            let sh2 = sh_lift(tc, sh);
                            work.push(Task::Ty { irr, k: std::rc::Rc::new(k2), p: pb, sh: sh2, v: body });
                            work.push(Task::Ty { irr, k: k.clone(), p: pa, sh, v: d.as_type() });
                        }
                        // `maybeBlock`.
                        Term::MetaV(m, _) => return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m)))),
                        _ => {
                            if let Some(r) = no(b.clone()) {
                                return Ok(r);
                            }
                        }
                    },
                    // `PSort ps -> case v of Sort s -> match () ps s; v -> maybeBlock v`.
                    TP::Pat(NLPat::Sort(ps), sh) => match tc.st.terms.view(v) {
                        Term::Sort(s) => work.push(Task::Sort { irr, k: k.clone(), p: ps, sh, s }),
                        Term::MetaV(m, _) => return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m)))),
                        _ => {
                            if let Some(r) = no(b.clone()) {
                                return Ok(r);
                            }
                        }
                    },
                    TP::Pat(NLPat::Lam { body: pbody, .. }, sh) => match tc.st.terms.view(t.term) {
                        // ```haskell
                        // Pi a b -> do
                        //   let body = raise 1 v `apply` [Arg i (var 0)]
                        //   k' <- extendContext k (absName b) a
                        //   match r gamma k' (absBody b) (absBody p') body
                        // ```
                        Term::Pi(dom, b2) => {
                            let info = tc.st.terms.dom(dom).info;
                            let bv = eta_body(tc, info, v);
                            let cod = cod_under(tc, b2);
                            let mut k2 = (*k).clone();
                            k2.push(crate::syntax_internal::TeleEntry { name: b2.name, dom });
                            let sh2 = sh_lift(tc, sh);
                            work.push(Task::Term {
                                irr,
                                k: std::rc::Rc::new(k2),
                                t: cod,
                                p: TP::Pat(pbody, sh2),
                                v: bv,
                            });
                        }
                        Term::MetaV(m, _) => {
                            { // `maybeBlock` blocks even when irrelevant (NonLinMatch.hs:295)
                                return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m))));
                            }
                        }
                        _ => {
                            // ```haskell
                            // _ | Left ((a,b),(x,y)) <- pview t -> do
                            //   let body = raise 1 v `applyE` [ IApply (raise 1 x) (raise 1 y) $ var 0 ]
                            //   k' <- extendContext k "i" a
                            //   match r gamma k' (absBody b) (absBody p') body
                            // ```
                            if let Some((dom, cod, body)) = path_as_pi_body(tc, t, v)? {
                                let mut k2 = (*k).clone();
                                k2.push(crate::syntax_internal::TeleEntry { name: agda_utils::Symbol::from("i"), dom });
                                let sh2 = sh_lift(tc, sh);
                                work.push(Task::Term {
                                    irr,
                                    k: std::rc::Rc::new(k2),
                                    t: cod,
                                    p: TP::Pat(pbody, sh2),
                                    v: body,
                                });
                                continue;
                            }
                            if let Some(r) = no(None) {
                                return Ok(r);
                            }
                        }
                    },
                    TP::BoundVar(i, ps) => {
                        let v = crate::conversion::levels::un_level(&tc.st.terms, v);
                        match tc.st.terms.view(v) {
                            Term::Var(i2, _) if i < n && i == i2 => {
                                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                                // `ti <- addContext gamma $ addContext k $ typeOfBV i`.
                                let entry = k[(n - 1 - i) as usize].dom;
                                let ti0 = tc.st.terms.dom(entry).as_type();
                                let rho = crate::substitute::raise_s(&mut tc.st.terms, i + 1);
                                let ti = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ti0);
                                let hd = bare_head(tc, v);
                                work.push(Task::Elims { irr, k: k.clone(), t: ti, hd, ps, es });
                            }
                            // ```haskell
                            // _ | Pi a b <- unEl t -> do
                            //   let ai    = domInfo a
                            //       pbody = PBoundVar (1 + i) $ raise 1 ps ++! [ Apply $ Arg ai $ PTerm $ var 0 ]
                            //       body  = raise 1 v `apply` [ Arg ai $ var 0 ]
                            //   k' <- extendContext k (absName b) a
                            //   match r gamma k' (absBody b) pbody body
                            // ```
                            _ if matches!(tc.st.terms.view(t.term), Term::Pi(..)) => {
                                let Term::Pi(dom, b2) = tc.st.terms.view(t.term) else { unreachable!() };
                                let (k2, cod, body, items) = eta_pi(tc, &k, dom, b2, v, &ps)?;
                                work.push(Task::Term { irr, k: k2, t: cod, p: TP::BoundVar(i + 1, items), v: body });
                            }
                            // ```haskell
                            // _ | Just (d, pars) <- etaRecord -> do
                            //   …
                            //       let flds = map' argFromDom $ _recFields def
                            //           ps'  = map' (fmap $ \fld -> PBoundVar i (ps ++! [Proj ProjSystem fld])) flds
                            //       match r gamma k (ct, Con c ci) (map' Apply ps') (map' Apply vs)
                            // ```
                            _ if eta_record.is_some() => {
                                let Some((d, pars)) = eta_record.clone() else { unreachable!() };
                                match eta_record_match(tc, &k, d, &pars, t, v, |fld, ps| {
                                    TP::BoundVar(i, with_proj(ps, fld))
                                }, &ps, None)? {
                                    Some(task) => work.push(task(irr)),
                                    None => {
                                        if let Some(r) = no(b.clone()) {
                                            return Ok(r);
                                        }
                                    }
                                }
                            }
                            Term::MetaV(m, _) => {
                                { // `maybeBlock` blocks even when irrelevant (NonLinMatch.hs:295)
                                    return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m))));
                                }
                            }
                            _ => {
                                if let Some(r) = no(b.clone()) {
                                    return Ok(r);
                                }
                            }
                        }
                    }
                    TP::Def(f, ps) => {
                        let v = crate::conversion::levels::un_level(&tc.st.terms, v);
                        let v = crate::monad::builtin::constructor_form(tc, v);
                        match tc.st.terms.view(v) {
                            Term::Def(f2, _) if f2 == f => {
                                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                                let Some(ft) =
                                    tc.st.def_id(f).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
                                else {
                                    return Ok(Matched::No(None));
                                };
                                let hd = bare_head(tc, v);
                                work.push(Task::Elims { irr, k: k.clone(), t: ft, hd, ps, es });
                            }
                            Term::Con(c, _, _) if tc.st.terms.con_head(c).name == f => {
                                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                                let ct = if n == 0 {
                                    crate::rules::lhs::fully_applied_con_type(tc, c, t)?
                                } else {
                                    let tel = bound_tel(&k);
                                    tc.add_context_tele(&tel, |tc| {
                                        crate::rules::lhs::fully_applied_con_type(tc, c, t)
                                    })?
                                };
                                match ct {
                                    Some((_, _, ct)) => {
                                        let hd = bare_head(tc, v);
                                        work.push(Task::Elims { irr, k: k.clone(), t: ct, hd, ps, es });
                                    }
                                    None => {
                                        if let Some(r) = no(b.clone()) {
                                            return Ok(r);
                                        }
                                    }
                                }
                            }
                            Term::Level(_) => {
                                return Err(TCErr::NotImplemented(
                                    "matching a rewrite rule pattern against a level (unLevel)",
                                ))
                            }
                            // ```haskell
                            // _ | Pi a b <- unEl t -> do
                            //   let ai    = domInfo a
                            //       pbody = PDef f $ raise 1 ps ++! [ Apply $ Arg ai $ PTerm $ var 0 ]
                            //       body  = raise 1 v `apply` [ Arg (domInfo a) $ var 0 ]
                            //   k' <- extendContext k (absName b) a
                            //   match r gamma k' (absBody b) pbody body
                            // ```
                            _ if matches!(tc.st.terms.view(t.term), Term::Pi(..)) => {
                                let Term::Pi(dom, b2) = tc.st.terms.view(t.term) else { unreachable!() };
                                let (k2, cod, body, items) = eta_pi(tc, &k, dom, b2, v, &ps)?;
                                work.push(Task::Term { irr, k: k2, t: cod, p: TP::Def(f, items), v: body });
                            }
                            // ```haskell
                            // _ | Just (d, pars) <- etaRecord -> do
                            //   RecordDefn def <- addContext k $ theDef <$> getConstInfo d
                            //   metelcivs <- addContext k $ etaExpandRecord_ d pars def v
                            //   case metelcivs of
                            //     Nothing -> no "" -- Issue #8636
                            //     Just (tel, c, ci, vs) -> addContext k (getFullyAppliedConType c t) >>= \case
                            //       Just (_ , ct) -> do
                            //         let flds = map' argFromDom $ _recFields def
                            //             mkField fld = PDef f (ps ++! [Proj ProjSystem fld])
                            //             ps' | conName c == f = ps   -- Issue #3335
                            //                 | otherwise      = map' (Apply . fmap mkField) flds
                            //         match r gamma k (ct, Con c ci) ps' (map' Apply vs)
                            //       Nothing -> no ""
                            // ```
                            // Before `maybeBlock`: a meta at an eta record
                            // type is expanded into its projections, as
                            // upstream.
                            _ if eta_record.is_some() => {
                                let Some((d, pars)) = eta_record.clone() else { unreachable!() };
                                match eta_record_match(tc, &k, d, &pars, t, v, |fld, ps| {
                                    TP::Def(f, with_proj(ps, fld))
                                }, &ps, Some(f))? {
                                    Some(task) => work.push(task(irr)),
                                    None => {
                                        if let Some(r) = no(b.clone()) {
                                            return Ok(r);
                                        }
                                    }
                                }
                            }
                            Term::MetaV(m, _) => {
                                { // `maybeBlock` blocks even when irrelevant (NonLinMatch.hs:295)
                                    return Ok(Matched::No(Some(Blocker::UnblockOnMeta(m))));
                                }
                            }
                            _ => {
                                if let Some(r) = no(b.clone()) {
                                    return Ok(r);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // `makeSubstitution gamma sub`: every variable must be bound.
    let n = rew.tel.entries.len() as u32;
    let mut vals = Vec::with_capacity(n as usize);
    for i in 0..n {
        let Some((irr, v)) = sub.get(&i).copied() else {
            return Ok(Matched::No(None));
        };
        vals.push(if irr { tc.st.terms.dont_care(Tier::Scratch, v) } else { v });
    }
    let s = crate::substitute::parallel_s(&mut tc.st.terms, &vals);
    // `checkPostponedEquations sub eqs`:
    // `lhs' = applySubst (liftS (size k) sub) lhs`, compared under `k`.
    for (k, a, lhs, rhs) in eqs {
        let kn = k.len() as u32;
        let sk = crate::substitute::lift_s(&mut tc.st.terms, kn, s);
        let lhs2 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sk, lhs);
        let res = if kn == 0 {
            equal(tc, a, lhs2, rhs)?
        } else {
            let tel = bound_tel(&k);
            tc.add_context_tele(&tel, |tc| equal(tc, a, lhs2, rhs))?
        };
        if let Some(fail) = res {
            return Ok(Matched::No(fail));
        }
    }
    Ok(Matched::Yes(s))
}

/// `raise 1 v `apply` [Arg i (var 0)]`.
fn eta_body(tc: &mut Tc<'_>, info: ArgInfoId, v: TermId) -> TermId {
    let v1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, v);
    let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v1, &[Elim::Apply(info, x0)])
}

/// The function-type arms of `PDef`/`PBoundVar`: the extended context, the
/// codomain, the body and `raise 1 ps ++ [Apply (PTerm (var 0))]`.
fn eta_pi<'a>(
    tc: &mut Tc<'_>,
    k: &Bound,
    dom: crate::syntax_internal::DomId,
    b2: crate::syntax_internal::Abs<Type>,
    v: TermId,
    ps: &PList<'a>,
) -> TCM<(Bound, Type, TermId, PList<'a>)> {
    let info = tc.st.terms.dom(dom).info;
    let mut items = raise_items(tc, ps)?;
    let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    items.push(PItem::Apply(info, TP::Term(x0)));
    let body = eta_body(tc, info, v);
    let cod = cod_under(tc, b2);
    let mut k2 = (**k).clone();
    k2.push(crate::syntax_internal::TeleEntry { name: b2.name, dom });
    Ok((std::rc::Rc::new(k2), cod, body, PList::Items(items.into())))
}

/// `ps ++ [Proj ProjSystem fld]`.
fn with_proj<'a>(ps: &PList<'a>, fld: QNameId) -> PList<'a> {
    let mut items = ps.to_vec();
    items.push(PItem::Proj(fld));
    PList::Items(items.into())
}

/// The eta-record arms of `PDef`/`PBoundVar`: eta-expand `v` at the record
/// type `d pars` and match the field patterns `field fld ps` (or `ps`
/// itself, when `con` is the record constructor's name, #3335) against its
/// fields.  `None` is `no ""` (#8636, or no constructor type).
#[allow(clippy::too_many_arguments)]
fn eta_record_match<'a>(
    tc: &mut Tc<'_>,
    k: &Bound,
    d: QNameId,
    pars: &[Elim],
    t: Type,
    v: TermId,
    field: impl Fn(QNameId, &PList<'a>) -> TP<'a>,
    ps: &PList<'a>,
    con: Option<QNameId>,
) -> TCM<Option<impl FnOnce(bool) -> Task<'a>>> {
    let n = k.len();
    let tel = bound_tel(k);
    let ex = if n == 0 {
        crate::conversion::atom::eta_expand_record_full(tc, false, d, pars, v)?
    } else {
        tc.add_context_tele(&tel, |tc| crate::conversion::atom::eta_expand_record_full(tc, false, d, pars, v))?
    };
    let Some(ex) = ex else { return Ok(None) };
    let ct = if n == 0 {
        crate::rules::lhs::fully_applied_con_type(tc, ex.con, t)?
    } else {
        tc.add_context_tele(&tel, |tc| crate::rules::lhs::fully_applied_con_type(tc, ex.con, t))?
    };
    let Some((_, _, ct)) = ct else { return Ok(None) };
    let ps2 = if con == Some(tc.st.terms.con_head(ex.con).name) {
        ps.clone()
    } else {
        let Some(flds) = record_fields(tc, d) else {
            return crate::monad::base::impossible();
        };
        let items: Vec<PItem<'a>> = flds.into_iter().map(|(info, fld)| PItem::Apply(info, field(fld, ps))).collect();
        PList::Items(items.into())
    };
    let es: Vec<Elim> = ex.args.iter().map(|(i, u)| Elim::Apply(*i, *u)).collect();
    let hd = tc.st.terms.con(Tier::Scratch, ex.con, agda_syntax::common::ConOrigin::ConOSystem, &[]);
    let k = k.clone();
    Ok(Some(move |irr| Task::Elims { irr, k, t: ct, hd, ps: ps2, es }))
}

/// `renameP impossible perm` for `perm = Perm n (reverse vars)`, as a
/// substitution from `gamma, k` (`k` of length `n`) to `gamma, tel` (`tel`
/// of length `m`): bound variable `vars[p]` becomes the `p`-th binder of
/// `tel` (index `m - 1 - p`), one not among the first `m` of `vars` a dummy,
/// and an outer variable `x >= n` becomes `x - n + m`.
fn rename_bvs(tc: &mut Tc<'_>, n: u32, vars: &[(ArgInfoId, u32)], m: u32) -> crate::syntax_internal::SubstId {
    let mut rho = crate::substitute::raise_s(&mut tc.st.terms, m);
    for j in (0..n).rev() {
        let u = match vars[..m as usize].iter().position(|(_, x)| *x == j) {
            Some(pos) => tc.st.terms.var(Tier::Scratch, m - 1 - pos as u32, &[]),
            None => tc.st.terms.dummy(Tier::Scratch, agda_utils::Symbol::from("rewriting.renameP"), &[]),
        };
        rho = crate::substitute::cons_s(&mut tc.st.terms, u, rho);
    }
    rho
}

/// `telePi (permuteContext perm k) (renameP impossible perm t)` with `perm =
/// Perm n (reverse vars)` (`NonLinMatch.hs:308-317`, `Telescope.hs:191`):
/// the type of the pattern variable's solution.  Upstream's `impossible`
/// fires when a type mentions a bound variable that is not in `vars`, or
/// one that comes later in `vars`; that refuses here.
fn permuted_pi(tc: &mut Tc<'_>, k: &Bound, vars: &[(ArgInfoId, u32)], t: Type) -> TCM<Type> {
    let n = k.len() as u32;
    let refuse = || {
        Err(TCErr::NotImplemented(
            "a non-linear higher-order rewrite rule variable whose type, or the type of one \
             of its bound variables, mentions a bound variable it is not applied to before \
             it (renameP impossible)",
        ))
    };
    let mut tel = crate::syntax_internal::Telescope::empty();
    for (p, (_, j)) in vars.iter().enumerate() {
        let e = k[(n - 1 - *j) as usize];
        let a0 = tc.st.terms.dom(e.dom).as_type();
        // `flattenTel`: the entry's type in the whole of `k`.
        let up = crate::substitute::raise_s(&mut tc.st.terms, *j + 1);
        let a = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, up, a0);
        for x in crate::free::free_var_list(&mut tc.st.terms, &a) {
            if x < n && !vars[..p].iter().any(|(_, y)| *y == x) {
                return refuse();
            }
        }
        let rho = rename_bvs(tc, n, vars, p as u32);
        let a = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
        let mut d = *tc.st.terms.dom(e.dom);
        d.value = a.term;
        d.sort = Some(a.sort);
        let dom = tc.st.terms.alloc_dom(Tier::Scratch, d);
        tel.entries.push(crate::syntax_internal::TeleEntry { name: e.name, dom });
    }
    for x in crate::free::free_var_list(&mut tc.st.terms, &t) {
        if x < n && !vars.iter().any(|(_, y)| *y == x) {
            return refuse();
        }
    }
    let rho = rename_bvs(tc, n, vars, vars.len() as u32);
    let t2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t);
    Ok(crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, t2))
}

/// `tellSub r i a v` with no bound variables.  `Some(fail)` is a mismatch.
fn tell_sub(
    tc: &mut Tc<'_>,
    sub: &mut rustc_hash::FxHashMap<u32, (bool, TermId)>,
    irr: bool,
    i: u32,
    t: Type,
    v: TermId,
) -> TCM<Option<Option<Blocker>>> {
    match sub.get(&i).copied() {
        None => {
            sub.insert(i, (irr, v));
        }
        Some((irr_old, v_old)) => {
            if irr {
            } else if irr_old {
                sub.insert(i, (irr, v));
            } else if let Some(fail) = equal(tc, t, v, v_old)? {
                return Ok(Some(fail));
            }
        }
    }
    Ok(None)
}

/// `equal a u v` (`NonLinMatch.hs:458`): `None` when equal, otherwise the
/// failure (`Some(blocker)` when blocked).
fn equal(tc: &mut Tc<'_>, a: Type, u: TermId, v: TermId) -> TCM<Option<Option<Blocker>>> {
    use crate::rules::lhs::unify::Pure;
    Ok(match crate::rules::lhs::unify::pure_block_or_equal_term(tc, a, u, v)? {
        Pure::Equal => None,
        Pure::Unequal => Some(None),
        Pure::Blocked(b) => Some(Some(b)),
        // A comparison that would have had to change the state: upstream's
        // `ePureConversion` makes that a pattern violation, i.e. blocked on
        // the meta it would have touched.  That meta is not recoverable from
        // the rolled-back state, so the answer is "blocked on any meta of
        // either side" (`Succeed/Issue6067`: reporting a plain mismatch made
        // the type look rigid and the clause failed where agda postpones).
        // Either way the rule does not fire.
        Pure::WouldBlock => {
            let mut ms = Vec::new();
            crate::meta_vars::all_metas_in(tc, u, &mut ms);
            crate::meta_vars::all_metas_in(tc, v, &mut ms);
            if ms.is_empty() {
                Some(None)
            } else {
                Some(Some(Blocker::any(ms.into_iter().map(Blocker::UnblockOnMeta))))
            }
        }
    })
}

/// The four answers of `checkAxFunOrCon` this port distinguishes.
enum HeadClass {
    Ok,
    ProjectionLike,
    TypeConstructor,
    Undecided,
}

/// `noMetas` of `instantiateFull (map simpleClause (funClauses def))` for a
/// function head (`Rewriting.hs:452`); `false` for any other definition.
/// The metas a pattern can hold are in its dot patterns and interval
/// endpoints; a clause body is a term.
fn head_has_metas(tc: &mut Tc<'_>, head: QNameId) -> TCM<bool> {
    use crate::syntax_internal::Pattern as P;
    let clauses: Vec<crate::syntax_internal::Clause> =
        match tc.st.def_id(head).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
            Some(Defn::Function(fd)) => fd.clauses.to_vec(),
            _ => return Ok(false),
        };
    let mut terms: Vec<TermId> = Vec::new();
    for cl in &clauses {
        let mut stack: Vec<&crate::syntax_internal::DeBruijnPattern> =
            cl.named_pats.iter().map(|a| &a.thing.thing).collect();
        while let Some(p) = stack.pop() {
            match p {
                P::DotP(_, u) => terms.push(*u),
                P::IApplyP(_, x, y, _) => terms.extend([*x, *y]),
                P::ConP(_, _, ps) | P::DefP(_, _, ps) => stack.extend(ps.iter().map(|a| &a.thing.thing)),
                P::VarP(..) | P::LitP(..) | P::ProjP(..) => {}
            }
        }
        terms.extend(cl.body);
    }
    for u in terms {
        let u = crate::meta_vars::instantiate_full::instantiate_full(tc, u)?;
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(tc, u, &mut ms);
        if !ms.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `isRight <$> nonLinMatch gamma (t, hd) ps es` for the confluence checker
/// (`Confluence.hs:405,493,596`): the substitution when `rew` matches `es`.
pub(crate) fn match_rule(
    tc: &mut Tc<'_>,
    rew: &RewriteRule,
    t: Type,
    es: &[Elim],
) -> TCM<Option<crate::syntax_internal::SubstId>> {
    Ok(match non_lin_match(tc, rew, t, es, &[])? {
        Matched::Yes(s) => Some(s),
        Matched::No(_) => None,
    })
}
