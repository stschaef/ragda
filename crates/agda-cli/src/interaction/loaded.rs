//! The goal commands, answered against the module a `Cmd_load` left behind.
//!
//! [`Loaded`] is the [`LoadedModule`] the interaction loader hands the
//! session when a load ends in goals (`crate::pipeline::Outcome::Goals`).  It
//! owns the type checker's state and the scope checker's resumable state,
//! which together are upstream's `TCState` after `cmd_load'`.
//!
//! # What is answered
//!
//! * `Cmd_metas AsIs` — [`agda_tc::interaction::goals::render_goals`].
//! * `Cmd_give` and `Cmd_refine` — `give_gen … Give`/`Refine`
//!   (`Interaction/InteractionTop.hs:1000`): parse the string at the hole's
//!   range (`parseExprIn`), scope-check it in the hole's scope, check it
//!   against the hole's type and assign it (`BasicOps.giveExpr`; for a
//!   refine, `BasicOps.refine`'s `tryRefine`, which retries with up to ten
//!   new `?` arguments appended), `redoChecks`, remove the hole, and answer
//!   `mkNewTxt literally ce`.
//!
//! # What refuses
//!
//! Most error paths: a parse error, a type error.  Upstream reports each as
//! an Agda error, and rendering those faithfully needs the error printer the
//! batch path does not have either; a refusal is "cannot say", never a
//! different message.  A failed command leaves the module exactly as it was,
//! as `handleCommand`'s state restore does.
//!
//! The scope errors of a typed-in expression are rendered when their message
//! is known to be upstream's ([`expr_scope_error`]): with the innermost
//! `when scope checking e` frame (`ScopeM::record_expr_frames`) and
//! `handleErr`'s highlighting ([`scope_error_failure`]).  The others refuse,
//! naming the error.

use agda_driver::interaction::interaction_top::{
    CommandFailure, GiveOutcome, GoalQuery, GoalTypeAux, LoadedModule, TopQuery,
};
use agda_driver::interaction::response::GiveResult;
use agda_syntax::abstract_syntax as a;
use agda_syntax::common::InteractionId;
use agda_syntax::position::Range;

use crate::pipeline::LoadedState;
use agda_tc::interaction::make_case::MakeCaseError;

/// See the module docs.
pub struct Loaded {
    pub state: LoadedState,
    /// What the load listed of `getAllWarnings`, for `Cmd_metas` (and the
    /// re-listing after a give) to list again: see [`LoadWarnings`].
    warnings: LoadWarnings,
    /// `updateMetaVarRange mId rng` (`MakeCase.hs:92`): the range a split
    /// that reached `parseVariables` set as the value of the meta's
    /// `miClosRange`, which `withInteractionId` locates the errors of the
    /// later commands on that hole at.  A meta not here keeps the range it
    /// was created with.
    clos_ranges: std::collections::HashMap<agda_syntax::common::MetaId, Range>,
    /// What `highlightExpr` needs of the load (`None`: the load logged no
    /// highlighting, and a give at a highlighting level refuses).
    give_hl: Option<GiveHlContext>,
    /// [`LoadedModule::set_give_highlighting`].
    give_hl_on: bool,
    /// The names of the defined functions a `BUILTIN` pragma binds, which
    /// upstream's scope checker `rebindName`s at the builtin's kind and this
    /// port's does not (see [`why_in_scope_doc`]).
    builtin_defs: Vec<agda_syntax::abstract_syntax::name::NameId>,
}

/// The part of the load's [`agda_tc::interaction::highlighting::HighlightLog`]
/// a give's `highlightExpr` reads: `currentTopLevelModule` and the module of
/// each file of the load (`rangeFileName`).
#[derive(Clone, Debug)]
pub struct GiveHlContext {
    top: agda_syntax::top_level_module_name::TopLevelModuleName<()>,
    file_modules: Vec<(agda_utils::AbsolutePath, agda_syntax::top_level_module_name::TopLevelModuleName<()>)>,
}

impl GiveHlContext {
    pub fn of_load(files: Option<crate::pipeline::LoadFiles>) -> Option<GiveHlContext> {
        let (top, file_modules) = files?;
        Some(GiveHlContext { top, file_modules })
    }
}

/// The warnings of the last load, as `Cmd_metas` lists them again.
///
/// `getWarningsAndNonFatalErrors` (`BasicOps.hs:873`) is `getAllWarnings
/// AllWarnings`: the unsolved warnings, computed from the live state
/// (`getAllUnsolvedWarnings`), together with `stTCWarnings`, the warnings
/// the load collected, which stay in the state for the commands that follow
/// (`cmd_load'` keeps them, `InteractionTop.hs:938-955`).  The load's own
/// listing is that same `Cmd_metas`, so its rendered blocks are kept here:
///
/// * `warnings`, the `———— Warnings ———` block: `stTCWarnings`' benign
///   warnings and the live `InteractionMetaBoundaries`, as the load
///   rendered them, which stand while that boundary warning is unchanged
///   (`boundaries`, as the load computed it) and no command has raised a
///   warning since (`warning_count`);
/// * `error_blocks`, `stTCWarnings`' error warnings, which take their places
///   among the live `[UnsolvedConstraints]` by `Ord TCWarning`.
///
/// When the boundary warning has changed (a give solved a boundary), the
/// block is rendered again with the live one (`rerender`), provided the
/// rendering gives back the load's own block for the load's warning.
/// Anything else refuses.
struct LoadWarnings {
    warnings: Vec<String>,
    /// The block a command's error lists the warnings in
    /// (`getAllWarningsOfTCErr`) as the load left them; `None`: not known.
    error_warnings: Option<Vec<String>>,
    rerender: Option<Rerender>,
    error_blocks: Vec<(Range, String)>,
    /// `getAllUnsolvedWarnings`' `InteractionMetaBoundaries` when the load
    /// ended, or why it could not be computed.
    boundaries: Result<Option<(Range, String)>, String>,
    /// `TCState::warning_count` when the load ended.
    warning_count: u32,
}

/// `getAllUnsolvedWarnings`' `InteractionMetaBoundaries` of `st`
/// ([`agda_tc::interaction::goals::interaction_meta_boundaries`]), or why
/// it is not computed.
fn meta_boundaries(st: &mut agda_tc::monad::state::TCState) -> Result<Option<(Range, String)>, String> {
    if st.live_constraints().next().is_none() {
        return Ok(None);
    }
    match agda_tc::interaction::goals::interaction_meta_boundaries(st) {
        Ok(b) => Ok(b),
        Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(format!(
            "listing the boundary warnings needs {why}, which is not implemented"
        )),
        Err(e) => Err(format!("listing the boundary warnings failed: {e:?}")),
    }
}

/// [`crate::pipeline::LoadedGoals::rerender_warnings`].
pub type Rerender = std::rc::Rc<dyn Fn(Option<(Range, String)>) -> (Vec<String>, Option<Vec<String>>)>;

impl Loaded {
    /// The loaded module, with the warnings blocks its load listed:
    /// `warnings`, the `———— Warnings ———` block, and `error_blocks`, the
    /// error warnings of its `———— Error ———` block other than the
    /// `[UnsolvedConstraints]` (see [`LoadWarnings`]).
    pub fn new(
        mut state: LoadedState,
        warnings: Vec<String>,
        error_blocks: Vec<(Range, String)>,
        rerender: Option<Rerender>,
        give_hl: Option<GiveHlContext>,
    ) -> Loaded {
        // `nameAspects`' definition sites, for the info buffers.
        if state.print.def_site_files.is_none() {
            state.print.def_site_files =
                give_hl.as_ref().map(|c| std::rc::Rc::new(c.file_modules.clone()));
        }
        let builtin_defs = builtin_defs(&mut state.st);
        let boundaries = meta_boundaries(&mut state.st);
        // The rendering is believed only if it reproduces the load's block.
        let (rerender, error_warnings) = match (rerender, &boundaries) {
            (Some(f), Ok(b)) => {
                let (listed, in_error) = f(b.clone());
                if listed == warnings {
                    (Some(f), in_error)
                } else {
                    (None, None)
                }
            }
            (Some(_), Err(_)) => (None, None),
            // A load with no goals (`crate::interaction`'s `Checked`):
            // there are no error warnings and no unsolved ones, so the error
            // lists what the load listed.
            (None, _) if error_blocks.is_empty() => (None, Some(warnings.clone())),
            (None, _) => (None, None),
        };
        let warnings = LoadWarnings {
            warnings,
            error_warnings,
            rerender,
            error_blocks,
            boundaries,
            warning_count: state.st.warning_count(),
        };
        Loaded {
            state,
            warnings,
            clos_ranges: std::collections::HashMap::new(),
            give_hl,
            give_hl_on: false,
            builtin_defs,
        }
    }
}

/// [`Loaded::builtin_defs`]: the names the `BUILTIN` pragmas bound to a
/// definition.
fn builtin_defs(st: &mut agda_tc::monad::state::TCState) -> Vec<agda_syntax::abstract_syntax::name::NameId> {
    let ts: Vec<agda_tc::syntax_internal::TermId> = st
        .builtins()
        .all_bindings()
        .filter_map(|b| match b {
            agda_tc::monad::builtin::Builtin::Builtin(t) => Some(t.get()),
            _ => None,
        })
        .collect();
    let mut bound = Vec::new();
    for t in ts {
        if let agda_tc::syntax_internal::Term::Def(q, _) = st.terms.view(t) {
            bound.push(st.terms.qname(q).name.id);
        }
    }
    bound
}

/// `explainWhyInScope (WhyInScopeData y _ v xs ms)` (`Errors.hs:2181`), for
/// a `y` that is in scope (`v`, `xs` or `ms` not empty).
fn why_in_scope_doc(
    ys: &str,
    v: Option<&agda_syntax::scope::base::LocalVar>,
    xs: &[agda_syntax::abstract_syntax::name::AbstractName],
    ms: &[agda_syntax::abstract_syntax::name::AbstractModule],
    builtin_defs: &[agda_syntax::abstract_syntax::name::NameId],
) -> Result<agda_syntax::common::pretty::Doc, String> {
    use agda_syntax::abstract_syntax::name::{AbstractModule, AbstractName, KindOfName, WhyInScope};
    use agda_syntax::common::pretty::{nest, sep, text, vcat, Doc};
    // Upstream's `BUILTIN` pragma `rebindName`s a defined name at the
    // builtin's kind when that is `PrimName` or `AxiomName` (pr #4574,
    // `ConcreteToAbstract.hs:3183`), which this port's scope checker
    // does not, so a function a `BUILTIN` binds (`_+_`, NATPLUS) would
    // be called a "defined name" where agda says "primitive function".
    if xs.iter().any(|a| {
        matches!(a.kind, KindOfName::FunName | KindOfName::OtherDefName) && builtin_defs.contains(&a.name.name.id)
    }) {
        return Err("a name a BUILTIN pragma binds (the scope checker's \
             rebindName at the builtin's kind is not ported)"
            .to_owned());
    }
    // `prettyTCM r` of a range.
    // `instance Pretty (Interval' a)`: the `colon` and each `dot` are
    // `symbol`s (`Agda.Syntax.Common.Pretty`), which the info buffer
    // highlights; the file, the numbers and the `-` are plain.
    let range = |r: &agda_syntax::position::Range| -> Result<Doc, String> {
        use agda_syntax::common::pretty::{colon, dot};
        let sr = crate::report::src_range(r).ok_or_else(|| "a name whose binding site has no range".to_owned())?;
        let lc = |l: u32, c: u32| text(l.to_string()).beside(dot()).beside(text(c.to_string()));
        let start = lc(sr.start.line, sr.start.col);
        let iv = if sr.start == sr.end {
            start
        } else if sr.start.line == sr.end.line {
            start.beside(text("-")).beside(text(sr.end.col.to_string()))
        } else {
            start.beside(text("-")).beside(lc(sr.end.line, sr.end.col))
        };
        Ok(text(sr.file).beside(colon()).beside(iv))
    };
    let p_kind = |k: KindOfName| match k {
        KindOfName::ConName => "constructor",
        KindOfName::CoConName => "coinductive constructor",
        KindOfName::FldName => "record field",
        KindOfName::PatternSynName => "pattern synonym",
        KindOfName::GeneralizeName => "generalizable variable",
        KindOfName::DisallowedGeneralizeName => "generalizable variable from let open",
        KindOfName::MacroName => "macro name",
        KindOfName::QuotableName => "quotable name",
        KindOfName::DataName => "data type",
        KindOfName::RecName => "record type",
        KindOfName::AxiomName => "postulate",
        KindOfName::PrimName => "primitive function",
        KindOfName::FunName | KindOfName::OtherDefName => "defined name",
    };
    // `pWhy r w`, iteratively: each step is a line above the rest.
    let p_why = |r: &agda_syntax::position::Range, w: &WhyInScope| -> Result<Doc, String> {
        let mut lines: Vec<Doc> = Vec::new();
        let mut cur = w;
        loop {
            match cur {
                WhyInScope::Defined => {
                    lines.push(text("- its definition at").beside_sp(range(r)?));
                    break;
                }
                // `pWhy r (Opened (C.QName x) w) | isNoName x = pWhy r w`.
                WhyInScope::Opened(agda_syntax::concrete::name::QName::QName(x), w)
                    if agda_syntax::concrete::name::IsNoName::is_no_name(x) =>
                {
                    cur = w;
                }
                WhyInScope::Opened(m, w) | WhyInScope::Applied(m, w) => {
                    let what = if matches!(cur, WhyInScope::Opened(..)) {
                        "- the opening of"
                    } else {
                        "- the application of"
                    };
                    let mr = agda_syntax::position::HasRange::range(m);
                    lines.push(
                        text(what)
                            .beside_sp(text(m.to_string()))
                            .beside_sp(text("at"))
                            .beside_sp(range(&mr)?),
                    );
                    cur = w;
                }
            }
        }
        // `a $$ b $$ …`.
        let mut it = lines.into_iter().rev();
        let mut d = it.next().unwrap_or_else(agda_syntax::common::pretty::empty);
        for l in it {
            d = l.above(d);
        }
        Ok(d)
    };
    let p_name = |a: &AbstractName| -> Result<Doc, String> {
        let head = sep([
            text("* a").beside_sp(text(p_kind(a.kind))).beside_sp(text(a.name.to_string())),
            nest(2, text("brought into scope by")),
        ]);
        Ok(head.above(nest(2, p_why(&a.name.name.binding_site, &a.lineage)?)))
    };
    let p_mod = |a: &AbstractModule| -> Result<Doc, String> {
        let head = sep([
            text("* a module").beside_sp(text(a.name.to_string())),
            nest(2, text("brought into scope by")),
        ]);
        let r = agda_syntax::position::HasRange::range(&a.name);
        Ok(head.above(nest(2, p_why(&r, &a.lineage)?)))
    };
    let names = |vs: &[AbstractName]| -> Result<Doc, String> {
        Ok(vcat(vs.iter().map(p_name).collect::<Result<Vec<_>, _>>()?))
    };
    let variable = match v {
        None => names(xs)?,
        Some(x) => {
            let as_var = text("* a variable bound at").beside_sp(range(&x.var.binding_site)?);
            if xs.is_empty() {
                as_var
            } else {
                let shadowing = if x.shadowed_by.is_empty() { "shadowing" } else { "in conflict with" };
                vcat([sep([as_var, nest(2, text(shadowing))]), nest(2, names(xs)?)])
            }
        }
    };
    let modules = vcat(ms.iter().map(p_mod).collect::<Result<Vec<_>, _>>()?);
    Ok(vcat([text(format!("{ys} is in scope as")), nest(2, vcat([variable, modules]))]))
}

/// The answer of `moduleContents`, or its `ShouldBeRecordType` error
/// (`Errors.hs:287`) at `location` (`None`: no range), under the
/// `ModuleContents` call (`Pretty/Call.hs:217`).
fn module_contents_result(
    r: agda_tc::monad::base::TCM<agda_tc::interaction::module_contents::Contents>,
    location: Option<String>,
) -> Result<String, CommandFailure> {
    use agda_tc::interaction::module_contents::Contents;
    match r {
        Ok(Contents::Shown(doc)) => Ok(agda_syntax::common::pretty::render(&doc)),
        Ok(Contents::ShouldBeRecordType(t)) => {
            // `fsep $ pwords "Expected non-abstract record type, found " ++
            // [prettyTCM t]`.
            let body = agda_syntax::common::pretty::render(&agda_syntax::common::pretty::fsep(
                "Expected non-abstract record type, found"
                    .split(' ')
                    .map(agda_syntax::common::pretty::text)
                    .chain(std::iter::once(t))
                    .collect::<Vec<_>>(),
            ));
            let loc = match location {
                Some(l) => crate::report::Location::File(l),
                None => crate::report::Location::Absent,
            };
            let d = crate::report::Diagnostic::new(loc, "ShouldBeRecordType", body)
                .with_context(Some("when retrieving the contents of a module".to_owned()));
            let message = d.to_string();
            let jump_to = crate::interaction::jump_target(&message);
            Err(CommandFailure::Error { message, jump_to, highlighting: None })
        }
        Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
        Err(e) => Err(refuse(format!(
            "a module-contents query the type checker rejects (the error, {}, is not rendered)",
            format!("{e:?}").chars().take(120).collect::<String>()
        ))),
    }
}

fn refuse(why: impl Into<String>) -> CommandFailure {
    CommandFailure::Unimplemented(why.into())
}

/// A command whose expression's scope check raised warnings: upstream prints
/// each one's `highlightWarning` as it is raised and, for a give, lists it
/// with the goals; neither is rendered here.
fn warned_refusal(what: &str, ws: &[agda_syntax::scope::monad::ScopeWarning]) -> CommandFailure {
    let mut names: Vec<&str> = ws.iter().map(|w| crate::warnings::named(w).name).collect();
    names.dedup();
    refuse(format!(
        "{what} an expression whose scope check raised a warning ({}; its highlighting and listing are not rendered)",
        names.join(", ")
    ))
}

/// A range as the header of an error prints it: `FILE:RANGE`, or, for an
/// expression parsed with no file (`parseExpr noRange`), the bare interval.
fn error_location(r: &Range) -> Option<String> {
    if let Some(sr) = crate::report::src_range(r) {
        return Some(sr.to_string());
    }
    let ivs = r.intervals();
    let (a, b) = (ivs.first()?, ivs.last()?);
    let sr = crate::report::SrcRange {
        file: String::new(),
        start: crate::report::LineCol::new(a.start.line, a.start.col),
        end: crate::report::LineCol::new(b.end.line, b.end.col),
    };
    Some(sr.to_string().trim_start_matches(':').to_owned())
}

/// The scope errors whose rendering here is upstream's, body and range:
/// each checked against `agda` 2.9.0 on expressions typed into holes and at
/// the top level.  `NotInScope` is handled on its own (its body is
/// `prettyNotInScopeNames`, computed from the scope).
fn expr_scope_error_rendered(e: &agda_syntax::scope::monad::ScopeError) -> bool {
    use agda_syntax::concrete::operators::OperatorError as OE;
    use agda_syntax::scope::monad::ScopeError as SE;
    match e {
        // The body is `render_no_parse_for_application`'s, when it has one.
        SE::OperatorError(_, err, Some(_)) => matches!(**err, OE::NoParseForApplication(..)),
        SE::InvalidDottedExpression(_) => true,
        // `fwords err` (`Errors.hs:271`).
        SE::DoNotationError(..) => true,
        // `"Syntax error: " ++ s`.
        SE::SyntaxError(..) => true,
        _ => false,
    }
}

/// `concreteToAbstract scope e` failed with `e`, inside an interaction
/// command: the error as `handleErr` prints it, and its range, or why it
/// is not rendered.
///
/// The trail is `when scope checking x` for the innermost `ScopeCheckExpr
/// x` frame the error came up through (`toAbstract`'s `traceCall` at every
/// expression node, `ConcreteToAbstract.hs:771/783/870`), which the scope
/// checker recorded with [`ScopeM::record_expr_frames`]; an error whose
/// innermost frame is not an expression's is not rendered.
///
/// [`ScopeM::record_expr_frames`]: agda_syntax::scope::monad::ScopeM::record_expr_frames
fn expr_scope_error(
    sm: &agda_syntax::scope::monad::ScopeM<'_>,
    e: agda_syntax::scope::monad::ScopeError,
    builtin_defs: &[agda_syntax::abstract_syntax::name::NameId],
) -> Result<(String, Range), String> {
    use agda_syntax::concrete::Expr as CE;
    use agda_syntax::scope::monad::ScopeError as SE;
    let name = crate::pipeline::scope_error_name(&e);
    let Some((_, frame, frame_range)) = sm.expr_error_frame.as_ref().filter(|(e0, _, _)| *e0 == e) else {
        return Err(format!("{name}, raised outside an expression's frame (its call trail is not known)"));
    };
    let call = agda_syntax::scope::monad::ScopeCall::Expr(frame.clone()).to_string();
    let (range, body) = match &e {
        // `NotInScope` is raised by `toAbstractIdent` under the identifier's
        // own frame, at its range.
        SE::NotInScope(q, _) => {
            let is_frame = match &**frame {
                CE::Ident(x) | CE::KnownIdent(_, x) => **x == *q,
                _ => false,
            };
            if !is_frame {
                return Err(format!("{name}, raised for a name that is not the expression being checked"));
            }
            // The body as rendered at the raise point, in the scope the
            // error was thrown in (a lambda's variables included).
            let body = match &e {
                SE::NotInScope(_, Some(b)) => b.to_string(),
                _ => agda_syntax::scope::monad::not_in_scope_message(sm, q),
            };
            (frame_range.clone(), body)
        }
        // `notAnExpression e` (`ConcreteToAbstract.hs:127`), raised by
        // `toAbstract e` itself, under `e`'s own frame: `fsep $ pretty e :
        // pwords "is not a valid expression."` (`Errors.hs:1037`).
        SE::NotAnExpression(r) => {
            if *r != agda_syntax::position::HasRange::range(&**frame) {
                return Err(format!("{name}, raised for an expression that is not the one being checked"));
            }
            use agda_syntax::common::pretty::{fsep, pwords, render, Pretty};
            let mut ds = vec![(**frame).pretty()];
            ds.extend(pwords("is not a valid expression."));
            (r.clone(), render(&fsep(ds)))
        }
        // `Errors.hs:943`:
        //
        // ```haskell
        // AmbiguousName x reason -> vcat
        //   [ fsep $ pwords "Ambiguous name" ++ [pretty x <> "."] ++
        //            pwords "It could refer to any one of"
        //   , nest 2 $ vcat $ fmap nameWithBinding $ ambiguousNamesInReason reason
        //   , explainWhyInScope $ whyInScopeDataFromAmbiguousNameReason x reason
        //   ]
        // ```
        //
        // in the scope the error was thrown in; raised resolving the
        // identifier, under its own frame.  Only two declared names
        // (`AmbiguousDeclName`): a local variable's printed name is not
        // rendered.
        SE::AmbiguousName(x, reason) => {
            use agda_syntax::common::pretty::{fsep, hang, nest, pwords, render, text, vcat};
            use agda_syntax::scope::base::AmbiguousNameReason as R;
            let is_frame = match &**frame {
                CE::Ident(y) | CE::KnownIdent(_, y) => **y == *x,
                _ => false,
            };
            if !is_frame {
                return Err(format!("{name}, raised for a name that is not the expression being checked"));
            }
            let R::AmbiguousDeclName(ys) = &**reason else {
                return Err(format!("{name} of a local variable (its printed name is not rendered)"));
            };
            let ys: Vec<agda_syntax::abstract_syntax::name::AbstractName> = ys.iter().cloned().collect();
            // `nameWithBinding q = (prettyTCM q <+> "bound at") <?> prettyTCM
            // (nameBindingSite q)`, `prettyTCM q` its concrete name in scope
            // (`lookupQName AmbiguousConProjs`).
            let mut cands = Vec::new();
            for a in &ys {
                let Some(c) = concrete_qname_in(&sm.scope, &a.name) else {
                    return Err(format!("{name} of a name with no concrete name in scope"));
                };
                let Some(site) = crate::report::src_range(&a.name.name.binding_site) else {
                    return Err(format!("{name} of a name whose binding site has no range"));
                };
                cands.push(hang(text(format!("{c} bound at")), 2, text(site.to_string())));
            }
            let mut head = pwords("Ambiguous name");
            head.push(text(format!("{x}.")));
            head.extend(pwords("It could refer to any one of"));
            let why = why_in_scope_doc(&x.to_string(), None, &ys, &[], builtin_defs)
                .map_err(|why| format!("{name} ({why})"))?;
            (frame_range.clone(), render(&vcat([fsep(head), nest(2, vcat(cands)), why])))
        }
        // `fsep $ pwords "No module" ++ [pretty x] ++ pwords ("in scope" ++
        // hint)` (`Errors.hs:918-941`), the hint empty unless `x` resolves
        // to a data or record type (`tryResolveName`), which is not
        // rendered: refused whenever such a type of that name is in scope.
        SE::NoSuchModule(x, _) => {
            use agda_syntax::abstract_syntax::name::{AbstractName, KindOfName};
            let types = sm
                .scope
                .scope_lookup::<AbstractName>(x)
                .into_iter()
                .any(|a| matches!(a.kind, KindOfName::DataName | KindOfName::RecName));
            if types {
                return Err(format!("{name} of a data or record type's name (the hint is not rendered)"));
            }
            use agda_syntax::common::pretty::{fsep, pwords, render, text};
            let mut ds = pwords("No module");
            ds.push(text(x.to_string()));
            ds.extend(pwords("in scope"));
            (e.range(), render(&fsep(ds)))
        }
        e if expr_scope_error_rendered(e) => (e.range(), e.to_string()),
        _ => return Err(format!("{name} (its message is not rendered)")),
    };
    if body.is_empty() {
        return Err(format!("{name} (its message is not rendered)"));
    }
    let Some(loc) = error_location(&range) else {
        return Err(format!("{name}, at no range"));
    };
    let d = crate::report::Diagnostic::new(crate::report::Location::File(loc), name, body).with_context(Some(call));
    Ok((d.to_string(), range))
}

/// `lookupQName AmbiguousConProjs q` (`AbstractToConcrete.hs`) in `scope`:
/// the first of `q`'s concrete names in scope that a local variable does not
/// shadow, or `None` when it has none (upstream then prints the name as it
/// stands, which is not rendered here).
fn concrete_qname_in(
    scope: &agda_syntax::scope::base::ScopeInfo,
    q: &agda_syntax::abstract_syntax::name::QName,
) -> Option<agda_syntax::concrete::name::QName> {
    use agda_syntax::concrete::name::QName as CQ;
    let ys = scope.inverse_scope_lookup_name_(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, q);
    for qy in ys {
        match &qy {
            CQ::Qual(..) => return Some(qy),
            CQ::QName(y) => {
                if scope.locals.iter().any(|(c, lv)| c == y && lv.var.id != q.name.id) {
                    continue;
                }
                return Some(qy);
            }
        }
    }
    None
}

/// `handleErr` of an error raised in `st` (a scope error [`expr_scope_error`]
/// rendered, or an interaction error at a hole): the message,
/// the jump to its range and `errorHighlighting e <> unsolved`, the unsolved
/// metas and constraints of `st` with the meta `solved` no longer an
/// interaction meta (`give_gen`'s `removeInteractionPoint`).
fn scope_error_failure(
    st: &agda_tc::monad::state::TCState,
    message: String,
    range: &Range,
    solved: Option<agda_syntax::common::MetaId>,
) -> CommandFailure {
    let unsolved = match agda_tc::interaction::highlighting::compute_unsolved_info_solving(st, solved) {
        Ok(u) => u,
        Err(why) => return refuse(why),
    };
    let mut items = agda_tc::interaction::highlighting::error_highlighting(range, &message);
    items.extend(unsolved);
    let jump_to = crate::interaction::jump_target(&message);
    CommandFailure::Error {
        message,
        jump_to,
        highlighting: Some(items),
    }
}

/// `handleErr` of the type error `err` a give's check failed with, or a
/// refusal when its body is not one the printer renders.
///
/// `handleCommand`'s `catchErr` is `catchError_`, which keeps the state the
/// command failed in, and `B.give_` catches nothing but a `PatternErr`
/// (`BasicOps.hs:200`): `handleErr` computes its highlighting in the state
/// the give's check was thrown in.  `unsolved` is that highlighting
/// (`computeUnsolvedInfo` after `give_gen`'s `removeInteractionPoint ii`),
/// computed by the caller before it rolled the failed check back.
///
/// The body is `prettyError`'s (`TypeChecking/Errors.hs`), rendered by
/// checking the give again from the restored state, with the printing
/// material recorded (`agda_tc::error_pretty::render_in_place`, as for a
/// failed declaration of a load): `attempt` is the give's own check, and
/// `first` the meta and problem counts the first check failed with.  The
/// header's range is the error's `envRange`, which the call stack the body
/// was rendered from gives (the innermost call with a range); a body
/// rendered without one is refused.
fn give_error_failure<T>(
    st: &mut agda_tc::monad::state::TCState,
    err: &agda_tc::monad::base::TCErr,
    first: (usize, u32),
    opts: agda_tc::interaction::reify::PrintOptions,
    unsolved: Result<Vec<(Range, agda_syntax::common::aspect::Aspects)>, String>,
    attempt: impl Fn(&mut agda_tc::monad::base::Tc<'_>) -> agda_tc::monad::base::TCM<T>,
) -> CommandFailure {
    let agda_tc::monad::base::TCErr::TypeError(d) = err else {
        return refuse("a give whose check stopped on something other than a type error");
    };
    let name = agda_tc::error_names::type_error_name(&d.kind).unwrap_or("?");
    let unrendered = || {
        refuse(format!(
            "a give that fails with [{name}] (the type checker rejects it, and the error's body is not rendered)"
        ))
    };
    if !crate::pipeline::RENDERED_ERRORS.contains(&name) {
        return unrendered();
    }
    let unsolved = match unsolved {
        Ok(u) => u,
        Err(why) => return refuse(why),
    };
    // The load's own error printing (`PrintSites::error_print_opts`) is off
    // once the load is done; it is switched on for this one check.
    let saved = st.printing.error_print_opts.replace(opts);
    st.printing.error_body = None;
    {
        let mut tc = agda_tc::monad::base::Tc::new(st);
        if agda_tc::error_pretty::renders_in_place(&tc, err, false) {
            agda_tc::error_pretty::render_in_place(&mut tc, err, false, first, &attempt);
        }
    }
    st.printing.error_print_opts = saved;
    let body = match st.printing.error_body.take() {
        Some(b) if b.is_for(d) => b.body,
        _ => None,
    };
    let Some((body, Some(range))) = body else {
        return unrendered();
    };
    let Some(loc) = error_location(&range) else {
        return unrendered();
    };
    let message = crate::report::Diagnostic::new(crate::report::Location::File(loc), name, body).to_string();
    let mut items = agda_tc::interaction::highlighting::error_highlighting(&range, &message);
    items.extend(unsolved);
    // `Resp_JumpToError f (posPos p)` of the range's start: the position the
    // given expression was parsed at, counted from the range the command
    // was issued with, not re-read from the file.
    let jump_to = crate::interaction::jump_target(&message)
        .map(|(f, p)| (f, range.start().map_or(p, |s| s.pos)));
    CommandFailure::Error { message, jump_to, highlighting: Some(items) }
}

/// Keep the scope checker's interaction-point registry as long as the type
/// checker's: a point registered while printing (`ePrintMetasBare`) has no
/// range, and a later `?` in a given expression must not reuse its id.
fn sync_scope_points(s: &mut LoadedState) {
    let n = s.st.interaction_point_count();
    if let Some(sc) = s.scope.as_mut() {
        while sc.interaction_points.len() < n {
            sc.interaction_points
                .push(agda_syntax::scope::monad::ScopeInteractionPoint { range: Range::None });
        }
    }
}

/// An expression typed into a hole, parsed and scope-checked there.
/// A string parsed at a hole, not yet scope-checked.
struct ConcreteHole {
    tii: agda_tc::monad::state::InteractionId,
    mi: agda_syntax::common::MetaId,
    rng: Range,
    set_range: bool,
    ce: agda_syntax::concrete::Expr,
}

struct HoleExpr {
    tii: agda_tc::monad::state::InteractionId,
    mi: agda_syntax::common::MetaId,
    /// The range after `syncInteractionRange`.
    rng: Range,
    /// Whether the command was given a range of its own, which replaces the
    /// hole's once the command succeeds.
    set_range: bool,
    ae: a::Expr,
    scope: std::rc::Rc<agda_syntax::scope::base::ScopeInfo>,
    /// The scope checker's state after the expression.
    resume: agda_syntax::scope::monad::ScopeResume,
    /// How many interaction points there were before it.
    points_before: usize,
}

fn tc_rewrite(n: agda_driver::interaction::base::Rewrite) -> agda_tc::interaction::goals::Rewrite {
    use agda_driver::interaction::base::Rewrite as D;
    use agda_tc::interaction::goals::Rewrite as T;
    match n {
        D::AsIs => T::AsIs,
        D::Instantiated => T::Instantiated,
        D::HeadNormal => T::HeadNormal,
        D::Simplified => T::Simplified,
        D::Normalised => T::Normalised,
    }
}

fn tc_compute_mode(
    c: agda_driver::interaction::base::ComputeMode,
) -> agda_tc::interaction::top::ComputeMode {
    use agda_driver::interaction::base::ComputeMode as D;
    use agda_tc::interaction::top::ComputeMode as T;
    match c {
        D::DefaultCompute => T::DefaultCompute,
        D::HeadCompute => T::HeadCompute,
        D::IgnoreAbstract => T::IgnoreAbstract,
        D::UseShowInstance => T::UseShowInstance,
    }
}

/// `data GiveRefine = Give | Refine | Intro | ElaborateGive Rewrite`, the
/// four of them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GiveRefine {
    Give,
    Refine,
    Intro,
    ElaborateGive(agda_tc::interaction::goals::Rewrite),
    /// `B.give force ii e` as `Cmd_autoOne`/`Cmd_autoAll` call it: `giveExpr`
    /// and `removeInteractionPoint`, without `give_gen`'s `redoChecks`.
    AutoGive,
}

impl LoadedModule for Loaded {
    fn pragma_status(&self) -> Option<(bool, bool)> {
        Some((self.state.opts.show_implicit, self.state.opts.show_irrelevant))
    }

    fn set_print_flags(&mut self, show_implicit: bool, show_irrelevant: bool) {
        self.state.opts.show_implicit = show_implicit;
        self.state.opts.show_irrelevant = show_irrelevant;
    }

    fn module_files(
        &self,
    ) -> Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, agda_utils::AbsolutePath)> {
        match &self.give_hl {
            Some(c) => c.file_modules.iter().map(|(p, m)| (m.clone(), *p)).collect(),
            None => Vec::new(),
        }
    }

    fn set_give_highlighting(&mut self, on: bool) -> bool {
        self.give_hl_on = on;
        !on || self.give_hl.is_some()
    }

    fn metas(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
    ) -> Result<(Vec<agda_syntax::common::pretty::AnnText>, Vec<String>, Vec<String>), CommandFailure> {
        // `getWarningsAndNonFatalErrors` (see [`LoadWarnings`]):
        // `stTCWarnings` is what the load collected unless a command has
        // raised a warning since.
        if self.state.st.warning_count() != self.warnings.warning_count {
            return Err(refuse(
                "listing the goals after a command raised a warning (stTCWarnings is not \
                 re-rendered)",
            ));
        }
        let s = &mut self.state;
        let goals = match agda_tc::interaction::goals::render_goals_with(&mut s.st, tc_rewrite(norm), s.opts, &mut s.print) {
            Ok(g) => {
                let mut out = g.visible;
                out.extend(g.hidden);
                out
            }
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
                return Err(refuse(format!("printing the goals needs {why}, which is not implemented")))
            }
            Err(e) => return Err(refuse(format!("printing the goals failed: {e:?}"))),
        };
        // `getAllWarnings`' `InteractionMetaBoundaries`, live: the load's
        // `———— Warnings ———` block holds it as the load computed it, and
        // stands only while it is the same.
        let boundaries = meta_boundaries(&mut s.st).map_err(refuse)?;
        let warnings = match (&self.warnings.boundaries, &self.warnings.rerender) {
            (Ok(b), _) if *b == boundaries => self.warnings.warnings.clone(),
            (Ok(_), Some(f)) => f(boundaries).0,
            (Ok(_), None) => {
                return Err(refuse(
                    "listing the goals after the InteractionMetaBoundaries warning changed (the \
                     load's warnings block is not rendered again)",
                ))
            }
            (Err(why), _) => return Err(refuse(why.clone())),
        };
        // `getAllWarnings`' `UnsolvedConstraints`, computed from the live
        // constraints as `getAllUnsolvedWarnings` does (`Pretty/Warning.hs:983`),
        // as the load's goal buffer printed them (`pipeline::render_goals`),
        // among the load's error warnings by `Ord TCWarning` (by range, then
        // by the rendered text), as `pipeline::benign_warnings` placed them.
        let unsolved =
            match agda_tc::interaction::goals::render_unsolved_constraints(&mut s.st, s.opts, &mut s.print) {
                Ok(e) => e,
                Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
                    return Err(refuse(format!(
                        "printing the unsolved constraints needs {why}, which is not implemented"
                    )))
                }
                Err(e) => return Err(refuse(format!("printing the unsolved constraints failed: {e:?}"))),
            };
        let errors = if self.warnings.error_blocks.is_empty() {
            unsolved.into_iter().map(|(_, s)| s).collect()
        } else {
            let mut blocks = self.warnings.error_blocks.clone();
            blocks.extend(unsolved);
            blocks.sort();
            blocks.dedup();
            blocks.into_iter().map(|(_, b)| b).collect()
        };
        Ok((goals, warnings, errors))
    }

    fn error_warnings(&mut self) -> Result<Vec<String>, String> {
        // As [`Loaded::metas`]: `stTCWarnings` as the load left it, and the
        // live `InteractionMetaBoundaries`.
        if self.state.st.warning_count() != self.warnings.warning_count {
            return Err("an error after a command raised a warning (stTCWarnings is not re-rendered)".to_owned());
        }
        let not_known = || "the warnings an error lists after this load (getAllWarningsOfTCErr) are not rendered".to_owned();
        let boundaries = meta_boundaries(&mut self.state.st)?;
        match (&self.warnings.boundaries, &self.warnings.rerender) {
            (Ok(b), _) if *b == boundaries => self.warnings.error_warnings.clone().ok_or_else(not_known),
            (Ok(_), Some(f)) => f(boundaries).1.ok_or_else(not_known),
            (Ok(_), None) => Err("an error after the InteractionMetaBoundaries warning changed (the load's \
                                  warnings block is not rendered again)"
                .to_owned()),
            (Err(why), _) => Err(why.clone()),
        }
    }

    fn json_goals(&mut self) -> Result<Vec<(InteractionId, String)>, String> {
        let s = &mut self.state;
        let g = agda_tc::interaction::goals::render_goals(&mut s.st, s.opts, &mut s.print)
            .map_err(|e| format!("printing the goals failed: {e:?}"))?;
        if !g.hidden.is_empty() {
            return Err("encoding a hidden goal (NamedMeta) as JSON is not ported".into());
        }
        g.visible_types
            .into_iter()
            .map(|(ii, ty)| match ty {
                Some(t) => Ok((InteractionId(ii as _), t)),
                None => Err("encoding a JustSort goal as JSON is not ported".into()),
            })
            .collect()
    }

    fn interaction_point_range(&self, ii: InteractionId) -> Option<Range> {
        let st = &self.state.st;
        let (_, ip) = st
            .interaction_points()
            .find(|(i, _)| i.0 as i64 == ii.0 as i64)?;
        if ip.range.is_unknown() {
            return None;
        }
        Some(st.side.range(ip.range).clone())
    }

    fn solve(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        only: Option<InteractionId>,
    ) -> Result<Vec<(InteractionId, agda_syntax::concrete::Expr)>, CommandFailure> {
        let s = &mut self.state;
        // Nothing is kept but the printer's names and the interaction points
        // `ePrintMetasBare` registered for the solutions' metas
        // (`solveInstantiatedGoals`, `InteractionTop.hs:869`, keeps its
        // state; reification changes nothing else).
        let before = s.st.interaction_point_count();
        let mark = s.st.undo_mark();
        let r = agda_tc::interaction::goals::solved_interaction_points(
            &mut s.st,
            tc_rewrite(norm),
            only,
            s.opts,
            &mut s.print,
        );
        let registered: Vec<(agda_tc::monad::state::InteractionId, Option<agda_syntax::common::MetaId>)> = s
            .st
            .interaction_points()
            .skip(before)
            .map(|(ii, ip)| (ii, ip.meta))
            .collect();
        s.st.rollback(mark);
        if r.is_ok() {
            for (ii, m) in registered {
                if let Some(m) = m {
                    s.st.connect_interaction_point(ii, m);
                }
            }
            sync_scope_points(s);
        } else {
            s.st.truncate_interaction_points(before);
        }
        match r {
            Ok(out) => Ok(out),
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
                Err(refuse(format!("solving the goals needs {why}, which is not implemented")))
            }
            Err(e) => Err(refuse(format!("solving the goals failed: {e:?}"))),
        }
    }

    fn constraints(&mut self, norm: agda_driver::interaction::base::Rewrite) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        let s = &mut self.state;
        // `lift (B.getConstraints norm)`: nothing is kept but the printer's
        // names.
        let mark = s.st.undo_mark();
        let r = agda_tc::interaction::goals::constraints_doc(&mut s.st, tc_rewrite(norm), s.opts, &mut s.print);
        s.st.rollback(mark);
        match r {
            // `format "*Constraints*" doc`: the document, regions and all.
            Ok(doc) => Ok(agda_syntax::common::pretty::AnnText::of_doc(&doc)),
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!("listing the constraints failed: {e:?}"))),
        }
    }

    fn elaborate_give(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure> {
        self.give_gen(ii, rng, s, false, GiveRefine::ElaborateGive(tc_rewrite(norm)))
    }

    fn give(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
        force: bool,
    ) -> Result<GiveOutcome, CommandFailure> {
        self.give_gen(ii, rng, s, force, GiveRefine::Give)
    }

    fn refine(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure> {
        // `interpret (Cmd_refine ii rng s) = … give_gen WithoutForce ii rng s
        // Refine`.
        self.give_gen(ii, rng, s, false, GiveRefine::Refine)
    }

    fn intro_tactic(&mut self, ii: InteractionId, pm_lambda: bool) -> Result<Vec<String>, CommandFailure> {
        let s = &mut self.state;
        let Ok(tii) = u32::try_from(ii.0) else {
            return Err(refuse("a negative interaction point"));
        };
        let Some(mi) = s
            .st
            .interaction_points()
            .find(|(i, ip)| i.0 == tii && !ip.solved)
            .and_then(|(_, ip)| ip.meta)
        else {
            return Err(refuse("Cmd_intro on an interaction point that is not open"));
        };
        // `catchError \_ -> return []` is not followed: a refusal is not
        // "no introduction forms" (see `agda_tc::interaction::intro`).
        let mark = s.st.undo_mark();
        let r = agda_tc::interaction::intro::intro_tactic(&mut s.st, mi, pm_lambda, s.opts, &mut s.print);
        s.st.rollback(mark);
        match r {
            Ok(v) => Ok(v),
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!("Cmd_intro failed: {}", format!("{e:?}").chars().take(100).collect::<String>()))),
        }
    }

    fn auto_one(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<agda_driver::interaction::interaction_top::AutoOutcome, CommandFailure> {
        use agda_driver::interaction::interaction_top::AutoOutcome;
        use agda_tc::interaction::mimer::{self, MimerResult};
        // `rng <- syncInteractionRange ii rng`.  Mimer reads the range only
        // to parse its hints (`parseOptions ii range`) and the solution
        // (`parseExprFromAuto ii rng`), and both take it here; the point's
        // own range is replaced once the command has succeeded (a failed
        // command restores it), as for a give.
        let (tii, mi) = self.open_point(ii, "running Mimer in")?;
        // `parseOptions ii range argStr`.
        let tokens = mimer::read_tokens(s);
        let hints = self.mimer_hints(ii, rng, &tokens)?;
        let opts = mimer::options(&tokens, hints).map_err(refuse)?;
        match self.run_mimer(tii, mi, norm, &opts)? {
            MimerResult::NoResult => {
                self.sync_interaction_range(tii, rng);
                Ok(AutoOutcome::NoResult)
            }
            MimerResult::List(sols) => {
                self.sync_interaction_range(tii, rng);
                Ok(AutoOutcome::List(sols))
            }
            MimerResult::Expr(str_) => {
                // `parseExprFromAuto ii rng str $ \ e -> … B.give WithForce
                // ii e`: parsed and scope-checked at the hole, and checked
                // against it like any give.
                self.auto_give(ii, rng, &str_, true)?;
                Ok(AutoOutcome::Given(str_))
            }
        }
    }

    fn auto_all(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
    ) -> Result<Vec<(InteractionId, String)>, CommandFailure> {
        use agda_tc::interaction::mimer::{self, MimerResult};
        // `iis <- getInteractionPoints`: every point not yet removed.
        let mut iis: Vec<agda_tc::monad::state::InteractionId> = self
            .state
            .st
            .interaction_points()
            .filter(|(_, ip)| !ip.solved)
            .map(|(i, _)| i)
            .collect();
        iis.sort_by_key(|i| i.0);
        if iis.is_empty() {
            return Ok(Vec::new());
        }
        // `let time = 1000 `div` length iis`.
        let time = 1000 / iis.len() as i64;
        let tokens = mimer::read_tokens(&format!("-t {time}ms"));
        let opts = mimer::options(&tokens, Vec::new()).map_err(refuse)?;
        // All or nothing: a refusal half way leaves no give behind.
        let mark = self.state.st.undo_mark();
        let scope_before = self.state.scope.clone();
        let names_before = self.state.print.concrete_names.clone();
        let r = (|| {
            let mut solved = Vec::new();
            for tii in iis {
                let ii = InteractionId(tii.0 as _);
                // A point with no meta: what `mimer` does with it inside
                // `Cmd_autoAll`'s loop is not ported.
                let (_, mi) = self.open_point(ii, "running Mimer in").map_err(|e| match e {
                    CommandFailure::Error { .. } => {
                        refuse("Cmd_autoAll over an interaction point that no meta stands for")
                    }
                    e => e,
                })?;
                match self.run_mimer(tii, mi, norm, &opts)? {
                    // `MimerNoResult -> pure $ Right []`; `MimerList{} -> pure
                    // $ Right []`.
                    MimerResult::NoResult | MimerResult::List(_) => {}
                    MimerResult::Expr(str_) => {
                        self.auto_give(ii, &Range::None, &str_, false)?;
                        solved.push((ii, str_));
                    }
                }
            }
            Ok(solved)
        })();
        match r {
            Ok(v) => {
                self.state.st.commit(mark);
                Ok(v)
            }
            Err(e) => {
                self.state.st.rollback(mark);
                self.state.scope = scope_before;
                self.state.print.concrete_names = names_before;
                Err(e)
            }
        }
    }

    fn intro_give(&mut self, ii: InteractionId, rng: &Range, s: &str) -> Result<GiveOutcome, CommandFailure> {
        self.give_gen(ii, rng, s, false, GiveRefine::Intro)
    }

    fn make_case(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<(agda_driver::interaction::response::MakeCaseVariant, Vec<String>), CommandFailure> {
        // `rng <- syncInteractionRange ii rng`.  `makeCase` reads the range
        // only in `parseVariables`' `updateMetaVarRange mId rng`, which sets
        // the value of the meta's `miClosRange` (`clos_ranges`) for the
        // commands that follow; the clauses it answers with do not depend on
        // it, nor does the location of its own errors: those raised under
        // `withInteractionId hole` are at the range it entered with
        // ([`Loaded::hole_error_range`]), and those `parseVariables` raises
        // inside `enterClosure mi` at the closure environment's, the hole's
        // as the load recorded it.  A failed command keeps neither range.
        let (tii, mi) = self.open_point(ii, "splitting in")?;
        let synced = match rng {
            Range::None => {
                let st = &self.state.st;
                st.interaction_points()
                    .find(|(i, _)| *i == tii)
                    .filter(|(_, ip)| !ip.range.is_unknown())
                    .map(|(_, ip)| st.side.range(ip.range).clone())
            }
            r => Some(r.clone()),
        };
        // `vars = words s`; `concat vars == "."` and `null vars` return
        // before `parseVariables`.
        let vars: Vec<&str> = s.split_whitespace().collect();
        let parses_variables = !vars.is_empty() && vars.concat() != ".";
        let s_ = &mut self.state;
        let names_before = s_.print.concrete_names.clone();
        let mark = s_.st.undo_mark();
        let points = s_.st.interaction_point_count();
        let r = agda_tc::interaction::make_case::make_case(&mut s_.st, ii, mi, s, s_.opts, &mut s_.print);
        s_.st.rollback(mark);
        s_.st.truncate_interaction_points(points);
        s_.print.concrete_names = names_before;
        match r {
            Ok(out) => {
                self.sync_interaction_range(tii, rng);
                if parses_variables {
                    match synced {
                        Some(r) => {
                            self.clos_ranges.insert(mi, r);
                        }
                        None => return Err(refuse("a case split at an interaction point with no range")),
                    }
                }
                Ok((
                    if out.ext_lam {
                        agda_driver::interaction::response::MakeCaseVariant::ExtendedLambda
                    } else {
                        agda_driver::interaction::response::MakeCaseVariant::Function
                    },
                    out.clauses,
                ))
            }
            Err(MakeCaseError::CaseSplitError(msg)) => self.case_split_error(ii, mi, &msg, false),
            Err(MakeCaseError::ParseVariablesError(msg)) => self.case_split_error(ii, mi, &msg, true),
            // `typeError $ SplitError err` under `withInteractionId ii`: the
            // hole's range and `CheckExprCall`, as for a `CaseSplitError`.
            Err(MakeCaseError::SplitError { name, msg }) => self.interaction_error_at_hole(ii, mi, name, &msg, false),
            Err(MakeCaseError::Tc(agda_tc::monad::base::TCErr::NotImplemented(why))) => Err(refuse(why)),
            Err(MakeCaseError::Tc(e)) => Err(refuse(format!(
                "a case split the type checker rejects (the error, {}, is not rendered)",
                format!("{e:?}").chars().take(120).collect::<String>()
            ))),
        }
    }

    fn toplevel(&mut self, q: &TopQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        // `parseAndDoAtToplevel cmd s`: `parse exprParser s` (no range), then
        // `atTopLevel $ cmd =<< concreteToAbstract_ e`, all under
        // `localStateCommandM`.
        if let TopQuery::ModuleContents { norm, s } = *q {
            return self.module_contents_toplevel(norm, s).map(agda_syntax::common::pretty::AnnText::plain);
        }
        if let TopQuery::WhyInScope { s } = *q {
            return self.why_in_scope_toplevel(s);
        }
        let text = match *q {
            TopQuery::ModuleContents { .. } | TopQuery::WhyInScope { .. } => unreachable!("answered above"),
            TopQuery::Infer { s, .. } => s.to_owned(),
            TopQuery::Compute { cmode, s } => {
                agda_tc::interaction::top::compute_wrap_input(tc_compute_mode(cmode), s)
            }
        };
        let lexer = agda_syntax::parser::lexer::Lexer::new_expression(
            agda_syntax::position::SrcFile::NONE,
            &text,
            agda_syntax::parser::monad::ParseFlags::DEFAULT,
        );
        let ce = agda_syntax::parser::grammar::expr_parser(lexer).map_err(|_| {
            refuse("a top-level expression that does not parse (the parse error is not rendered)")
        })?;
        let s = &mut self.state;
        let Some(resume) = s.scope.as_deref() else {
            return Err(refuse("the load kept no scope-checker state"));
        };
        let points_before = resume.interaction_points.len();
        let mut no_imports = agda_syntax::scope::monad::NoImports;
        let ae = {
            let mut sm = agda_syntax::scope::monad::ScopeM::resume(
                &mut no_imports,
                resume,
                (*s.top_scope).clone(),
            );
            sm.record_expr_frames = true;
            let r = agda_syntax::translation::concrete_to_abstract::to_abstract_expr(&mut sm, ce);
            if !sm.warnings.is_empty() {
                return Err(warned_refusal("a top-level command on", &sm.warnings));
            }
            if sm.interaction_points.len() != points_before {
                return Err(refuse("a question mark in a top-level expression"));
            }
            match r {
                Ok(ae) => ae,
                // `handleErr` of the scope error; the expression was parsed
                // with no file, so its range prints as a bare interval.
                Err(e) => {
                    // The load's warnings are listed with the error by the
                    // driver (`getAllWarningsOfTCErr`); one the scope check
                    // raised before the error is not rendered.
                    if !sm.warnings.is_empty() {
                        return Err(refuse(
                            "a top-level expression that does not scope-check after its scope check warned (the warnings shown with the error are not rendered)",
                        ));
                    }
                    return Err(match expr_scope_error(&sm, e, &self.builtin_defs) {
                        Ok((message, range)) => scope_error_failure(&s.st, message, &range, None),
                        Err(why) => refuse(format!(
                            "a top-level expression that does not scope-check (the scope error, {why}, is not rendered)"
                        )),
                    });
                }
            }
        };
        let top = agda_tc::interaction::top::TopLevel {
            scope: s.top_scope.clone(),
        };
        let names_before = s.print.concrete_names.clone();
        let mark = s.st.undo_mark();
        let r = match *q {
            TopQuery::ModuleContents { .. } | TopQuery::WhyInScope { .. } => unreachable!("answered above"),
            TopQuery::Infer { norm, .. } => agda_tc::interaction::top::infer_toplevel(
                &mut s.st,
                &top,
                tc_rewrite(norm),
                s.opts,
                &mut s.print,
                &ae,
            ),
            TopQuery::Compute { cmode, .. } => agda_tc::interaction::top::compute_toplevel(
                &mut s.st,
                &top,
                tc_compute_mode(cmode),
                s.opts,
                &mut s.print,
                &ae,
            ),
        };
        s.st.rollback(mark);
        s.print.concrete_names = names_before;
        let live = s
            .st
            .sleeping_constraints()
            .filter(|c| s.st.constraint_is_live(*c))
            .count();
        if live > 0 || s.st.awake_constraint_count() > 0 {
            return Err(refuse("a top-level command over a module with unsolved constraints"));
        }
        match r {
            Ok(doc) => Ok(agda_syntax::common::pretty::AnnText::of_doc(&doc)),
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!(
                "a top-level command the type checker rejects (the error, {}, is not rendered)",
                format!("{e:?}").chars().take(120).collect::<String>()
            ))),
        }
    }

    fn goal_display(&mut self, q: &GoalQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        use agda_tc::interaction::context::{GoalAux, GoalPrinter};
        if let GoalQuery::ModuleContents { ii, rng, norm, s } = *q {
            return self.module_contents(ii, rng, norm, s).map(agda_syntax::common::pretty::AnnText::plain);
        }
        if let GoalQuery::HelperFunction { ii, rng, s, norm } = *q {
            return self.helper_function(ii, rng, s, tc_rewrite(norm)).map(agda_syntax::common::pretty::AnnText::plain);
        }
        if let GoalQuery::WhyInScope { ii, s } = *q {
            return self.why_in_scope(ii, s);
        }
        let (ii, rng) = match *q {
            GoalQuery::ModuleContents { .. } | GoalQuery::HelperFunction { .. } | GoalQuery::WhyInScope { .. } => {
                unreachable!("answered above")
            }
            GoalQuery::Context { ii, .. } | GoalQuery::GoalType { ii, .. } => (ii, None),
            GoalQuery::GoalTypeContext { ii, rng, .. }
            | GoalQuery::Infer { ii, rng, .. }
            | GoalQuery::Compute { ii, rng, .. } => {
                (ii, Some(rng))
            }
        };
        let (tii, mi) = self.open_point(ii, "asking about")?;
        // The expression, if any, parsed and scope-checked in the hole.
        let text = match *q {
            GoalQuery::GoalTypeContext {
                aux: GoalTypeAux::GoalAndHave(s) | GoalTypeAux::GoalAndElaboration(s),
                ..
            }
            | GoalQuery::Infer { s, .. } => Some(s.to_owned()),
            // `B.parseExprIn ii rng $ B.computeWrapInput cmode s`.
            GoalQuery::Compute { cmode, s, .. } => Some(agda_tc::interaction::top::compute_wrap_input(
                tc_compute_mode(cmode),
                s,
            )),
            _ => None,
        };
        let hole = match (text, rng) {
            (Some(s), Some(rng)) => Some(self.parse_in_hole(ii, rng, &s, "asking about")?),
            _ => None,
        };
        let new_points: Vec<Range> = hole.as_ref().map_or_else(Vec::new, |h| {
            h.resume.interaction_points[h.points_before..]
                .iter()
                .map(|p| p.range.clone())
                .collect()
        });
        // `syncInteractionRange ii rng` for a range given without an
        // expression.
        let new_range = match (rng, &hole) {
            (_, Some(h)) => h.set_range.then(|| h.rng.clone()),
            (Some(r), None) if !matches!(r, Range::None) => Some(r.clone()),
            _ => None,
        };
        let s = &mut self.state;
        let names_before = s.print.concrete_names.clone();
        // Everything below runs in a state that is thrown away
        // (`liftLocalState`, `localTCState`).
        let mark = s.st.undo_mark();
        let points = s.st.interaction_point_count();
        let iis = agda_tc::interaction::goals::interaction_metas(&s.st);
        let mut kept_names = None;
        let r = (|| -> agda_tc::monad::base::TCM<agda_syntax::common::pretty::AnnText> {
            let mut p = GoalPrinter {
                st: &mut s.st,
                opts: s.opts,
                ps: &mut s.print,
                iis,
                new_points,
            };
            let doc = match *q {
                GoalQuery::ModuleContents { .. } | GoalQuery::HelperFunction { .. } | GoalQuery::WhyInScope { .. } => {
                    unreachable!("answered above")
                }
                GoalQuery::Context { norm, .. } => {
                    let ctx = p.context_of_meta(mi, tc_rewrite(norm))?;
                    p.pretty_response_context(mi, false, &ctx)?
                }
                GoalQuery::GoalType { norm, .. } => p.pretty_type_of_meta(mi, tc_rewrite(norm))?,
                GoalQuery::GoalTypeContext { norm, aux, .. } => {
                    let norm = tc_rewrite(norm);
                    p.check_goal_sections(mi)?;
                    let ctx = p.context_of_meta(mi, norm)?;
                    // `B.getConstraintsMentioning norm`, after the context.
                    let constraints = p.constraints_mentioning(mi, norm)?;
                    // `getResponseContext` and `getConstraintsMentioning`
                    // are not under `liftLocalState`: the concrete names
                    // they pick stay.
                    kept_names = Some(p.ps.concrete_names.clone());
                    let aux = match (aux, &hole) {
                        (GoalTypeAux::GoalOnly, _) => GoalAux::GoalOnly,
                        (GoalTypeAux::GoalAndHave(_), Some(h)) => GoalAux::GoalAndHave(&h.ae),
                        (GoalTypeAux::GoalAndElaboration(_), Some(h)) => {
                            GoalAux::GoalAndElaboration(&h.ae)
                        }
                        _ => return Err(agda_tc::monad::base::TCErr::NotImplemented(
                            "a goal command whose expression was not parsed",
                        )),
                    };
                    p.goal_type_doc(mi, norm, aux, &ctx, constraints)?
                }
                GoalQuery::Infer { norm, .. } => match &hole {
                    Some(h) => p.type_in_meta(mi, tc_rewrite(norm), &h.ae)?,
                    None => {
                        return Err(agda_tc::monad::base::TCErr::NotImplemented(
                            "Cmd_infer without an expression",
                        ))
                    }
                },
                GoalQuery::Compute { cmode, .. } => match &hole {
                    Some(h) => agda_tc::interaction::top::compute_in_meta(
                        p.st,
                        mi,
                        tc_compute_mode(cmode),
                        p.opts,
                        p.ps,
                        &p.iis,
                        &p.new_points,
                        &h.ae,
                    )?,
                    None => {
                        return Err(agda_tc::monad::base::TCErr::NotImplemented(
                            "Cmd_compute without an expression",
                        ))
                    }
                },
            };
            Ok(agda_syntax::common::pretty::AnnText::of_doc(&doc))
        })();
        s.st.rollback(mark);
        s.st.truncate_interaction_points(points);
        s.print.concrete_names = match (&r, kept_names) {
            (Ok(_), Some(k)) => k,
            _ => names_before,
        };
        match r {
            Ok(text) => {
                if let Some(r) = new_range {
                    let r = s.st.side.intern_range(r);
                    s.st.set_interaction_point_range(tii, r);
                }
                Ok(text)
            }
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!(
                "a goal command the type checker rejects (the error, {}, is not rendered)",
                format!("{e:?}").chars().take(120).collect::<String>()
            ))),
        }
    }
}

impl Loaded {
    /// The hints of Mimer's options: `parseExprIn ii range h` of every `H`
    /// token, then `hintExprToQName`, the ones that are not names dropped.
    fn mimer_hints(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        tokens: &[agda_tc::interaction::mimer::Token],
    ) -> Result<Vec<agda_tc::syntax_internal::QNameId>, CommandFailure> {
        use agda_tc::interaction::mimer::{hint_expr_to_qname, Token};
        let mut out = Vec::new();
        for t in tokens {
            let Token::H(h) = t else { continue };
            let points = self.state.st.interaction_point_count();
            let he = self.parse_hint_in_hole(ii, rng, h)?;
            if he.resume.interaction_points.len() != he.points_before || self.state.st.interaction_point_count() != points {
                return Err(refuse("a Mimer hint with a hole in it"));
            }
            if let Some(q) = hint_expr_to_qname(&he.ae) {
                out.push(self.state.st.terms.intern_qname(q));
            }
        }
        Ok(out)
    }

    /// `Mimer.mimer norm ii rng argStr`, options parsed.
    fn run_mimer(
        &mut self,
        tii: agda_tc::monad::state::InteractionId,
        mi: agda_syntax::common::MetaId,
        norm: agda_driver::interaction::base::Rewrite,
        opts: &agda_tc::interaction::mimer::Options,
    ) -> Result<agda_tc::interaction::mimer::MimerResult, CommandFailure> {
        let s = &mut self.state;
        let r = agda_tc::interaction::mimer::mimer(&mut s.st, tii.0, mi, tc_rewrite(norm), opts, s.opts, &mut s.print);
        match r {
            Ok(x) => Ok(x),
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!(
                "a Mimer search that raised an error (not rendered: {})",
                format!("{e:?}").chars().take(120).collect::<String>()
            ))),
        }
    }

    /// `parseExprFromAuto ii rng str $ \ e -> B.give force ii e`.
    ///
    /// The solution goes through the ordinary give path — parsed and
    /// scope-checked at the hole, checked against its type — so a wrong
    /// search can only make a wrong transcript, never a wrong accept.
    fn auto_give(&mut self, ii: InteractionId, rng: &Range, s: &str, force: bool) -> Result<(), CommandFailure> {
        // A `?` in the solution would register an interaction point that
        // `Cmd_autoOne` does not add to the list; refuse before giving.
        if s.contains('?') || s.contains("{!") {
            return Err(refuse("a Mimer solution with a question mark in it"));
        }
        let g = self.give_gen(ii, rng, s, force, GiveRefine::AutoGive)?;
        if !g.new_points.is_empty() {
            return Err(refuse("a Mimer solution that made an interaction point"));
        }
        Ok(())
    }

    /// `Cmd_helper_function norm ii rng s`: `metaHelperType`, under
    /// `liftLocalState`.
    fn helper_function(&mut self, ii: InteractionId, rng: &Range, s: &str, norm: agda_tc::interaction::goals::Rewrite) -> Result<String, CommandFailure> {
        use agda_syntax::concrete::Expr as CE;
        let ConcreteHole { tii, mi, rng: rng2, set_range, ce } = self.parse_concrete_in_hole(ii, rng, s, "a helper function for")?;
        let st = &self.state.st;
        let mv_scope = st.meta(mi).info.scope;
        let Some(scope) = st.display.as_deref().and_then(|d| d.scope(mv_scope).cloned()) else {
            return Err(refuse("the hole's scope was not recorded"));
        };
        // `applicationView [] ce`: an application of an unqualified name;
        // operator applications are `ExpectedApplication`.
        let mut args: Vec<agda_syntax::common::NamedArg<CE>> = Vec::new();
        let mut cur = ce;
        let head = loop {
            match cur {
                CE::Ident(q) => match *q {
                    agda_syntax::concrete::name::QName::QName(x) => break Some(x),
                    _ => break None,
                },
                CE::App(_, app) => {
                    let app = *app;
                    args.insert(0, app.arg);
                    cur = app.fun;
                }
                CE::RawApp(_, es) => {
                    match agda_syntax::concrete::operators::parse_application(&*scope, *es) {
                        Ok(e) => cur = e,
                        Err(_) => {
                            return Err(refuse(
                                "a helper function whose application does not parse (the error is not rendered)",
                            ))
                        }
                    }
                }
                CE::Paren(_, e) => cur = *e,
                _ => break None,
            }
        };
        let Some(head) = head else {
            // `failure = interactionError ExpectedApplication`, under
            // `liftLocalState`: the loaded state.
            return self.interaction_error_at_hole_(
                ii,
                mi,
                "Interaction.ExpectedApplication",
                &agda_syntax::common::pretty::fwords("Expected an argument of the form f e1 e2 .. en"),
                false,
                Some(None),
            );
        };
        // `args <- mapM (fmap deepUnscope . concreteToAbstract_) cargs`.
        let Some(resume) = self.state.scope.as_deref() else {
            return Err(refuse("the load kept no scope-checker state"));
        };
        let points_before = resume.interaction_points.len();
        let mut aargs = Vec::with_capacity(args.len());
        {
            let mut no_imports = agda_syntax::scope::monad::NoImports;
            let mut sm = agda_syntax::scope::monad::ScopeM::resume(&mut no_imports, resume, (*scope).clone());
            sm.record_expr_frames = true;
            for a in args {
                let e = match agda_syntax::translation::concrete_to_abstract::to_abstract_expr(&mut sm, a.thing.thing) {
                    Ok(e) => e,
                    Err(e) => {
                        // `handleErr`, after `liftLocalState`: the hole is
                        // still open.  A warning raised before the error is
                        // shown with it.
                        if !sm.warnings.is_empty() {
                            return Err(refuse(
                                "a helper function whose argument does not scope-check, with warnings (the warnings shown with the error are not rendered)",
                            ));
                        }
                        return Err(match expr_scope_error(&sm, e, &self.builtin_defs) {
                            Ok((message, range)) => scope_error_failure(st, message, &range, None),
                            Err(why) => refuse(format!(
                                "a helper function whose argument does not scope-check (the scope error, {why}, is not rendered)"
                            )),
                        });
                    }
                };
                aargs.push(agda_syntax::common::Arg::new(
                    a.info,
                    agda_syntax::common::Named::new(a.thing.name, e),
                ));
            }
            if !sm.warnings.is_empty() {
                return Err(warned_refusal("a helper function for", &sm.warnings));
            }
            if sm.interaction_points.len() != points_before {
                return Err(refuse("a helper function with a hole in an argument"));
            }
        }
        let s_ = &mut self.state;
        let names_before = s_.print.concrete_names.clone();
        let mark = s_.st.undo_mark();
        let r = agda_tc::interaction::goals::helper_function_type(&mut s_.st, mi, &aargs, norm, s_.opts, &mut s_.print);
        s_.st.rollback(mark);
        s_.print.concrete_names = names_before;
        match r {
            Ok(ty) => {
                if set_range {
                    let r = s_.st.side.intern_range(rng2);
                    s_.st.set_interaction_point_range(tii, r);
                }
                // `pretty (OfType' e t) = pretty e <+> ":" <+> pretty t`.
                use agda_syntax::common::pretty::{render, text, Pretty};
                let doc = head.pretty().beside_sp(text(":")).beside_sp(ty.pretty());
                Ok(render(&doc))
            }
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => Err(refuse(why)),
            Err(e) => Err(refuse(format!(
                "a helper function the type checker rejects (the error, {}, is not rendered)",
                format!("{e:?}").chars().take(120).collect::<String>()
            ))),
        }
    }

    /// `interactionError $ CaseSplitError msg`, raised under
    /// `withInteractionId ii`: the hole's range, and the closure's call
    /// `CheckExprCall` of the `?` at the hole's type ("when checking that the
    /// expression ? has type T").
    fn case_split_error<T>(
        &mut self,
        ii: InteractionId,
        mi: agda_syntax::common::MetaId,
        msg: &str,
        in_closure: bool,
    ) -> Result<T, CommandFailure> {
        // `CaseSplitError doc -> return doc`, a `P.text s`.
        let msg = agda_syntax::common::pretty::text(msg);
        self.interaction_error_at_hole(ii, mi, "Interaction.CaseSplitError", &msg, in_closure)
    }

    /// The range of an error raised under `withInteractionId ii`
    /// (`withMetaInfo' mv`, `enterClosure (miClosRange …)` then
    /// `setCurrentRange r`): the value of the meta's `miClosRange`, the
    /// range it was created with unless a split moved it
    /// (`clos_ranges`).  `in_closure`: raised inside `enterClosure mi`
    /// instead (`parseVariables`), whose environment's range is the one the
    /// meta was created with, whatever the value.  The interaction point's
    /// own range (`setInteractionRange`) plays no part.
    fn hole_error_range(&self, mi: agda_syntax::common::MetaId, in_closure: bool) -> Option<Range> {
        if !in_closure {
            if let Some(r) = self.clos_ranges.get(&mi) {
                return Some(r.clone());
            }
        }
        let st = &self.state.st;
        let rid = st.meta(mi).info.range;
        (!rid.is_unknown()).then(|| st.side.range(rid).clone())
    }

    /// `interactionError e` raised under `withInteractionId ii`: the hole's
    /// range, the error's name and message, and the closure's call
    /// `CheckExprCall` of the `?` ("when checking that the expression ? has
    /// type T").
    fn interaction_error_at_hole<T>(
        &mut self,
        ii: InteractionId,
        mi: agda_syntax::common::MetaId,
        name: &str,
        msg: &agda_syntax::common::pretty::Doc,
        in_closure: bool,
    ) -> Result<T, CommandFailure> {
        // `handleErr`'s `errorHighlighting e <> unsolved`, the unsolved
        // things of the state the command failed in: the loaded one.
        self.interaction_error_at_hole_(ii, mi, name, msg, in_closure, Some(None))
    }

    /// [`Loaded::interaction_error_at_hole`]; `hl`: `handleErr`'s
    /// highlighting, `errorHighlighting e <> unsolved` in the loaded state,
    /// with `Some(m)` the meta of a point `give_gen` already removed
    /// (`None`: the response carries none, as before).
    fn interaction_error_at_hole_<T>(
        &mut self,
        ii: InteractionId,
        mi: agda_syntax::common::MetaId,
        name: &str,
        msg: &agda_syntax::common::pretty::Doc,
        in_closure: bool,
        hl: Option<Option<agda_syntax::common::MetaId>>,
    ) -> Result<T, CommandFailure> {
        use agda_syntax::common::pretty::{fsep, hsep, pwords, render, text, vcat};
        let _ = ii;
        let Some(r) = self.hole_error_range(mi, in_closure) else {
            return Err(refuse("a CaseSplitError at a hole with no range"));
        };
        let s = &mut self.state;
        let Some(sr) = crate::report::src_range(&r) else {
            return Err(refuse("a CaseSplitError at a hole with no range"));
        };
        let names_before = s.print.concrete_names.clone();
        let mark = s.st.undo_mark();
        let iis = agda_tc::interaction::goals::interaction_metas(&s.st);
        let ty = {
            let mut p = agda_tc::interaction::context::GoalPrinter {
                st: &mut s.st,
                opts: s.opts,
                ps: &mut s.print,
                iis,
                new_points: Vec::new(),
            };
            p.pretty_type_of_meta(mi, agda_tc::interaction::goals::Rewrite::AsIs)
        };
        s.st.rollback(mark);
        s.print.concrete_names = names_before;
        let ty = match ty {
            Ok(d) => d,
            Err(_) => return Err(refuse("a CaseSplitError at a hole whose type cannot be printed")),
        };
        // `prettyTCM (TypeError loc s e)` (`Errors.hs:160`): `vcat [hsep
        // [prettyTCM r <> ":", "error:", brackets (text name)], prettyTCM e,
        // prettyTCM (clEnv e ^. eCall)]`, the call `CheckExprCall` of `?`:
        // `fsep $ pwords "when checking that the expression" ++ [prettyA e]
        // ++ pwords "has type" ++ [prettyTCM t]`.
        // `prettyA (A.QuestionMark …)` is `C.QuestionMark`'s `hlSymbol "?"`.
        let mut call = pwords("when checking that the expression");
        call.push(agda_syntax::common::pretty::hl_symbol(text("?")));
        call.extend(pwords("has type"));
        call.push(ty);
        let body = vcat([msg.clone(), fsep(call)]);
        // The body's regions (the type's names, the `?`), for the info
        // buffer: the header's are the Emacs side's own.
        agda_syntax::common::pretty::render_noted(&body);
        let doc = vcat([
            hsep([text(format!("{sr}:")), text("error:"), text(format!("[{name}]"))]),
            body,
        ]);
        let message = render(&doc);
        // `tellEmacsToJumpToError (getRange e)`: the range's own `posPos`,
        // which is where the hole was when the range was recorded, whatever
        // the file holds now.
        let at = |j: Option<(String, u32)>| j.map(|(path, at)| (path, r.start().map_or(at, |p| p.pos)));
        if let Some(solved) = hl {
            let mut f = scope_error_failure(&s.st, message, &r, solved);
            if let CommandFailure::Error { jump_to, .. } = &mut f {
                *jump_to = at(jump_to.take());
            }
            return Err(f);
        }
        let jump_to = at(crate::interaction::jump_target(&message));
        Err(CommandFailure::Error { message, jump_to, highlighting: None })
    }

    /// `syncInteractionRange ii rng` after a command succeeded: a given
    /// range replaces the point's (`setInteractionRange`); an empty one is
    /// the point's own and changes nothing.
    fn sync_interaction_range(&mut self, tii: agda_tc::monad::state::InteractionId, rng: &Range) {
        if !matches!(rng, Range::None) {
            let r = self.state.st.side.intern_range(rng.clone());
            self.state.st.set_interaction_point_range(tii, r);
        }
    }

    /// `lookupInteractionId ii`: the open point and its meta.
    fn open_point(
        &self,
        ii: InteractionId,
        what: &str,
    ) -> Result<(agda_tc::monad::state::InteractionId, agda_syntax::common::MetaId), CommandFailure> {
        let st = &self.state.st;
        let Ok(tii) = u32::try_from(ii.0) else {
            return Err(refuse("a negative interaction point"));
        };
        let tii = agda_tc::monad::state::InteractionId(tii);
        let Some(mi) = st
            .interaction_points()
            .find(|(i, ip)| *i == tii && !ip.solved)
            .map(|(_, ip)| ip.meta)
        else {
            return Err(refuse(format!("{what} an interaction point that is not open")));
        };
        // `fromMaybeM (interactionError $ NoActionForInteractionPoint ii)`
        // (`Monad/MetaVars.hs:699`): a hole inside a problem that is still
        // postponed has not been reached.  Rendered by `Errors.hs:1971`; an
        // `InteractionError` carries no range.
        let Some(mi) = mi else {
            use agda_syntax::common::pretty::{fwords, render, vcat};
            let body = vcat([
                fwords(&format!("No type nor action available for hole ?{}.", ii.0)),
                fwords(
                    "Possible cause: the hole has not been reached during type checking \
                     (do you see yellow?)",
                ),
            ]);
            return Err(CommandFailure::Error {
                message: format!("error: [Interaction.NoActionForInteractionPoint]\n{}", render(&body)),
                jump_to: None,
                highlighting: None,
            });
        };
        Ok((tii, mi))
    }

    /// `withInteractionId ii $ showModuleContents norm rng s`
    /// (`InteractionTop.hs:1123`): `moduleContents norm rng s`
    /// (`BasicOps.hs:1434`), rendered as `Info_ModuleContents`.
    ///
    /// ```haskell
    /// moduleContents norm rng s = traceCall ModuleContents $ do
    ///   if null (trim s) then getModuleContents norm Nothing else do
    ///   e <- parseExpr rng s
    ///   case isQName e of
    ///     Nothing -> getRecordContents norm e
    ///     Just x  -> do
    ///       ms :: [AbstractModule] <- scopeLookup x <$> getScope
    ///       if null ms then getRecordContents norm e else getModuleContents norm $ Just x
    /// ```
    ///
    /// Everything runs in a state that is thrown away (`localTCState`), and
    /// the hole's range is not changed (`parseExpr`, not `parseExprIn`).
    /// `withInteractionId ii $ whyInScope s` (`BasicOps.hs:1505`), rendered
    /// by `explainWhyInScope` (`Errors.hs:2172`); answered `y\0doc`.
    fn why_in_scope(&mut self, ii: InteractionId, s: &str) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        let ConcreteHole { mi, ce, .. } =
            self.parse_concrete_in_hole(ii, &Range::None, s, "asking why a name is in scope at")?;
        // `x <- parseName noRange s`.
        let agda_syntax::concrete::Expr::Ident(y) = ce else {
            return Err(refuse("Cmd_why_in_scope of something that is not a name (parseName's error is not rendered)"));
        };
        let st = &self.state.st;
        let mv_scope = st.meta(mi).info.scope;
        let Some(scope) = st.display.as_deref().and_then(|d| d.scope(mv_scope).cloned()) else {
            return Err(refuse("the hole's scope was not recorded"));
        };
        self.explain_why_in_scope(&scope, *y)
    }

    /// `atTopLevel $ whyInScope s`.
    fn why_in_scope_toplevel(&mut self, s: &str) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        let lexer = agda_syntax::parser::lexer::Lexer::new_expression(
            agda_syntax::position::SrcFile::NONE,
            s.trim(),
            agda_syntax::parser::monad::ParseFlags::DEFAULT,
        );
        let ce = agda_syntax::parser::grammar::expr_parser(lexer)
            .map_err(|_| refuse("Cmd_why_in_scope_toplevel of a string that does not parse (not rendered)"))?;
        let agda_syntax::concrete::Expr::Ident(y) = ce else {
            return Err(refuse(
                "Cmd_why_in_scope_toplevel of something that is not a name (parseName's error is not rendered)",
            ));
        };
        let scope = self.state.top_scope.clone();
        self.explain_why_in_scope(&scope, *y)
    }

    /// `whyInScope`'s data for `y` in `scope`, rendered by
    /// `explainWhyInScope`; answered `y\0doc`, the document's regions kept
    /// (the info buffer highlights the ranges' `:` and `.`).
    fn explain_why_in_scope(
        &mut self,
        scope: &agda_syntax::scope::base::ScopeInfo,
        y: agda_syntax::concrete::name::QName,
    ) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        use agda_syntax::abstract_syntax::name::{AbstractModule, AbstractName};
        use agda_syntax::common::pretty::AnnText;
        let ys = y.to_string();
        // `lookup x $ map (first C.QName) $ scope ^. scopeLocals`.
        let v = match &y {
            agda_syntax::concrete::name::QName::QName(x) => {
                scope.locals.iter().find(|(c, _)| c == x).map(|(_, lv)| lv.clone())
            }
            _ => None,
        };
        let xs: Vec<AbstractName> = scope.scope_lookup(&y);
        let ms: Vec<AbstractModule> = scope.scope_lookup(&y);
        if v.is_none() && xs.is_empty() && ms.is_empty() {
            return Ok(AnnText::plain(format!("{ys}\0{ys} is not in scope.")));
        }
        let doc = why_in_scope_doc(&ys, v.as_ref(), &xs, &ms, &self.builtin_defs)
            .map_err(|why| refuse(format!("Cmd_why_in_scope: {why}")))?;
        let mut out = AnnText::plain(format!("{ys}\0"));
        out.push(&AnnText::of_doc(&doc));
        Ok(out)
    }

    fn module_contents(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        norm: agda_driver::interaction::base::Rewrite,
        s: &str,
    ) -> Result<String, CommandFailure> {
        use agda_tc::interaction::module_contents::{module_contents_in_meta, Target};
        let what = "asking for the contents of";
        let (_, mi) = self.open_point(ii, what)?;
        enum Resolved {
            Module(Option<agda_syntax::abstract_syntax::name::ModuleName>),
            Record(HoleExpr),
        }
        let resolved = if s.trim().is_empty() {
            Resolved::Module(None)
        } else {
            let h = self.parse_concrete_in_hole(ii, rng, s, what)?;
            let ms: Vec<agda_syntax::abstract_syntax::name::AbstractModule> = match &h.ce {
                agda_syntax::concrete::Expr::Ident(x) => {
                    let st = &self.state.st;
                    let mv_scope = st.meta(mi).info.scope;
                    let Some(scope) = st.display.as_deref().and_then(|d| d.scope(mv_scope).cloned()) else {
                        return Err(refuse("the hole's scope was not recorded"));
                    };
                    scope.scope_lookup(x)
                }
                _ => Vec::new(),
            };
            match ms.as_slice() {
                [] => Resolved::Record(self.scope_check_in_hole(h, what)?),
                // `resolveModule`.
                [m] => Resolved::Module(Some(m.name.clone())),
                _ => return Err(refuse("the contents of an ambiguous module name (AmbiguousModule is not rendered)")),
            }
        };
        let new_points: Vec<Range> = match &resolved {
            Resolved::Record(h) => h.resume.interaction_points[h.points_before..]
                .iter()
                .map(|p| p.range.clone())
                .collect(),
            Resolved::Module(_) => Vec::new(),
        };
        let st = &mut self.state;
        let names_before = st.print.concrete_names.clone();
        let mark = st.st.undo_mark();
        let points = st.st.interaction_point_count();
        let iis = agda_tc::interaction::goals::interaction_metas(&st.st);
        let target = match &resolved {
            Resolved::Module(m) => Target::Module(m.clone()),
            Resolved::Record(h) => Target::Record(&h.ae),
        };
        let r = module_contents_in_meta(
            &mut st.st,
            mi,
            tc_rewrite(norm),
            st.opts,
            &mut st.print,
            &iis,
            &new_points,
            target,
        );
        st.st.rollback(mark);
        st.st.truncate_interaction_points(points);
        st.print.concrete_names = names_before;
        // `ShouldBeRecordType` is raised under `withInteractionId ii`, whose
        // range is the meta's (the `ModuleContents` call has none).
        let hole_range = self.hole_error_range(mi, false);
        let location = hole_range
            .as_ref()
            .and_then(crate::report::src_range)
            .map(|sr| sr.to_string());
        module_contents_result(r, location)
    }

    /// `atTopLevel $ showModuleContents norm noRange s`
    /// (`InteractionTop.hs:534`): as [`Self::module_contents`], at the top
    /// level, the string parsed with no range.
    fn module_contents_toplevel(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        s: &str,
    ) -> Result<String, CommandFailure> {
        use agda_tc::interaction::module_contents::{module_contents_toplevel, Target};
        let st = &mut self.state;
        let Some(resume) = st.scope.as_deref() else {
            return Err(refuse("the load kept no scope-checker state"));
        };
        let top_scope = st.top_scope.clone();
        let ae;
        let target = if s.trim().is_empty() {
            Target::Module(None)
        } else {
            // `parseExpr noRange s`.
            let lexer = agda_syntax::parser::lexer::Lexer::new_expression(
                agda_syntax::position::SrcFile::NONE,
                s.trim(),
                agda_syntax::parser::monad::ParseFlags::DEFAULT,
            );
            let ce = agda_syntax::parser::grammar::expr_parser(lexer).map_err(|_| {
                refuse("a top-level expression that does not parse (the parse error is not rendered)")
            })?;
            let ms: Vec<agda_syntax::abstract_syntax::name::AbstractModule> = match &ce {
                agda_syntax::concrete::Expr::Ident(x) => top_scope.scope_lookup(x),
                _ => Vec::new(),
            };
            match ms.as_slice() {
                [m] => Target::Module(Some(m.name.clone())),
                [_, _, ..] => {
                    return Err(refuse(
                        "the contents of an ambiguous module name (AmbiguousModule is not rendered)",
                    ))
                }
                [] => {
                    let points_before = resume.interaction_points.len();
                    let mut no_imports = agda_syntax::scope::monad::NoImports;
                    let mut sm = agda_syntax::scope::monad::ScopeM::resume(
                        &mut no_imports,
                        resume,
                        (*top_scope).clone(),
                    );
                    sm.record_expr_frames = true;
                    let r = agda_syntax::translation::concrete_to_abstract::to_abstract_expr(&mut sm, ce);
                    if !sm.warnings.is_empty() {
                        return Err(warned_refusal("a top-level command on", &sm.warnings));
                    }
                    if sm.interaction_points.len() != points_before {
                        return Err(refuse("a question mark in a top-level expression"));
                    }
                    match r {
                        Ok(e) => {
                            ae = e;
                            Target::Record(&ae)
                        }
                        Err(e) => {
                            if !sm.warnings.is_empty() {
                                return Err(refuse(
                                    "a top-level expression that does not scope-check after its scope check warned (the warnings shown with the error are not rendered)",
                                ));
                            }
                            return Err(match expr_scope_error(&sm, e, &self.builtin_defs) {
                                Ok((message, range)) => scope_error_failure(&st.st, message, &range, None),
                                Err(why) => refuse(format!(
                                    "a top-level expression that does not scope-check (the scope error, {why}, is not rendered)"
                                )),
                            });
                        }
                    }
                }
            }
        };
        let top = agda_tc::interaction::top::TopLevel { scope: top_scope };
        let names_before = st.print.concrete_names.clone();
        let mark = st.st.undo_mark();
        let r = module_contents_toplevel(&mut st.st, &top, tc_rewrite(norm), st.opts, &mut st.print, target);
        st.st.rollback(mark);
        st.print.concrete_names = names_before;
        module_contents_result(r, None)
    }

    /// `syncInteractionRange ii rng` and `parseExpr rng s`: parse the string
    /// at the hole's range, without scope-checking it.
    fn parse_concrete_in_hole(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
        what: &str,
    ) -> Result<ConcreteHole, CommandFailure> {
        self.parse_concrete_in_hole_(ii, rng, s, what, false)
    }

    /// [`Loaded::parse_concrete_in_hole`]; `render`: a parse error is
    /// reported as upstream reports it (`ParseError`'s `pretty`, at its
    /// position), not refused.  Measured only for Mimer's hints.
    fn parse_concrete_in_hole_(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
        what: &str,
        render: bool,
    ) -> Result<ConcreteHole, CommandFailure> {
        let s = s.trim();
        let (tii, mi) = self.open_point(ii, what)?;
        let st = &self.state.st;
        let ip_range = st
            .interaction_points()
            .find(|(i, _)| *i == tii)
            .map(|(_, ip)| ip.range)
            .ok_or_else(|| refuse("an interaction point with no range"))?;
        // `syncInteractionRange ii rng`: an empty range is the hole's own;
        // a given one replaces it (`setInteractionRange`), which happens only
        // once the command has succeeded here — a failed command restores it.
        let (rng, set_range) = if matches!(rng, Range::None) {
            (st.side.range(ip_range).clone(), false)
        } else {
            (rng.clone(), true)
        };
        // `parseExpr rng s`: `parseRangeString exprWhereParser rng s`, from
        // `fromMaybe (startPos Nothing) (rStart rng)`: a hole with no range
        // (one `ePrintMetasBare` registered) parses from the start of no file.
        let mut lexer = agda_syntax::parser::lexer::Lexer::new_expression(
            rng.file(),
            s,
            agda_syntax::parser::monad::ParseFlags::DEFAULT,
        );
        if let Some(start) = rng.start() {
            lexer.state.pos = start;
            lexer.state.last_pos = start;
        }
        // `runPM` raises the parse's warnings (`warning . ParseWarning`):
        // into the listing that follows, and into `stTokens`.  Not ported.
        let (ew, parse_warnings) = agda_syntax::parser::grammar::expr_where_parser_with_warnings(lexer);
        if !parse_warnings.is_empty() {
            return Err(refuse(format!("{what} an expression whose parse warns (ParseWarning) is not ported")));
        }
        let ew = match ew {
            Ok(ew) => ew,
            // `runPM` throws the `ParseError`; `prettyError` prints it whole
            // (`instance Pretty ParseError`, `Parser/Monad.hs`), and the
            // jump is to its position.
            //
            // Only Happy's own error (`happyError`, no message) at the end of
            // the input: the whole string was a viable prefix, here and (the
            // grammars agreeing) for Happy, which then fails on `<EOF>` too.
            // This hand-written parser's messages elsewhere are not Happy's:
            // for the hint `λ` it says "Missing body for lambda" where agda
            // prints `<EOF><ERROR> ...`.
            Err(e @ agda_syntax::parser::monad::ParseError::ParseError { pos: Some(_), .. })
                if render
                    && matches!(&e, agda_syntax::parser::monad::ParseError::ParseError { input, msg, .. }
                        if msg.is_empty() && input.is_empty()) =>
            {
                let message = e.to_string();
                let jump_to = crate::interaction::jump_target(&message);
                return Err(CommandFailure::Error { message, jump_to, highlighting: None });
            }
            Err(_) => {
                return Err(refuse(format!(
                    "{what} an expression that does not parse (the parse error is not rendered)"
                )))
            }
        };
        // `unless (null wh) $ interactionError UnexpectedWhere`, with
        // `null (AnyWhere _ []) = True`.
        let wh_null = match &ew.where_clause {
            agda_syntax::concrete::WhereClause::NoWhere => true,
            agda_syntax::concrete::WhereClause::AnyWhere(_, ds) => ds.is_empty(),
            agda_syntax::concrete::WhereClause::SomeWhere(..) => false,
        };
        if !wh_null {
            // `Errors.hs`: `UnexpectedWhere -> fwords "`where' clauses are not
            // supported in holes"`, raised under `withInteractionId ii`.
            let msg = agda_syntax::common::pretty::fwords("`where' clauses are not supported in holes");
            match what {
                // `give_gen`'s `parseExprIn` is not under `withInteractionId
                // ii`: no range and no call, after `removeInteractionPoint
                // ii` (`handleErr`'s highlighting is the unsolved metas, this
                // hole's among them).
                "giving" => {
                    let message = format!(
                        "error: [Interaction.UnexpectedWhere]\n{}",
                        agda_syntax::common::pretty::render(&msg)
                    );
                    let unsolved = agda_tc::interaction::highlighting::compute_unsolved_info_solving(&self.state.st, Some(mi))
                        .map_err(refuse)?;
                    return Err(CommandFailure::Error { message, jump_to: None, highlighting: Some(unsolved) });
                }
                // Under `liftLocalState`: the loaded state.
                "asking about" | "a helper function for" => {
                    return self.interaction_error_at_hole_(ii, mi, "Interaction.UnexpectedWhere", &msg, false, Some(None));
                }
                _ => return self.interaction_error_at_hole(ii, mi, "Interaction.UnexpectedWhere", &msg, false),
            }
        }
        Ok(ConcreteHole {
            tii,
            mi,
            rng,
            set_range,
            ce: ew.expr,
        })
    }

    /// `syncInteractionRange ii rng` and `parseExprIn ii rng s`: parse the
    /// string at the hole's range and scope-check it in the hole's scope.
    fn parse_in_hole(&mut self, ii: InteractionId, rng: &Range, s: &str, what: &str) -> Result<HoleExpr, CommandFailure> {
        let h = self.parse_concrete_in_hole(ii, rng, s, what)?;
        self.scope_check_in_hole(h, what)
    }

    /// `parseExprIn ii range h` for one of Mimer's hints (`Mimer/Options.hs:35`):
    /// [`Loaded::parse_in_hole`], with the hint's parse error, or the
    /// `InvalidDottedExpression` of a hint that is a lone `.x`, reported as
    /// upstream reports them.
    fn parse_hint_in_hole(&mut self, ii: InteractionId, rng: &Range, s: &str) -> Result<HoleExpr, CommandFailure> {
        let what = "a Mimer hint in";
        let h = self.parse_concrete_in_hole_(ii, rng, s, what, true)?;
        self.scope_check_in_hole(h, what)
    }

    /// `concreteToAbstract_ e` in the hole's scope (`withInteractionId ii`).
    fn scope_check_in_hole(&self, h: ConcreteHole, what: &str) -> Result<HoleExpr, CommandFailure> {
        let ConcreteHole {
            tii,
            mi,
            rng,
            set_range,
            ce,
        } = h;
        let st = &self.state.st;
        // `withInteractionId ii $ concreteToAbstract_ e`: the hole's scope.
        let Some(resume) = self.state.scope.as_deref() else {
            return Err(refuse("the load kept no scope-checker state"));
        };
        let mv_scope = st.meta(mi).info.scope;
        let Some(scope) = st.display.as_deref().and_then(|d| d.scope(mv_scope).cloned()) else {
            return Err(refuse("the hole's scope was not recorded"));
        };
        let mut no_imports = agda_syntax::scope::monad::NoImports;
        let mut resume2 = resume.clone();
        let points_before = resume.interaction_points.len();
        // `registerInteractionPoint True r`'s `findInteractionPoint_` reuses
        // only an *unsolved* point at the same range, and `give_gen` marks
        // the hole being filled solved first (`removeInteractionPoint ii`,
        // issue 3000).  The scope checker's points carry no solved flag, so
        // the solved ones (and, for a give, this hole) are hidden from it
        // here: otherwise a
        // `?` at the start of a one-character hole is the hole itself
        // (test/interaction/Issue488, `? , ?`).
        let masked: Vec<usize> = st
            .interaction_points()
            .filter(|(i, ip)| ip.solved || (*i == tii && what.starts_with("giving")))
            .map(|(i, _)| i.0 as usize)
            .filter(|&i| i < resume.interaction_points.len())
            .collect();
        let mut resume_masked = resume.clone();
        for &i in &masked {
            resume_masked.interaction_points[i].range = Range::None;
        }
        let resume = &resume_masked;
        let ae = {
            let mut sm = agda_syntax::scope::monad::ScopeM::resume(
                &mut no_imports,
                resume,
                (*scope).clone(),
            );
            sm.record_expr_frames = true;
            let r = agda_syntax::translation::concrete_to_abstract::to_abstract_expr(&mut sm, ce);
            if !sm.warnings.is_empty() {
                return Err(warned_refusal(what, &sm.warnings));
            }
            sm.save_into(&mut resume2);
            // The hidden points keep their ranges.
            if let Some(orig) = self.state.scope.as_deref() {
                for &i in &masked {
                    if let (Some(p), Some(o)) = (resume2.interaction_points.get_mut(i), orig.interaction_points.get(i)) {
                        p.range = o.range.clone();
                    }
                }
            }
            match r {
                Ok(ae) => ae,
                Err(e) => {
                    // `handleErr`: the error, in the state it was raised in —
                    // for `give_gen`, after `removeInteractionPoint ii`.
                    let solved = match what {
                        "giving" => Some(mi),
                        "asking about" | "a Mimer hint in" | "asking for the contents of" => None,
                        _ => {
                            return Err(refuse(format!(
                                "{what} an expression that does not scope-check (the scope error is not rendered)"
                            )))
                        }
                    };
                    if !sm.warnings.is_empty() {
                        return Err(refuse(format!(
                            "{what} an expression that does not scope-check after its scope check warned (the warnings shown with the error are not rendered)"
                        )));
                    }
                    return Err(match expr_scope_error(&sm, e, &self.builtin_defs) {
                        Ok((message, range)) => scope_error_failure(st, message, &range, solved),
                        Err(why) => refuse(format!(
                            "{what} an expression that does not scope-check (the scope error, {why}, is not rendered)"
                        )),
                    });
                }
            }
        };
        if st.interaction_point_count() != points_before {
            return Err(refuse(
                "the type checker's and the scope checker's interaction points disagree",
            ));
        }
        Ok(HoleExpr {
            tii,
            mi,
            rng,
            set_range,
            ae,
            scope,
            resume: resume2,
            points_before,
        })
    }

    /// `give_gen force ii rng s giveRefine`.
    fn give_gen(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
        force: bool,
        mode: GiveRefine,
    ) -> Result<GiveOutcome, CommandFailure> {
        let HoleExpr {
            tii,
            mi,
            rng,
            set_range,
            ae: ae0,
            scope,
            resume: mut resume2,
            points_before,
        } = self.parse_in_hole(
            ii,
            rng,
            s,
            if matches!(mode, GiveRefine::AutoGive) { "giving (Mimer's solution)" } else { "giving" },
        )?;
        let st = &mut self.state.st;
        // The constraints the load left (`DisplaySites::deferred_constraints`)
        // stay live across a give, as upstream (`giveExpr` has no
        // `noConstraints`); the listing that follows prints them.  A
        // constraint the give itself leaves is still refused below (but for
        // `Cmd_autoOne`): it may be one this port fails to solve where
        // upstream solves it or fails.
        let live_before: std::collections::HashSet<agda_tc::monad::state::ConstraintId> =
            st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
        // A warning the give raises is `addWarning`'s: kept in
        // `stTCWarnings` (the listing that follows shows it) and, at a
        // highlighting level, printed at once by `highlightWarning` — in IO,
        // so even a `tryRefine` attempt that is then undone has printed it.
        // Neither is produced here.
        let warnings_before = st.warnings().len();
        let hl_on = self.give_hl_on;

        // `give_ref force ii given`, under `handleCommand`'s state restore:
        // everything is undone on failure.  `tryRefine`'s retries are each
        // under TCM's `catchError`, which restores the state too; only the
        // interaction point `appMeta` registers survives into the next try.
        let attempts = if matches!(mode, GiveRefine::Refine | GiveRefine::Intro) { 10 } else { 1 };
        // `BasicOps.refine` (issue #8197): the appended `?`s go at the right
        // margin of the *given expression's* range, which may extend past a
        // hole too small to hold it; the hole's range when it has none.
        let refine_range = {
            let er = agda_syntax::position::HasRange::range(&ae0);
            if matches!(er, Range::None) { rng.clone() } else { er }
        };
        let mut e = ae0.clone();
        let mut last_failure = String::new();
        // The last attempt's error was `ConversionError_ (ConversionError _ _
        // I.Pi{} _ _)`: the comparison's left-hand side is a function type.
        let mut last_pi_conversion = false;
        let mut elaborated: Option<agda_syntax::abstract_syntax::Expr> = None;
        let mut done: Option<(agda_tc::monad::state::UndoMark, agda_tc::monad::state::ReclaimMark)> =
            None;
        for n in (1..=attempts).rev() {
            let new_points: Vec<Range> = resume2.interaction_points[points_before..]
                .iter()
                .map(|p| p.range.clone())
                .collect();
            let mark = st.undo_mark();
            let watermark = st.reclaim_watermark();
            let attempt = |tc: &mut agda_tc::monad::base::Tc<'_>| -> agda_tc::monad::base::TCM<agda_tc::syntax_internal::TermId> {
                agda_tc::meta_vars::register_interaction_points(tc, &new_points);
                // `applyWhen elaborating (locallyTC eCurrentlyElaborating $
                // const True)`.
                let elaborating = matches!(mode, GiveRefine::ElaborateGive(_));
                let v = tc.scoped(
                    |env| {
                        if elaborating {
                            env.flags.set_currently_elaborating(true)
                        }
                    },
                    |tc| agda_tc::interaction::give::give_expr(tc, mi, &e, force),
                )?;
                if !force && mode != GiveRefine::AutoGive {
                    agda_tc::interaction::give::redo_checks(tc, tii.0)?;
                }
                Ok(v)
            };
            let result = attempt(&mut agda_tc::monad::base::Tc::new(st));
            if st.warnings().len() > warnings_before && (hl_on || result.is_ok()) {
                st.rollback(mark);
                st.truncate_interaction_points(points_before);
                return Err(refuse("a give that raises a warning (addWarning) is not ported"));
            }
            // A postponed problem (`UnBlock` on a `PostponedTypeCheckingProblem`)
            // is not a constraint this port fails to solve: the give woke a
            // problem the load left and it was postponed again
            // (`test/interaction/Issue1083`), or the given expression itself
            // was postponed, as upstream postpones it.
            let postponed = |c: &agda_tc::monad::state::ConstraintId| match &st.constraint(*c).constraint.value {
                agda_tc::monad::state::Constraint::UnBlock(m) => matches!(
                    st.meta(*m).instantiation,
                    agda_tc::monad::base::MetaInstantiation::PostponedTypeCheckingProblem(_)
                ),
                _ => false,
            };
            let live = st
                .sleeping_constraints()
                .filter(|c| st.constraint_is_live(*c) && !live_before.contains(c) && !postponed(c))
                .count();
            let failure = match result {
                // A refusal is not a type error: `tryRefine` must not retry
                // past a construct this port cannot check.
                Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    return Err(refuse(why));
                }
                // Anything but a type error escaping the check is this port's
                // own signal (a `PatternErr` upstream's `assign` would have
                // turned into a postponed constraint), not a reason upstream's
                // `tryRefine` would retry and end in "Cannot refine"
                // (`test/interaction/Issue488`).
                Err(e) if !matches!(e, agda_tc::monad::base::TCErr::TypeError(_)) => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    return Err(refuse(format!(
                        "a give whose check stopped with {} rather than a type error",
                        format!("{e:?}").chars().take(80).collect::<String>()
                    )));
                }
                // `give` (not `refine`, whose `tryRefine` ends in "Cannot
                // refine"): `handleErr` prints the error, its highlighting
                // computed in the state the check failed in, its body
                // rendered from a second check of the give
                // ([`give_error_failure`]) when the printer can; the state
                // is then restored (`handleCommand`'s `putTC oldState`).
                Err(err @ agda_tc::monad::base::TCErr::TypeError(_))
                    if matches!(mode, GiveRefine::Give | GiveRefine::ElaborateGive(_)) =>
                {
                    let first = (st.meta_count(), st.problem_supply());
                    let unsolved = agda_tc::interaction::highlighting::compute_unsolved_info_solving(st, Some(mi));
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    // A hole whose meta the load already solved: `giveExpr`
                    // compares the given term with the solution, and which
                    // solution this port's load found (and so which way round
                    // the comparison fails) is not known to be upstream's
                    // (`test/interaction/Issue7034` prints the two sides
                    // swapped).
                    if matches!(st.meta(mi).instantiation, agda_tc::monad::base::MetaInstantiation::InstV(_)) {
                        return Err(refuse(
                            "a give that fails at a hole whose meta the load already solved \
                             (the error's body is not rendered)",
                        ));
                    }
                    let r = give_error_failure(st, &err, first, self.state.opts, unsolved, &attempt);
                    st.truncate_interaction_points(points_before);
                    return Err(r);
                }
                Err(e) => {
                    // Read before the rollback below: the compared terms
                    // may have been made during this attempt.
                    last_pi_conversion = match &e {
                        agda_tc::monad::base::TCErr::TypeError(d) => match &d.kind {
                            agda_tc::monad::base::TypeError::UnequalTerms { lhs, .. }
                            | agda_tc::monad::base::TypeError::UnequalTypes { lhs, .. } => matches!(
                                st.terms.view(lhs.get()),
                                agda_tc::syntax_internal::Term::Pi(..)
                            ),
                            _ => false,
                        },
                        _ => false,
                    };
                    Some(format!(
                        "the type checker rejects it (the error, {}, is not rendered)",
                        match &e {
                            agda_tc::monad::base::TCErr::TypeError(d) => format!("{:?}", d.kind),
                            _ => format!("{e:?}"),
                        }
                        .chars()
                        .take(160)
                        .collect::<String>()
                    ))
                }
                Ok(_) if st.awake_constraint_count() > 0 => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    return Err(refuse("a give that leaves a constraint awake"));
                }
                // `giveExpr` has no `noConstraints`: a give whose check
                // leaves constraints succeeds, and the `Cmd_metas` listing
                // that follows prints them (`UnsolvedConstraints`).  Whether
                // that listing can be printed as upstream does is checked
                // here, on a copy of the printing state, so that a refusal
                // still undoes the give instead of following its answer.
                // A constraint the give itself leaves is refused: the
                // `Cmd_metas` listing that follows would print it, and where
                // this port leaves one upstream may solve it or fail.
                // `Cmd_autoOne` prints no listing after its give (`give
                // WithForce`, then `Resp_GiveAction` alone,
                // `InteractionTop.hs:676`), so its answer does not depend on
                // the constraints left.
                Ok(_) if live > 0 && mode != GiveRefine::AutoGive => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    return Err(refuse("a give that leaves a constraint unsolved"));
                }
                Ok(v) => {
                    // `B.elaborate_give norm`: the answer is the elaborated
                    // term, not the expression given.
                    if let GiveRefine::ElaborateGive(norm) = mode {
                        let r = agda_tc::interaction::goals::elaborated_give(
                            st,
                            mi,
                            v,
                            norm,
                            self.state.opts,
                            &mut self.state.print,
                        );
                        match r {
                            Ok(x) => {
                                // The points `ePrintMetasBare` registered
                                // while reifying the answer are new points of
                                // this give (`mis' List.\\ mis`).
                                while resume2.interaction_points.len() < st.interaction_point_count() {
                                    resume2.interaction_points.push(
                                        agda_syntax::scope::monad::ScopeInteractionPoint { range: Range::None },
                                    );
                                }
                                elaborated = Some(x)
                            }
                            Err(err) => {
                                st.rollback(mark);
                                st.truncate_interaction_points(points_before);
                                return Err(refuse(match err {
                                    agda_tc::monad::base::TCErr::NotImplemented(why) => {
                                        format!("printing the elaborated term needs {why}")
                                    }
                                    e => format!("printing the elaborated term failed: {e:?}"),
                                }));
                            }
                        }
                    }
                    None
                }
            };
            match failure {
                None => {
                    done = Some((mark, watermark));
                    break;
                }
                Some(why) => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    last_failure = why;
                    if n > 1 {
                        // `appMeta e`.
                        e = app_meta(&mut resume2, &refine_range, &scope, e);
                    }
                }
            }
        }
        let Some((mark, watermark)) = done else {
            // `try 0 err e = interactionError $ CannotRefine $ case err of …`
            // (`BasicOps.hs:277-282`), rendered by `Errors.hs:1960` (`fsep $
            // pwords "Cannot refine" ++ pwords s`).  An `InteractionError`
            // carries no range.  `handleErr`'s highlighting is the unsolved
            // metas of the state every attempt was rolled back to (`try`'s
            // `catchError`), after `give_gen`'s `removeInteractionPoint ii`:
            // the hole is highlighted as an unsolved meta.
            if matches!(mode, GiveRefine::Refine) {
                let message = if last_pi_conversion {
                    "error: [Interaction.CannotRefine]\nCannot refine functions with 10 or more arguments"
                } else {
                    "error: [Interaction.CannotRefine]\nCannot refine"
                };
                let unsolved = agda_tc::interaction::highlighting::compute_unsolved_info_solving(st, Some(mi))
                    .map_err(refuse)?;
                return Err(CommandFailure::Error {
                    message: message.to_owned(),
                    jump_to: None,
                    highlighting: Some(unsolved),
                });
            }
            return Err(refuse(format!(
                "a {} that fails ({last_failure}; \"Cannot refine\" is not rendered)",
                if matches!(mode, GiveRefine::Refine | GiveRefine::Intro) { "refine" } else { "give" }
            )));
        };
        let ae = elaborated.unwrap_or(e);
        // `ce <- abstractToConcreteScope scope ae`.
        let ce = {
            let builtins = agda_tc::interaction::goals::a2c_builtins_of(st);
            let mut a2c = agda_tc::interaction::abs_to_con::AbsToCon::make_env(
                scope.clone(),
                Vec::new(),
                builtins,
                self.state.opts.unicode,
                &mut self.state.print.concrete_names,
            );
            if self.state.opts.print_pattern_synonyms {
                a2c.set_pattern_syns(&st.pattern_syns);
            }
            a2c.hidden_argument_puns = self.state.opts.hidden_argument_puns;
            a2c.expr(&ae)
        };
        let ce = match ce {
            Ok(ce) => ce,
            Err(err) => {
                // The give succeeded, but its answer cannot be printed: undo
                // it, as a failed command would be.
                st.rollback(mark);
                st.truncate_interaction_points(points_before);
                return Err(refuse(match err {
                    agda_tc::monad::base::TCErr::NotImplemented(why) => format!(
                        "printing the given expression back (abstractToConcrete) needs {why}"
                    ),
                    _ => "printing the given expression back (abstractToConcrete) failed".to_owned(),
                }));
            }
        };
        // `literally = (giveRefine == Give || giveRefine == Refine) && ae ==
        // ae0 && rng /= noRange`, `rng` the synced one (`syncInteractionRange`):
        // empty only for a hole `ePrintMetasBare` registered.
        let literally = matches!(mode, GiveRefine::Give | GiveRefine::Refine)
            && expr_eq(&ae, &ae0)
            && !matches!(rng, Range::None);
        // `when literally $ do l <- viewTC eHighlightingLevel; when (l /=
        // None) $ …`, in the state the give left (the disambiguations it
        // stored), before anything is committed: a refusal here still
        // undoes the give.
        let highlighting = if literally && hl_on {
            let ctx = self.give_hl.clone();
            match give_highlighting(st, ctx.as_ref(), &rng, s.trim(), &ae) {
                Ok(h) => Some(h),
                Err(why) => {
                    st.rollback(mark);
                    st.truncate_interaction_points(points_before);
                    return Err(refuse(why));
                }
            }
        } else {
            None
        };
        st.commit(mark);
        st.promote_since(&watermark);
        if set_range {
            let r = st.side.intern_range(rng.clone());
            st.set_interaction_point_range(tii, r);
        }
        // `removeInteractionPoint ii`.
        st.solve_interaction_point(tii);
        self.state.scope = Some(Box::new(resume2.clone()));
        // The new points, sorted by range.
        let mut new_points: Vec<(Range, u32)> = resume2.interaction_points[points_before..]
            .iter()
            .enumerate()
            .map(|(k, p)| (p.range.clone(), (points_before + k) as u32))
            .collect();
        new_points.sort_by(|a, b| a.0.cmp(&b.0));
        let result = if literally {
            // `mkNewTxt True C.Paren{} = Give_Paren; mkNewTxt True _ =
            // Give_NoParen`.
            if matches!(ce, agda_syntax::concrete::Expr::Paren(..)) {
                GiveResult::Give_Paren
            } else {
                GiveResult::Give_NoParen
            }
        } else {
            // `mkNewTxt False ce = Give_String $ prettyShow ce`.
            GiveResult::Give_String(agda_syntax::common::pretty::render(
                &agda_syntax::common::pretty::Pretty::pretty(&ce),
            ))
        };
        Ok(GiveOutcome {
            result,
            new_points: new_points
                .into_iter()
                .map(|(_, i)| InteractionId(i as _))
                .collect(),
            highlighting,
        })
    }
}

/// `give_gen`'s highlighting of a literal give (`InteractionTop.hs:1069`):
///
/// ```haskell
/// printHighlightingInfo KeepHighlighting =<< generateTokenInfoFromString rng s
/// highlightExpr ae
/// ```
///
/// `highlightExpr e` is `generateAndPrintSyntaxInfo decl Full True` of the
/// dummy `A.Axiom OtherDefName (mkDefInfo dummy noFixity' PublicAccess
/// ConcreteDef (getRange e)) defaultArgInfo Nothing [dummy] e`, under
/// `eImportStack = []` and `eHighlightingLevel = NonInteractive`, so it
/// always prints.  Its `curTokens` (the `stTokens` inside the expression)
/// are empty: a finished load leaves `stTokens` empty (`Imports.hs:1487`),
/// each `generateAndPrintSyntaxInfo … True` keeps only what lies outside,
/// and the one other writer, a `ParseWarning`'s `highlightWarning`, is a
/// warning this port refuses.
fn give_highlighting(
    st: &mut agda_tc::monad::state::TCState,
    ctx: Option<&GiveHlContext>,
    rng: &Range,
    s: &str,
    ae: &a::Expr,
) -> Result<agda_driver::interaction::interaction_top::GiveHighlighting, String> {
    use agda_syntax::abstract_syntax::name::MkName;
    use agda_tc::interaction::highlighting::{generate_syntax_info, HighlightLog, HlLevel};
    let Some(ctx) = ctx else {
        return Err("highlighting a give against a load that logged no highlighting".into());
    };
    // `generateTokenInfoFromString rng s`: `parsePosString tokensParser p s`
    // from `p = rStart rng`, comments kept, in the normal lex state.
    let Some(start) = rng.start() else {
        return Err("highlighting a give whose range has no start".into());
    };
    let mut lexer = agda_syntax::parser::lexer::Lexer::new_expression(
        rng.file(),
        s,
        agda_syntax::parser::monad::ParseFlags { keep_comments: true },
    );
    lexer.state.pos = start;
    lexer.state.last_pos = start;
    let (tokens, warnings) = agda_syntax::parser::grammar::tokens_parser_with_warnings(lexer);
    if !warnings.is_empty() {
        return Err("highlighting a give whose string raises a parse warning is not ported".into());
    }
    let Ok(tokens) = tokens else {
        return Err("highlighting a give whose string does not lex".into());
    };
    let tokens = agda_driver::interaction::highlighting::generate::token_highlighting(&tokens);

    // `highlightExpr ae`.
    let dummy = "dummy".mk_name_(agda_syntax::common::NameId::new(
        0,
        agda_syntax::top_level_module_name::ModuleNameHash::NONE,
    ));
    let info: a::DefInfo = agda_syntax::info::DefInfo::new(
        dummy.clone(),
        Default::default(),
        agda_syntax::common::Access::PublicAccess,
        agda_syntax::common::IsAbstract::ConcreteDef,
        agda_syntax::position::HasRange::range(ae),
    );
    let decl = a::Declaration::Axiom(Box::new(a::decl::Axiom {
        kind: agda_syntax::abstract_syntax::name::KindOfName::OtherDefName,
        info,
        arg_info: agda_syntax::common::default_arg_info(),
        polarities: None,
        name: dummy.qualify_(),
        ty: ae.clone(),
    }));
    let Some(display) = st.display.as_deref_mut() else {
        return Err("highlighting a give in a state with no display sites".into());
    };
    let saved = display.highlight.replace(Box::new(HighlightLog {
        active: true,
        top: Some(ctx.top.clone()),
        file_modules: ctx.file_modules.clone(),
        ..HighlightLog::default()
    }));
    {
        let mut tc = agda_tc::monad::base::Tc::new(st);
        generate_syntax_info(&mut tc, &decl, HlLevel::Full);
    }
    let log = st
        .display
        .as_deref_mut()
        .and_then(|d| std::mem::replace(&mut d.highlight, saved))
        .map(|l| *l)
        .unwrap_or_default();
    if let Some(why) = log.refused {
        return Err(why);
    }
    // `null $ getRange decl`: no event and nothing printed.
    let syntax = match log.events.as_slice() {
        [] => Vec::new(),
        [ev] if ev.warning.is_none() => ev.builder.clone(),
        _ => return Err("highlighting a give logged more than its one declaration".into()),
    };
    // Every definition site must name a module whose source is known
    // (`topLevelModuleFilePath` is total upstream).
    for (r, m) in &syntax {
        if r.intervals().is_empty() {
            continue;
        }
        if let Some(d) = &m.definition_site {
            if !log.module_paths.iter().any(|(m2, _)| *m2 == d.module) {
                return Err(format!("no source file for module {}", d.module));
            }
        }
    }
    Ok(agda_driver::interaction::interaction_top::GiveHighlighting {
        tokens,
        syntax,
        module_paths: log.module_paths,
    })
}

/// `ae == ae0`.  `A.Expr`'s `Eq` ignores ranges and scope annotations, which
/// is what the comparison relies on; the only way the two differ here is the
/// arguments `appMeta` appended.
fn expr_eq(x: &a::Expr, y: &a::Expr) -> bool {
    x == y
}

/// `appMeta e` (`BasicOps.refine`): apply `e` to a fresh `?`, registered at
/// the right margin of the hole's range so that it numbers last (issue 841),
/// beta-reducing when `e` is a lambda whose variable is used at most once
/// (`smartApp`).
fn app_meta(
    resume: &mut agda_syntax::scope::monad::ScopeResume,
    r: &Range,
    scope: &std::rc::Rc<agda_syntax::scope::base::ScopeInfo>,
    e: a::Expr,
) -> a::Expr {
    use agda_syntax::abstract_syntax::views::ExprLike;
    let rng = r.right_margin();
    // `registerInteractionPoint False rng Nothing`: a new point, never
    // merged with one at the same range.
    let ii = InteractionId(resume.interaction_points.len() as _);
    resume
        .interaction_points
        .push(agda_syntax::scope::monad::ScopeInteractionPoint { range: rng.clone() });
    // `metaScope = set scopePrecedence [argumentCtx_] scope`.
    let mut sc = (**scope).clone();
    sc.precedence = agda_syntax::fixity::PrecedenceStack::new()
        .pushed(agda_syntax::fixity::Precedence::ARGUMENT_CTX);
    let meta_var = a::Expr::QuestionMark(Box::new(a::expr::QuestionMark {
        info: agda_syntax::info::MetaInfo {
            range: rng,
            scope: sc,
            number: None,
            suggestion: None,
            kind: agda_syntax::info::MetaKind::UnificationMeta,
        },
        id: ii,
    }));
    // `smartApp defaultAppInfo_ e (defaultNamedArg metaVar)`.
    if let Some((x, body)) = lam_view(&e) {
        let mut count = 0usize;
        body.fold_expr(&mut |s| {
            if let a::Expr::Var(y) = s {
                if y.id == x.id {
                    count += 1;
                }
            }
        });
        if count < 2 {
            let arg = meta_var.clone();
            return body.map_expr(&mut |s| match s {
                a::Expr::Var(y) if y.id == x.id => arg.clone(),
                s => s,
            });
        }
    }
    // `defaultAppInfo range`.
    let info = agda_syntax::info::default_app_info(r.clone());
    a::Expr::App(Box::new(a::expr::App {
        info,
        fun: e,
        arg: agda_syntax::common::default_named_arg(meta_var),
    }))
}

/// `smartApp`'s `lamView` (on `unScope e`): the first binder of a lambda and
/// what is left of it.
fn lam_view(e: &a::Expr) -> Option<(a::name::Name, a::Expr)> {
    let mut e = e;
    while let a::Expr::ScopedExpr(s) = e {
        e = &s.expr;
    }
    let a::Expr::Lam(l) = e else { return None };
    match &l.binding {
        a::LamBinding::DomainFree(df) => {
            Some((df.binder.thing.thing.name.0.clone(), l.body.clone()))
        }
        a::LamBinding::DomainFull(tb) => match &**tb {
            a::TypedBinding::TBind(t) => {
                let x = t.names.head().thing.thing.name.0.clone();
                let rest: Vec<_> = t.names.tail().to_vec();
                match agda_utils::List1::from_vec(rest) {
                    None => Some((x, l.body.clone())),
                    Some(xs) => {
                        let mut t2 = (**t).clone();
                        t2.names = xs;
                        Some((
                            x,
                            a::Expr::Lam(Box::new(a::expr::Lam {
                                info: l.info.clone(),
                                binding: a::LamBinding::DomainFull(Box::new(
                                    a::TypedBinding::TBind(Box::new(t2)),
                                )),
                                body: l.body.clone(),
                            })),
                        ))
                    }
                }
            }
            a::TypedBinding::TLet(_) => None,
        },
    }
}

/// The module a load answered from its interface
/// (`crate::pipeline::take_replayed`): upstream's state after
/// `mergeInterface`, which this port has only by checking the module.  The
/// check is made when a command first needs the state, and every command
/// is then [`Loaded`]'s; until then, only what the interface recorded is
/// answered (the printing options, the files of the load).  A check that
/// does not succeed leaves every command refusing.
pub struct Deferred {
    build: Option<Box<dyn FnOnce() -> Option<Loaded>>>,
    inner: Option<Loaded>,
    /// `(optShowImplicit, optShowIrrelevant)`, as set or as the module's
    /// options say.
    show: (bool, bool),
    give_hl_on: bool,
    files: Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, agda_utils::AbsolutePath)>,
    /// The warnings the load listed, which an error lists too until the
    /// module is checked for its state.
    warnings: Vec<String>,
}

impl Deferred {
    pub fn new(
        build: Box<dyn FnOnce() -> Option<Loaded>>,
        show: (bool, bool),
        files: Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, agda_utils::AbsolutePath)>,
        warnings: Vec<String>,
    ) -> Deferred {
        Deferred { build: Some(build), inner: None, show, give_hl_on: false, files, warnings }
    }

    fn force(&mut self) -> Result<&mut Loaded, CommandFailure> {
        if let Some(build) = self.build.take() {
            self.inner = build();
            if let Some(l) = self.inner.as_mut() {
                l.set_print_flags(self.show.0, self.show.1);
                l.set_give_highlighting(self.give_hl_on);
            }
        }
        self.inner.as_mut().ok_or_else(|| {
            refuse(
                "the load was answered from the module's interface, and checking the module \
                 for the state this command needs did not succeed",
            )
        })
    }
}

impl LoadedModule for Deferred {
    fn pragma_status(&self) -> Option<(bool, bool)> {
        Some(self.show)
    }

    fn set_print_flags(&mut self, show_implicit: bool, show_irrelevant: bool) {
        self.show = (show_implicit, show_irrelevant);
        if let Some(l) = self.inner.as_mut() {
            l.set_print_flags(show_implicit, show_irrelevant);
        }
    }

    fn set_give_highlighting(&mut self, on: bool) -> bool {
        self.give_hl_on = on;
        match self.inner.as_mut() {
            Some(l) => l.set_give_highlighting(on),
            None => true,
        }
    }

    fn module_files(
        &self,
    ) -> Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, agda_utils::AbsolutePath)> {
        match &self.inner {
            Some(l) => l.module_files(),
            None => self.files.clone(),
        }
    }

    fn metas(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
    ) -> Result<(Vec<agda_syntax::common::pretty::AnnText>, Vec<String>, Vec<String>), CommandFailure> {
        self.force()?.metas(norm)
    }

    fn error_warnings(&mut self) -> Result<Vec<String>, String> {
        match self.inner.as_mut() {
            Some(l) => l.error_warnings(),
            None => Ok(self.warnings.clone()),
        }
    }

    fn json_goals(&mut self) -> Result<Vec<(InteractionId, String)>, String> {
        match self.force() {
            Ok(l) => l.json_goals(),
            Err(_) => Err("the module was answered from its interface and could not be checked".into()),
        }
    }

    fn interaction_point_range(&self, ii: InteractionId) -> Option<Range> {
        self.inner.as_ref().and_then(|l| l.interaction_point_range(ii))
    }

    fn solve(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        only: Option<InteractionId>,
    ) -> Result<Vec<(InteractionId, agda_syntax::concrete::Expr)>, CommandFailure> {
        self.force()?.solve(norm, only)
    }

    fn constraints(&mut self, norm: agda_driver::interaction::base::Rewrite) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        self.force()?.constraints(norm)
    }

    fn elaborate_give(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure> {
        self.force()?.elaborate_give(norm, ii, rng, s)
    }

    fn give(&mut self, ii: InteractionId, rng: &Range, s: &str, force: bool) -> Result<GiveOutcome, CommandFailure> {
        self.force()?.give(ii, rng, s, force)
    }

    fn refine(&mut self, ii: InteractionId, rng: &Range, s: &str) -> Result<GiveOutcome, CommandFailure> {
        self.force()?.refine(ii, rng, s)
    }

    fn intro_tactic(&mut self, ii: InteractionId, pm_lambda: bool) -> Result<Vec<String>, CommandFailure> {
        self.force()?.intro_tactic(ii, pm_lambda)
    }

    fn auto_one(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<agda_driver::interaction::interaction_top::AutoOutcome, CommandFailure> {
        self.force()?.auto_one(norm, ii, rng, s)
    }

    fn auto_all(
        &mut self,
        norm: agda_driver::interaction::base::Rewrite,
    ) -> Result<Vec<(InteractionId, String)>, CommandFailure> {
        self.force()?.auto_all(norm)
    }

    fn intro_give(&mut self, ii: InteractionId, rng: &Range, s: &str) -> Result<GiveOutcome, CommandFailure> {
        self.force()?.intro_give(ii, rng, s)
    }

    fn make_case(
        &mut self,
        ii: InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<(agda_driver::interaction::response::MakeCaseVariant, Vec<String>), CommandFailure> {
        self.force()?.make_case(ii, rng, s)
    }

    fn toplevel(&mut self, q: &TopQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        self.force()?.toplevel(q)
    }

    fn goal_display(&mut self, q: &GoalQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        self.force()?.goal_display(q)
    }
}
