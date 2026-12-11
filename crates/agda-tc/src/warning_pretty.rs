//! Rendering the body and the call frame of a warning whose text names
//! something in scope, as `prettyWarning` (`TypeChecking/Pretty/Warning.hs`)
//! and `prettyTCM (envCall)` (`TypeChecking/Pretty/Call.hs`) do.
//!
//! # When the words are available
//!
//! Upstream renders a warning where it is raised (`warning'_`,
//! `Warnings.hs:100`), in the scope `getScope` answers there, and so does
//! this port: a raise site asks [`printing_scope`] for it and prints.  There
//! is one type check; nothing is rendered after the fact.
//!
//! The scope annotations of a batch run are slim
//! (`agda_syntax::scope::monad::ScopeM::snapshot`: whole ones cost every
//! file time and memory, and nearly no file prints in one), so the whole
//! scope of the raise site is not at hand.  It is fetched on demand
//! ([`TCState::whole_scope`](crate::monad::state::TCState::whole_scope)):
//! the first enabled warning of the checked file that names something has
//! the file scope checked once more, collecting the whole scope behind
//! every annotation, and each annotation's number finds its own.  A file
//! that raises no such warning pays nothing; one that does pays a scope
//! check, never a type check.
//!
//! A warning raised in an import has no scope to spell a name in (and is
//! never printed).  Such a warning, and one whose term or clause the
//! printers refuse, is raised **deferred** ([`TCWarning::deferred`]): it
//! counts as raised and is printed without its frame, or not at all if it
//! has no body either.
//!
//! A part printed through `reify` and `abstractToConcrete` is marked
//! ([`PrintedTerms`]): whether the printer honours the load is known only
//! when the load ends, and the driver takes the part back if it does not.
//!
//! The rule for everything in here: a warning is printed word for word as
//! `agda` prints it, or not at all.

use std::rc::Rc;

use agda_syntax::common::pretty::{fsep, pwords, render, text, Doc, Pretty};
use agda_syntax::scope::base::{AllowAmbiguousNames, ScopeInfo};

use crate::monad::base::Tc;
use crate::monad::state::{PrintedTerms, TCWarning};
use crate::rules::lhs::left_inverse::NoLeftInv;
use crate::rules::lhs::unify::StepWhy;
use crate::monad::base::RangeId;
use crate::syntax_internal::{QNameId, Type};
use agda_syntax::abstract_syntax as a;

/// The scope `getScope` answers here, to print the warning `name` in: the
/// one `setScope` installed last.  `None` before any, in an imported
/// module, and for a warning that is switched off (nothing of it is
/// printed, and the scope may cost a scope check to get:
/// [`TCState::whole_scope`](crate::monad::state::TCState::whole_scope)).
pub fn printing_scope(tc: &Tc<'_>, name: &'static str) -> Option<Rc<ScopeInfo>> {
    let whole;
    let scope = match tc.st.display.as_deref().filter(|d| !d.batch) {
        // An interaction load, or a run that renders an error body: the
        // scopes it records, from the loaded module's own declarations on.
        Some(d) => d.scope(d.current)?,
        None => {
            if tc.st.printing.enabled.as_ref().is_some_and(|on| !on(name)) {
                return None;
            }
            // An imported module's slim annotation: its warnings are not
            // printed, so its whole scope is not fetched for one.
            if tc.st.printing.whole_scopes_of_import && tc.st.scope_qualified.is_none() {
                return None;
            }
            whole = tc.st.whole_scope()?;
            &whole
        }
    };
    // `everythingInScope` looks the current module and its parents up, and
    // a slim snapshot has none of them (`error_pretty::site_env`).
    let has = |m: &agda_syntax::abstract_syntax::name::ModuleName| scope.modules.get(m).is_some();
    if !has(&scope.current) || !scope.modules.get(&scope.current).is_some_and(|s| s.parents.iter().all(has)) {
        return None;
    }
    Some(scope.clone())
}

/// `prettyTCM x` for a `QName` that has a concrete name in `scope`:
/// `C.Ident <$> lookupQName AmbiguousConProjs x`
/// (`AbstractToConcrete.hs`), the first inverse-scope spelling that no local
/// variable of the scope shadows.  `None` for a name with no such spelling,
/// whose out-of-scope form this port does not reproduce.
pub fn qname_in_scope(tc: &Tc<'_>, scope: &ScopeInfo, q: QNameId) -> Option<String> {
    qname_cq_in_scope(tc, scope, q).map(|y| render(&y.pretty()))
}

/// [`qname_in_scope`], the concrete name itself.
fn qname_cq_in_scope(tc: &Tc<'_>, scope: &ScopeInfo, q: QNameId) -> Option<agda_syntax::concrete::QName> {
    let x = tc.st.terms.qname(q).clone();
    for y in scope.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousConProjs, &x) {
        match &y {
            agda_syntax::concrete::QName::Qual(..) => return Some(y),
            agda_syntax::concrete::QName::QName(c) => {
                // `lookupNameInScope y`: a local of another identity shadows it.
                if scope.locals.iter().any(|(l, v)| l == c && v.var.id != x.name.id) {
                    continue;
                }
                return Some(y);
            }
        }
    }
    None
}

/// `fsep $ pwords "when checking the definition of" ++ [prettyTCM f]`
/// (`Pretty/Call.hs`, `CheckFunDefCall`, `CheckRecDef`, `CheckDataDef`),
/// `f` spelled `printed`: the text as this port has always printed it, its
/// regions noted ([`agda_syntax::common::pretty::note_annotations`]) when
/// the document lays out to that text.
pub fn definition_context(st: &crate::monad::state::TCState, f: QNameId, printed: &str) -> String {
    let s = format!("when checking the definition of {printed}");
    let mut ws = pwords("when checking the definition of");
    ws.push(crate::interaction::abs_to_con::pretty_tcm_qname_st(st, f, text(printed)));
    let t = agda_syntax::common::pretty::AnnText::of_doc(&fsep(ws));
    if t.text == s {
        agda_syntax::common::pretty::note_annotations(&t);
    }
    s
}

/// `prettyTCM q` (`instance PrettyTCM QName`) of a name spelled as
/// [`qname_in_scope`] spells it.
///
/// `definedAt (nameBindingSite x)`: a name read from an interface has no
/// binding site in this port, and takes the one of the scope's copy of it
/// that the spelling found, as the term printer does
/// (`AbsToCon::def_name_aspects`): only when the copy is the same name,
/// not renamed on the way.
pub fn qname_doc_in_scope(tc: &Tc<'_>, scope: &ScopeInfo, q: QNameId) -> Option<Doc> {
    let y = qname_cq_in_scope(tc, scope, q)?;
    let n = render(&y.pretty());
    let x = &tc.st.terms.qname(q).name;
    if x.binding_site.is_none() && y.unqualify().to_string() == x.concrete.to_string() {
        let found: Vec<agda_syntax::abstract_syntax::name::AbstractName> = scope.scope_lookup(&y);
        if let Some(a) = found.iter().find(|a| a.name.name.id == x.id && !a.name.name.binding_site.is_none()) {
            let files = crate::interaction::abs_to_con::message_def_site_files();
            let mut st_name = tc.st.terms.qname(q).clone();
            st_name.name.binding_site = a.name.name.binding_site.clone();
            let d = match tc.st.def_id(q).and_then(|d| tc.st.definition(d)) {
                Some(def) => agda_syntax::common::pretty::hl_name_kind(
                    crate::interaction::highlighting::defn_to_name_kind_st(tc.st, &def.the_def),
                    text(n),
                ),
                None => text(n),
            };
            return Some(crate::interaction::abs_to_con::defined_at_in(d, &st_name.name.binding_site, files.as_ref()));
        }
    }
    Some(crate::interaction::abs_to_con::pretty_tcm_qname(tc, q, text(n)))
}

/// `explainStep` (`Unify/LeftInverse.hs:476`).
fn explain_step(tc: &Tc<'_>, scope: &ScopeInfo, s: StepWhy) -> Option<Doc> {
    Some(match s {
        StepWhy::Injectivity(c) => {
            let name = tc.st.terms.con_head(c).name;
            text(format!(
                "injectivity of the data constructor {}",
                qname_in_scope(tc, scope, name)?
            ))
        }
        StepWhy::Deletion => text("the K rule"),
        StepWhy::Conflict => text("the disjointness of data constructors"),
        StepWhy::LitConflict => text("the disjointness of literal values"),
        StepWhy::Cycle => text("the impossibility of cyclic values"),
        StepWhy::EtaExpandEquation => text("eta-expansion of equations"),
        StepWhy::SkipIrrelevantEquation => text("ignoring irrelevant equations"),
        StepWhy::StripSizeSuc => text("the injectivity of size successors"),
        StepWhy::TypeConInjectivity => text("injectivity of type constructors"),
    })
}

/// `instance PrettyTCM NoLeftInv` (`Unify/LeftInverse.hs:74`), for the
/// reasons whose text this port can print.
fn no_left_inv(tc: &Tc<'_>, scope: &ScopeInfo, why: &NoLeftInv) -> Option<Doc> {
    let comma = |d: Doc| d.beside(text(","));
    Some(match why {
        NoLeftInv::UnsupportedYet(s) => {
            let mut ws = pwords("It relies on");
            ws.push(comma(explain_step(tc, scope, *s)?));
            ws.extend(pwords("which is not yet supported"));
            fsep(ws)
        }
        NoLeftInv::Illegal(s) => {
            let mut ws = pwords("It relies on");
            ws.push(comma(explain_step(tc, scope, *s)?));
            ws.extend(pwords("which is incompatible with"));
            ws.push(text("Cubical Agda"));
            fsep(ws)
        }
        NoLeftInv::UnsupportedCxt => fsep(pwords(
            "it relies on higher-dimensional unification, which is not yet supported",
        )),
        // `The type T can not be transported`: the type is not kept, and
        // this port's transport may refuse where upstream's does not.
        NoLeftInv::CantTransport(_) | NoLeftInv::Port(_) => return None,
    })
}

/// `warning . UnsupportedIndexedMatch =<< prettyTCM x` (`Coverage.hs:1084`),
/// raised by `computeNeighbourhood` when the unifier's solution has no left
/// inverse under `--cubical-compatible`.
///
/// Raised only where the live `envCall` is known to be `checkFunDefS`'
/// `CheckFunDefCall` (`Rules/Def.hs:256`), i.e. from the coverage check of
/// the function being defined: the warning's range is then that call's
/// (`getRange (CheckFunDefCall i …) = getRange i`) and its frame `when
/// checking the definition of f` (`Pretty/Call.hs`).  A split made for
/// anything else (`isEmptyType` under a clause or an expression) has another
/// frame, and prints nothing here.
///
/// `Pretty/Warning.hs:211`:
///
/// ```haskell
/// UnsupportedIndexedMatch doc -> vcat
///   [ fsep (pwords "This clause uses pattern-matching features that are not yet supported by Cubical Agda,"
///        ++ pwords "the function to which it belongs will not compute when applied to transports.")
///   , ""
///   , "Reason:" <+> pure doc
///   , ""
///   ]
/// ```
pub(crate) fn unsupported_indexed_match(tc: &mut Tc<'_>, why: &NoLeftInv) {
    // Reasons with no text here are not counted either: whether upstream
    // has a `Left` at all for them is not known.
    if matches!(why, NoLeftInv::CantTransport(_) | NoLeftInv::Port(_)) {
        return;
    }
    let Some((f, range)) = tc.st.fun_def_call else {
        return;
    };
    if tc.st.covering_fun != Some(f) {
        return;
    }
    let rendered = printing_scope(tc, "UnsupportedIndexedMatch").and_then(|scope| {
        let reason = no_left_inv(tc, &scope, why)?;
        let fname = qname_in_scope(tc, &scope, f)?;
        let mut ws = pwords(
            "This clause uses pattern-matching features that are not yet supported by Cubical Agda,",
        );
        ws.extend(pwords(
            "the function to which it belongs will not compute when applied to transports.",
        ));
        let message = format!(
            "{}\n\n{}\n",
            render(&fsep(ws)),
            render(&text("Reason:").beside_sp(reason))
        );
        Some((message, definition_context(tc.st, f, &fname)))
    });
    let w = match rendered {
        Some((message, context)) => TCWarning {
            name: "UnsupportedIndexedMatch",
            range,
            message: message.into(),
            context: Some(context.into()),
            deferred: false,
            terms: PrintedTerms::No,
        },
        None => TCWarning {
            name: "UnsupportedIndexedMatch",
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/* -------------------------------------------------------------------------- */
/* The CheckClause frame                                                      */
/* -------------------------------------------------------------------------- */

/// `CheckClause t cl` as `traceCall` closes over it (`Rules/Def.hs:776`):
/// the type, the clause, and the site (context, names, scope) of the call.
/// Kept in [`PrintSites::clause_call`](crate::monad::state::PrintSites)
/// for the dynamic extent of `checkClause`.
#[derive(Debug)]
pub struct ClauseCall {
    pub site: crate::error_pretty::PrintSite,
    pub ty: Type,
    /// The clause, without its `where` declarations (which make the printer
    /// refuse, and can be a whole module).
    pub clause: a::SpineClause,
    /// Did it have `where` declarations?
    pub has_where: bool,
}

/// `traceCall (CheckClause t c)`, as far as a warning's frame reads it: the
/// previous call, to hand back to [`leave_clause`].  `None`, and nothing
/// recorded, where no term is printed (an imported module, a printing option
/// the printer does not honour).
pub fn enter_clause(tc: &mut Tc<'_>, t: Type, c: &a::SpineClause) -> Option<Option<Rc<ClauseCall>>> {
    tc.st.printing.print_opts?;
    let call = Rc::new(ClauseCall {
        site: crate::error_pretty::current_site(tc),
        ty: t,
        clause: a::SpineClause {
            lhs: c.lhs.clone(),
            stripped_pats: Box::new([]),
            rhs: c.rhs.clone(),
            where_decls: a::no_where_decls(),
            catchall: c.catchall.clone(),
        },
        has_where: c.where_decls.decls.is_some(),
    });
    Some(std::mem::replace(&mut tc.st.printing.clause_call, Some(call)))
}

/// The end of [`enter_clause`]'s extent.
pub fn leave_clause(tc: &mut Tc<'_>, saved: Option<Option<Rc<ClauseCall>>>) {
    if let Some(saved) = saved {
        tc.st.printing.clause_call = saved;
    }
}

/// `prettyTCM (CheckClause t cl)`, for a warning raised where that call is
/// the innermost interesting one: `when checking that the clause cl has
/// type t` (`Pretty/Call.hs:47`).  `None` where no term is printed, or the
/// printers refuse the clause or its type.
pub fn check_clause_frame(tc: &mut Tc<'_>) -> Option<String> {
    let call = tc.st.printing.clause_call.clone()?;
    let opts = tc.st.printing.print_opts?;
    let top = tc.st.printing.top_module;
    if call.has_where {
        debug("the clause has where declarations");
        return None;
    }
    match crate::error_pretty::clause_frame(tc.st, top, &call.site, &call.clause, call.ty.term, opts) {
        Ok(s) => Some(s),
        Err(why) => {
            debug(why);
            None
        }
    }
}

/// `warning $ PatternShadowsConstructor (nameConcrete x) c`
/// (`Rules/LHS.hs:371`), at the variable's range `range`:
///
/// ```haskell
/// PatternShadowsConstructor x c -> fsep $
///   pwords "The pattern variable" ++ [prettyTCM x] ++
///   pwords "has the same name as the constructor" ++ [prettyTCM c]
/// ```
///
/// (`Pretty/Warning.hs:696`.)  The innermost call is `CheckLHS lhs`
/// (`Rules/LHS.hs:725`) when `clause`, the left-hand side being the live
/// clause's; a let pattern's call is not printed here.  Deferred when no
/// scope spells `c` or the frame is refused.
pub(crate) fn pattern_shadows_constructor(
    tc: &mut Tc<'_>,
    x: &agda_syntax::concrete::Name,
    c: QNameId,
    range: RangeId,
    clause: bool,
) {
    let name = "PatternShadowsConstructor";
    let on = tc.st.printing.enabled.as_ref().is_none_or(|on| on(name));
    let rendered = if on && clause {
        (|| {
            let call = tc.st.printing.clause_call.clone()?;
            let opts = tc.st.printing.print_opts?;
            let top = tc.st.printing.top_module;
            let scope = printing_scope(tc, name)?;
            let cn = qname_in_scope(tc, &scope, c)?;
            let frame = match crate::error_pretty::lhs_frame(tc.st, top, &call.site, &call.clause.lhs, opts) {
                Ok(s) => s,
                Err(why) => {
                    debug(why);
                    return None;
                }
            };
            let mut ws = pwords("The pattern variable");
            ws.push(x.pretty());
            ws.extend(pwords("has the same name as the constructor"));
            ws.push(text(cn));
            Some((render(&fsep(ws)), frame))
        })()
    } else {
        None
    };
    let w = match rendered {
        Some((message, frame)) => TCWarning {
            name,
            range,
            message: message.into(),
            context: Some(frame.into()),
            deferred: false,
            terms: PrintedTerms::Frame,
        },
        None => TCWarning {
            name,
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/// `RAGDA_WARNING_DEBUG`: why a warning was left deferred.
fn debug(why: &str) {
    if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
        eprintln!("warning_pretty: not rendered: {why}");
    }
}

/// Raise a warning whose innermost interesting call is the live
/// `CheckClause`: `message` with the clause frame when it can be printed,
/// deferred otherwise (see the module documentation).
pub fn warn_in_clause(tc: &mut Tc<'_>, name: &'static str, range: RangeId, message: Option<String>) {
    // A warning that is switched off prints nothing: no frame is rendered
    // for it (which could take a scope check, `TCState::whole_scope`).
    let on = tc.st.printing.enabled.as_ref().is_none_or(|on| on(name));
    let frame = if on { check_clause_frame(tc) } else { None };
    let w = match (message, frame) {
        (Some(message), Some(frame)) => TCWarning {
            name,
            range,
            message: message.into(),
            context: Some(frame.into()),
            deferred: false,
            terms: PrintedTerms::Frame,
        },
        // Not rendered: the body alone, with no frame, is what is printed
        // (`agda-cli`'s `on_success`).
        (message, _) => TCWarning {
            name,
            range,
            message: message.unwrap_or_default().into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/// `warning $ TooManyPolarities x occs` (`Rules/Decl.hs:689`), at the
/// current range (the postulate's), with no frame:
///
/// ```haskell
/// TooManyPolarities x occs -> fsep $
///   [prettyTCM $ length occs] ++
///   pwords "too many polarities given in the POLARITY pragma for" ++
///   [prettyTCM x]
/// ```
///
/// (`Pretty/Warning.hs:811`.)  Deferred when no scope spells `x`.
pub(crate) fn too_many_polarities(tc: &mut Tc<'_>, x: QNameId, surplus: usize) {
    // `envRange`: the innermost traced range, the postulate's here.  With
    // a range this port does not compute, nothing is printed.
    let known = tc.env_range().ok();
    let name = match &known {
        Some(_) => printing_scope(tc, "TooManyPolarities").and_then(|scope| qname_in_scope(tc, &scope, x)),
        None => None,
    };
    let range = known.map_or(RangeId::NONE, |r| tc.st.side.intern_range(r));
    let w = match name {
        Some(name) => TCWarning {
            name: "TooManyPolarities",
            range,
            message: format!("{surplus} too many polarities given in the POLARITY pragma for {name}").into(),
            context: None,
            deferred: false,
            terms: PrintedTerms::No,
        },
        None => TCWarning {
            name: "TooManyPolarities",
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/* -------------------------------------------------------------------------- */
/* The CheckPragma frame                                                      */
/* -------------------------------------------------------------------------- */

/// `prettyTCM (CheckPragma _ p)` (`Pretty/Call.hs:155`):
///
/// ```haskell
/// CheckPragma _ p ->
///   fsep $ pwords "when checking the pragma"
///          ++ [prettyA $ RangeAndPragma noRange p]
/// ```
///
/// for a pragma that names one definition `x`: `toConcrete` spells `x` as
/// the scope has it (`AbstractToConcrete.hs:1398`), and the concrete pragma
/// prints on one line (`hsep`, `Concrete/Pretty.hs`), which `pragma` builds
/// around the name.  `None` when no scope spells the name.
pub(crate) fn pragma_frame(
    tc: &Tc<'_>,
    warning: &'static str,
    x: QNameId,
    pragma: impl FnOnce(&str) -> String,
) -> Option<String> {
    pragma_frame_doc(tc, warning, x, |n| text(pragma(n))).map(|d| render(&d))
}

/// [`pragma_frame`]'s document, `pragma` the concrete pragma's.
pub(crate) fn pragma_frame_doc(
    tc: &Tc<'_>,
    warning: &'static str,
    x: QNameId,
    pragma: impl FnOnce(&str) -> Doc,
) -> Option<Doc> {
    let scope = printing_scope(tc, warning)?;
    let name = qname_in_scope(tc, &scope, x)?;
    let mut ws = pwords("when checking the pragma");
    ws.push(pragma(&name));
    Some(fsep(ws))
}

/// `pretty (BuiltinPragma _ b x) = hsep [ hlKeyword "BUILTIN", hlPragma
/// (text (rangedThing b)), pretty x ]` (`Concrete/Pretty.hs:560`), `x`
/// spelled `n`.
pub(crate) fn builtin_pragma_doc(b: &str, n: &str) -> Doc {
    use agda_syntax::common::pretty::{hl_keyword, hl_pragma, hsep};
    hsep([hl_keyword(text("BUILTIN")), hl_pragma(text(b)), text(n)])
}

/// `warning w` under `traceCall (CheckPragma r p)` (`Rules/Decl.hs:804`),
/// for a warning whose body `message` is already rendered: at the pragma's
/// range, with the frame [`pragma_frame`] prints.  Without the frame (no scope spells the
/// name) the body is printed alone.
pub(crate) fn warn_in_pragma(
    tc: &mut Tc<'_>,
    warning: &'static str,
    r: &agda_syntax::position::Range,
    message: &str,
    x: QNameId,
    pragma: impl FnOnce(&str) -> String,
) {
    let range = tc.st.side.intern_range(r.clone());
    let frame = pragma_frame(tc, warning, x, pragma);
    tc.st.warn(TCWarning {
        name: warning,
        range,
        message: message.into(),
        deferred: frame.is_none(),
        context: frame.map(Into::into),
        terms: PrintedTerms::No,
    });
}

/* -------------------------------------------------------------------------- */
/* The CheckExprCall frame                                                    */
/* -------------------------------------------------------------------------- */

/// Raise a warning whose innermost call is `CheckExprCall cmp e t`
/// (`checkExpr'`'s `traceCall`, `Rules/Term.hs`), traced here: `message` at
/// `range` with the frame `when checking that the expression e has type t`
/// (`Pretty/Call.hs:80`) when the printers print it, the body alone
/// otherwise (see the module documentation).
pub fn warn_in_expr(
    tc: &mut Tc<'_>,
    name: &'static str,
    range: RangeId,
    message: String,
    e: &a::Expr,
    t: Type,
) {
    let on = tc.st.printing.enabled.as_ref().is_none_or(|on| on(name));
    let frame = match (on, tc.st.printing.print_opts) {
        (true, Some(opts)) => {
            let site = crate::error_pretty::current_site(tc);
            let top = tc.st.printing.top_module;
            match crate::error_pretty::expr_frame(tc.st, top, &site, e, t.term, opts) {
                Ok(s) => Some(s),
                Err(why) => {
                    debug(why);
                    None
                }
            }
        }
        _ => None,
    };
    tc.st.warn(TCWarning {
        name,
        range,
        message: message.into(),
        deferred: frame.is_none(),
        terms: if frame.is_some() { PrintedTerms::Frame } else { PrintedTerms::No },
        context: frame.map(Into::into),
    });
}

/// `prettyDuplicateFields` (`Pretty/Warning.hs:836`):
///
/// ```haskell
/// (fsep . concat) [ [ "Duplicate", pluralS xs "field" ], pwords "in record:" ]
///   <?> fsep (fmap pretty xs)
/// ```
pub fn duplicate_fields(xs: &[agda_syntax::concrete::Name]) -> String {
    let mut ws = vec![text("Duplicate"), text(if xs.len() == 1 { "field" } else { "fields" })];
    ws.extend(pwords("in record:"));
    render(&hang_q(fsep(ws), fsep(xs.iter().map(Pretty::pretty))))
}

/// `prettyTooManyFields r missing xs` (`Pretty/Warning.hs:845`):
///
/// ```haskell
/// (fsep . concat) [ pwords "The record type", [prettyTCM r]
///                 , pwords "does not have the", fields xs ]
///   <?> fsep (fmap pretty xs)
/// $$ if null missing then empty else
///   (fsep . concat) [ pwords "but it would have the", fields missing ]
///     <?> fsep (map pretty missing)
///   where fields ys = P.singPlural ys [text "field:"] [text "fields:"]
/// ```
///
/// `record` is `prettyTCM r`, already spelled.
pub fn too_many_fields(
    record: &str,
    missing: &[agda_syntax::concrete::Name],
    xs: &[agda_syntax::concrete::Name],
) -> String {
    let fields = |n: usize| text(if n == 1 { "field:" } else { "fields:" });
    let mut ws = pwords("The record type");
    ws.push(text(record));
    ws.extend(pwords("does not have the"));
    ws.push(fields(xs.len()));
    let mut d = hang_q(fsep(ws), fsep(xs.iter().map(Pretty::pretty)));
    if !missing.is_empty() {
        let mut ws = pwords("but it would have the");
        ws.push(fields(missing.len()));
        d = d.above(hang_q(fsep(ws), fsep(missing.iter().map(Pretty::pretty))));
    }
    render(&d)
}

/// `a <?> b = hang a 2 b`, i.e. `sep [a, nest 2 b]` (`Syntax/Common/Pretty.hs:280`).
fn hang_q(d1: Doc, d2: Doc) -> Doc {
    agda_syntax::common::pretty::sep(vec![d1, agda_syntax::common::pretty::nest(2, d2)])
}

/// `warnOnRecordFieldWarnings` of `orderFields orig r fill axs fs`
/// (`TypeChecking/Records.hs:63-92`), under the `CheckExprCall cmp e t` of
/// the record expression or update `e`:
///
/// ```haskell
/// unless (orig == ConORecWhere) $
///   List1.unlessNull alien     $ warn $ W.TooManyFields r missing
/// List1.unlessNull duplicate $ warn $ W.DuplicateFields . fmap (fmap pure)
///   where
///     (uniq, duplicate) = nubAndDuplicatesOn fst fs
///     xs        = map' unArg axs
///     missing   = filter (not . hasElem (map' fst fs)) xs
///     alien     = filter (not . hasElem xs . fst) fs
/// ```
///
/// `official` is `xs`, `given` the names of `fs` in order, and `aliens` is
/// `orig /= ConORecWhere`.  The warnings only: the caller carries on with
/// `uniq`'s fields that are official ones, as `orderFields` does.
pub fn record_field_warnings(
    tc: &mut Tc<'_>,
    r: QNameId,
    official: &[agda_syntax::concrete::Name],
    given: &[agda_syntax::concrete::Name],
    aliens: bool,
    e: &a::Expr,
    t: Type,
) {
    let alien: Vec<agda_syntax::concrete::Name> =
        given.iter().filter(|g| !official.contains(g)).cloned().collect();
    let duplicate: Vec<agda_syntax::concrete::Name> = given
        .iter()
        .enumerate()
        .filter(|(i, g)| given[..*i].contains(g))
        .map(|(_, g)| g.clone())
        .collect();
    if (alien.is_empty() || !aliens) && duplicate.is_empty() {
        return;
    }
    // `envRange` under `CheckExprCall cmp e t`: the expression's.
    let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(e));
    if aliens && !alien.is_empty() {
        let missing: Vec<agda_syntax::concrete::Name> =
            official.iter().filter(|x| !given.contains(x)).cloned().collect();
        // `prettyTCM r`: the record's name as the scope spells it.
        let name = printing_scope(tc, "TooManyFields").and_then(|scope| qname_in_scope(tc, &scope, r));
        match name {
            Some(name) => {
                let message = too_many_fields(&name, &missing, &alien);
                warn_in_expr(tc, "TooManyFields", range, message, e, t);
            }
            None => tc.st.warn(TCWarning {
                name: "TooManyFields",
                range,
                message: "".into(),
                context: None,
                deferred: true,
                terms: PrintedTerms::No,
            }),
        }
    }
    if !duplicate.is_empty() {
        warn_in_expr(tc, "DuplicateFields", range, duplicate_fields(&duplicate), e, t);
    }
}

/* -------------------------------------------------------------------------- */
/* Instance binders with no output type name (#3534)                          */
/* -------------------------------------------------------------------------- */

/// `checkTypedBindings`' warning on an instance binder whose type instance
/// search can never use (`Rules/Term.hs:405-415`):
///
/// ```haskell
/// OutputTypeVisiblePi{} -> setCurrentRange e $
///   warning . InstanceArgWithExplicitArg =<< prettyTCM (A.mkTBind r ixs e)
/// NoOutputTypeName -> setCurrentRange e $
///   warning . InstanceNoOutputTypeName =<< prettyTCM (A.mkTBind r ixs e)
/// ```
///
/// with the bodies of `Pretty/Warning.hs:312-319`.  `tb` is `A.mkTBind r ixs
/// e`, the binding with its instance binders only.  `frame` is the expression
/// of the `IsType_` call the binding is checked under, when that is the
/// innermost call (`isType_`'s `A.Pi` arm); with another call there, or
/// when the printers refuse, the warning is raised deferred.
pub(crate) fn instance_binder_warning(
    tc: &mut Tc<'_>,
    visible_pi: bool,
    tb: &a::TypedBinding,
    frame: Option<&a::Expr>,
) {
    let name = if visible_pi { "InstanceArgWithExplicitArg" } else { "InstanceNoOutputTypeName" };
    let a::TypedBinding::TBind(b) = tb else { return };
    // `setCurrentRange e`.
    let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(&b.ty));
    let on = tc.st.printing.enabled.as_ref().is_none_or(|on| on(name));
    let printed = match (on, frame, tc.st.printing.print_opts) {
        (true, Some(e), Some(opts)) => {
            let site = crate::error_pretty::current_site(tc);
            let top = tc.st.printing.top_module;
            match crate::error_pretty::binding_in_is_type_frame(tc.st, top, &site, tb, e, opts) {
                Ok(p) => Some(p),
                Err(why) => {
                    debug(why);
                    None
                }
            }
        }
        _ => None,
    };
    let w = match printed {
        Some((binding, frame)) => {
            let mut ws = if visible_pi {
                pwords("Instance arguments with explicit arguments are never considered by instance search,")
            } else {
                let mut ws = pwords(
                    "Instance arguments whose type is not {Γ} → C, where C evaluates to a postulated type, ",
                );
                ws.extend(pwords(
                    "a parameter type or the name of a data or record type, are never considered by instance search,",
                ));
                ws
            };
            ws.extend(pwords("so having an instance argument"));
            ws.push(binding);
            ws.extend(pwords("has no effect."));
            TCWarning {
                name,
                range,
                message: render(&fsep(ws)).into(),
                context: Some(frame.into()),
                deferred: false,
                terms: PrintedTerms::Body,
            }
        }
        None => TCWarning {
            name,
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/* -------------------------------------------------------------------------- */
/* The declaration frames                                                     */
/* -------------------------------------------------------------------------- */

/// `prettyTCM (envCall)` when the innermost interesting call
/// (`interestingCall`, `Monad/Trace.hs:44`) is one of a declaration's own
/// (`Pretty/Call.hs:125-133`):
///
/// ```haskell
/// CheckRecDef _ x ps cs ->
///   fsep $ pwords "when checking the definition of" ++ [prettyTCM x]
/// CheckDataDef _ x ps cs ->
///   fsep $ pwords "when checking the definition of" ++ [prettyTCM x]
/// CheckConstructor d _ _ (A.Axiom _ _ _ _ c _) -> fsep $
///   pwords "when checking the constructor" ++ [prettyTCM c] ++
///   pwords "in the declaration of" ++ [prettyTCM d]
/// ```
///
/// `Some(None)`: there is no interesting call, so no frame is printed.
/// `None`: the innermost one is another call, or `scope` does not spell a
/// name; the caller raises its warning deferred.
fn declaration_frame(tc: &Tc<'_>, scope: &ScopeInfo) -> Option<Option<String>> {
    use crate::monad::base::Call;
    let mut cur = tc.env.call.as_deref();
    while let Some(n) = cur {
        match n.call {
            // Not `interestingCall`s.
            Call::InferVar | Call::InferDef(_) | Call::SetRange | Call::Range => {}
            Call::CheckRecDef(x) | Call::CheckDataDef(x) => {
                let mut ws = pwords("when checking the definition of");
                ws.push(qname_doc_in_scope(tc, scope, x)?);
                return Some(Some(agda_syntax::common::pretty::render_noted(&fsep(ws))));
            }
            Call::CheckConstructor(c) => {
                let d = match &tc.st.definition(tc.st.def_id(c)?)?.the_def {
                    crate::monad::state::Defn::Constructor(k) => k.data_name,
                    _ => return None,
                };
                let mut ws = pwords("when checking the constructor");
                ws.push(qname_doc_in_scope(tc, scope, c)?);
                ws.extend(pwords("in the declaration of"));
                ws.push(qname_doc_in_scope(tc, scope, d)?);
                return Some(Some(agda_syntax::common::pretty::render_noted(&fsep(ws))));
            }
            _ => return None,
        }
        cur = n.parent.as_deref();
    }
    Some(None)
}

/// `warning $ InstanceWithExplicitArg kwr q` (`InstanceArguments.hs:1212`),
/// at `range` (the `setCurrentRange` of `addTypedInstance`'s caller):
///
/// ```haskell
/// InstanceWithExplicitArg _kwr q -> fsep $
///   pwords "Instance declarations with explicit arguments are never considered by instance search," ++
///   pwords "so making" ++ [prettyTCM q] ++ pwords "into an instance has no effect."
/// ```
///
/// (`Pretty/Warning.hs:308`.)  Under the frame of the declaration it is
/// raised in ([`declaration_frame`]: a record's definition, a data
/// constructor; none for a postulate at the top level).  Deferred when no
/// scope spells `q`, or the frame is not one of those.
pub(crate) fn instance_with_explicit_arg(tc: &mut Tc<'_>, q: QNameId, range: RangeId) {
    const NAME: &str = "InstanceWithExplicitArg";
    let scope = printing_scope(tc, NAME);
    if scope.is_none() {
        debug("InstanceWithExplicitArg: no scope to print in");
    }
    let printed = scope.and_then(|scope| {
        let Some(name) = qname_in_scope(tc, &scope, q) else {
            debug("InstanceWithExplicitArg: the scope does not spell the instance");
            return None;
        };
        let Some(frame) = declaration_frame(tc, &scope) else {
            debug("InstanceWithExplicitArg: the innermost call is not a declaration's, or a name in it has no spelling");
            return None;
        };
        let mut ws =
            pwords("Instance declarations with explicit arguments are never considered by instance search,");
        ws.extend(pwords("so making"));
        ws.push(text(name));
        ws.extend(pwords("into an instance has no effect."));
        Some((render(&fsep(ws)), frame))
    });
    let w = match printed {
        Some((message, frame)) => TCWarning {
            name: NAME,
            range,
            message: message.into(),
            context: frame.map(Into::into),
            deferred: false,
            terms: PrintedTerms::No,
        },
        None => TCWarning {
            name: NAME,
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        },
    };
    tc.st.warn(w);
}

/* -------------------------------------------------------------------------- */
/* The CheckPrimitive frame                                                   */
/* -------------------------------------------------------------------------- */

/// The warnings raised since `since` were raised under `traceCall
/// (CheckPrimitive (getRange i) x e)` (`Rules/Decl.hs:747`) with no call of
/// their own inside it (`lookupPrimitiveFunctionQ` running the primitive's
/// `PrimImpl`, e.g. `primEraseEquality`'s `WithoutKFlagPrimEraseEquality`):
/// they are at the declaration's range `r`, under the frame
/// `crate::error_pretty::primitive_frame` prints.  Without the frame (a
/// name no scope spells, an expression the printer refuses) the body is
/// printed alone.
pub(crate) fn in_primitive_call(
    tc: &mut Tc<'_>,
    since: usize,
    r: agda_syntax::position::Range,
    x: QNameId,
    e: &a::Expr,
) {
    if tc.st.warnings().len() <= since {
        return;
    }
    let mut ws = tc.st.take_warnings_since(since as u32);
    let range = tc.st.side.intern_range(r);
    for w in &mut ws {
        if w.context.is_some() {
            continue;
        }
        w.range = range;
        let on = tc.st.printing.enabled.as_ref().is_none_or(|on| on(w.name));
        let frame = match (on, tc.st.printing.print_opts) {
            (true, Some(opts)) => printing_scope(tc, w.name)
                .and_then(|scope| qname_in_scope(tc, &scope, x))
                .and_then(|name| {
                    let site = crate::error_pretty::current_site(tc);
                    let top = tc.st.printing.top_module;
                    match crate::error_pretty::primitive_frame(tc.st, top, &site, &name, e, opts) {
                        Ok(s) => Some(s),
                        Err(why) => {
                            debug(why);
                            None
                        }
                    }
                }),
            _ => None,
        };
        w.deferred = frame.is_none();
        w.terms = if frame.is_some() { PrintedTerms::Frame } else { PrintedTerms::No };
        w.context = frame.map(Into::into);
    }
    tc.st.reapply_warnings(ws);
}

/// The body of `NotStrictlyPositive d ocs` (`Pretty/Warning.hs:184`):
///
/// ```haskell
/// fsep $ [prettyTCM d] ++ pwords "is not strictly positive, because it occurs"
///   ++ [prettyTCM ocs]
/// ```
///
/// with `instance PrettyTCM (Seq W.OccursWhere)` (`Positivity.hs:286`)
/// for `ocs`.  `inf` is `getBuiltinName' builtinInf`, which an `UnderInf`
/// step prints.  `None` for a name with no spelling in scope.
pub fn not_strictly_positive(
    tc: &Tc<'_>,
    d: QNameId,
    ocs: &[crate::positivity::warnings::WOccursWhere],
    inf: Option<QNameId>,
) -> Option<String> {
    use crate::positivity::occurrence::Step;
    use crate::positivity::warnings::WOccursWhere;
    let scope = printing_scope(tc, "NotStrictlyPositive")?;
    // `prettyTCM q`.
    let name = |q: QNameId| {
        let n = qname_doc_in_scope(tc, &scope, q);
        if n.is_none() {
            debug(&format!("NotStrictlyPositive: {} has no spelling in scope", tc.st.terms.qname(q)));
        }
        n
    };
    let nth = |n: u32| match n {
        0 => pwords("first"),
        1 => pwords("second"),
        2 => pwords("third"),
        n => pwords(&format!("{}th", n + 1)),
    };
    let words = |ws: &str, extra: Vec<Doc>| {
        let mut out = pwords(ws);
        out.extend(extra);
        out
    };
    // `prettyW`.
    let pretty_w = |w: &Step| -> Option<Vec<Doc>> {
        Some(match *w {
            Step::LeftOfArrow => pwords("to the left of an arrow"),
            Step::DefArg(q, i) | Step::MutDefArg(q, i) => {
                let mut out = pwords("in the");
                out.extend(nth(i));
                out.extend(pwords("argument of"));
                out.push(name(q)?);
                out
            }
            Step::UnderInf => words("under", vec![name(inf?)?]),
            Step::VarArg(i, p) => {
                let mut out = pwords("in an argument of a bound variable at position");
                // `prettyTCM i`, a `Nat`: `pretty = text . show`, no aspect.
                out.push(text(i.to_string()));
                out.extend(pwords("which uses its argument with polarity"));
                out.push(p.pretty());
                out
            }
            Step::MetaArg => pwords("in an argument of a metavariable"),
            Step::ConArgType(c) => words("in the type of the constructor", vec![name(c)?]),
            Step::IndArgType(c) => {
                words("in an index of the target type of the constructor", vec![name(c)?])
            }
            Step::ConEndpoint(c) => {
                let mut out = pwords("in an endpoint of the target of the");
                out.extend(pwords("higher constructor"));
                out.push(name(c)?);
                out
            }
            Step::InClause(i) => {
                let mut out = pwords("in the");
                out.extend(nth(i));
                out.extend(pwords("clause"));
                out
            }
            Step::Matched => pwords("as matched against"),
            Step::InIndex => pwords("as an index"),
            Step::InSort => pwords("in a sort"),
            Step::InDefOf(d) => words("in the definition of", vec![name(d)?]),
        })
    };
    // `prettyWs`.
    let pretty_ws = |ws: &[Step]| -> Option<(&'static str, Doc)> {
        if let [Step::InDefOf(d), Step::InIndex] = ws {
            return Some(("is", fsep(words("an index of", vec![name(*d)?]))));
        }
        // `Fold.foldrM (\w d -> return d $$ fsep (prettyW w)) empty ws`:
        // the last step first.
        let mut d: Doc = agda_syntax::common::pretty::empty();
        for w in ws.iter().rev() {
            d = d.above(fsep(pretty_w(w)?));
        }
        Some(("occurs", d))
    };
    // `prettyOW`.
    let pretty_ow = |o: &WOccursWhere| -> Option<(&'static str, Doc)> {
        let (s, d1) = pretty_ws(&o.main)?;
        if o.context.is_empty() {
            return Some((s, d1));
        }
        let (_, d2) = pretty_ws(&o.context)?;
        Some((s, d1.above(text("(").beside(d2).beside(text(")")))))
    };
    // `uniq`: the first of each run with equal main sequences.
    let mut os: Vec<WOccursWhere> = Vec::new();
    for o in ocs {
        if os.last().is_none_or(|p| p.main != o.main) {
            os.push(o.clone());
        }
    }
    // `adjustLeftOfArrow`: no arrow in the context, and of the main
    // sequence's only the first.
    let is_arrow = |s: &Step| matches!(s, Step::LeftOfArrow);
    for o in &mut os {
        o.context.retain(|s| !is_arrow(s));
        if let Some(k) = o.main.iter().position(is_arrow) {
            let tail: Vec<Step> = o.main[k + 1..].iter().copied().filter(|s| !is_arrow(s)).collect();
            o.main.truncate(k + 1);
            o.main.extend(tail);
        }
    }
    // `prettyOWs`, from the last.
    let (last, init) = os.split_last()?;
    let (mut s, dlast) = pretty_ow(last)?;
    let mut doc = dlast.beside(text("."));
    for o in init.iter().rev() {
        let (s1, d1) = pretty_ow(o)?;
        let which = text(",").beside_sp(text("which")).beside_sp(text(s));
        doc = d1.beside(which.above(doc));
        s = s1;
    }
    let mut parts = vec![name(d)?];
    parts.extend(pwords("is not strictly positive, because it occurs"));
    parts.push(doc);
    Some(agda_syntax::common::pretty::render_noted(&fsep(parts)))
}
