//! `Agda.TypeChecking.Rules.Decl`: the declaration driver.
//!
//! # What this is, and what it is not
//!
//! Upstream's `Rules/Decl.hs` is 1227 lines and delegates the bulk of the work
//! to `Rules/{Def,Data,Record,LHS,Builtin,Display}.hs`.  `Rules/Data.hs` and
//! `Rules/Record.hs` are now ported and this module dispatches to them;
//! `Rules/{Def,Builtin,Display}.hs` are not, and a declaration that needs one
//! of them raises [`TCErr::NotImplemented`].
//!
//! | upstream | here |
//! |---|---|
//! | `checkDecls` / `checkDecl` | [`check_decls`] / [`check_decl`] |
//! | `checkTypeSignature'` / `checkAxiom` | [`check_axiom`] |
//! | `checkSig` (`data`/`record` signatures) | [`check_sig`] |
//! | `checkMutual` | [`check_mutual`] |
//! | `mutualChecks` | [`mutual_checks`] (positivity only — see there) |
//! | `checkDataDef` | [`check_data_def`] → [`crate::rules::data::check_data_def`] |
//! | `checkRecDef` | [`check_rec_def`] → [`crate::rules::record::check_rec_def`] |
//! | `checkSection` (`Rules/Def.hs`'s `newSection`) | [`check_section`] |
//! | the post-typing check at the end of `checkDecl` | [`check_solved`] |
//!
//! Everything else raises [`TCErr::NotImplemented`] with upstream's name for
//! it.  **Nothing is skipped silently.**  That is the whole discipline of this
//! module: a declaration either gets checked or gets an error, and the one
//! thing it must never do is return `Ok(())` for a declaration nobody looked
//! at.  See [`check_section`] for the case where that rule cost a feature.
//!
//! # Three soundness findings resolve here
//!
//! ## 1. `inferDef` had no modality check
//!
//! Recorded as `# KNOWN UNSOUND` on `application::infer_def`.  The blocker was
//! a missing *field*: `Definition` had no `defArgInfo`, so
//! `TypeChecking.Modalities`'s `checkModality` had nothing to test and
//!
//! ```agda
//! postulate
//!   A : Set
//!   .a : A
//! bad : A
//! bad = a
//! ```
//!
//! was accepted — a proof of `A` from nothing.
//! [`Definition::modality`](crate::monad::state::Definition::modality) is the
//! field, [`check_axiom`] is where upstream populates it (`checkAxiom`'s
//! `let info = setModality mod info0`), and
//! [`modality::check_definition_modality`] is the guard.  Tests:
//! `an_irrelevant_definition_may_not_be_used_in_a_relevant_position`,
//! `an_erased_definition_may_not_be_used_in_a_present_position`, both of which
//! reported `[Ok, Ok, Ok, Ok]` before the field landed.
//!
//! ## 2. A postponed problem that is never resumed is an accept without a check
//!
//! `postpone_type_checking_problem` returns `Ok` with a meta standing for an
//! expression that was never elaborated.  [`check_solved`] is the check that
//! turns that back into an error.
//!
//! ### The design note on `rules/mod.rs` is wrong about where upstream does this
//!
//! It says: "upstream that is caught one level up: `Rules/Decl.hs` ends a
//! mutual block with `checkSolved` and raises `UnsolvedMetaVariables` /
//! `UnsolvedConstraints`."  There is **no `checkSolved` in Agda 2.9.0's
//! `Rules/Decl.hs`**, and `UnsolvedMetaVariables` is not a `TypeError` at all —
//! it is a `Warning` (`Monad/Base.hs:5159`), assembled from `getUnsolvedMetas`
//! in `Pretty/Warning.hs:991` at the end of a *module*, not a declaration.
//! What `checkDecl` actually does is
//!
//! ```haskell
//! (finalChecks, metas) <- metasCreatedBy $ case d of ...
//! whenNothingM (viewTC eMutualBlock) $ do
//!   whenJust finalChecks \theMutualChecks -> do
//!     wakeupConstraints_
//!     solveSizeConstraints ...
//!     wakeupConstraints_
//!     void $ freezeMetas $ MapS.keys $ openMetas metas
//!     theMutualChecks
//! ```
//!
//! — `metasCreatedBy` scopes the metas to the declaration, the constraints are
//! given one last chance to run, and then the metas are *frozen*.  The
//! *reporting* happens at the end of the module.
//!
//! ### But it is still a rejection, and that was checked rather than assumed
//!
//! `UnsolvedMetaVariables` being a `Warning` does **not** mean `agda` accepts
//! the file.  Both warnings are in `unsolvedWarnings`, and `agda` 2.9.0 run on
//!
//! ```agda
//! postulate A : Set
//!           a : A
//! bad : A
//! bad = _ a          -- and, separately,  bad = _
//! ```
//!
//! exits **42** with `error: [UnsolvedConstraints]` and
//! `error: [UnsolvedMetaVariables]`, under default flags, no `--safe` needed.
//! So the target behaviour is rejection, and [`check_solved`] is not
//! over-rejecting when it raises.  See `.scratch-decl/T4.agda`, `T5.agda` for
//! the transcripts this paragraph is quoting.
//!
//! ### And the port's `isOpenMeta` is missing a case
//!
//! [`MetaInstantiation::is_open`](crate::monad::base::MetaInstantiation::is_open)
//! returns `false` for `PostponedTypeCheckingProblem`; upstream's `isOpenMeta`
//! (`Monad/MetaVars.hs:785–789`) returns `True` for it.  So
//! `TCState::open_metas` — documented as "the unsolved metas, for the
//! 'unsolved metavariables' report" — silently omits exactly the metas that
//! stand for unelaborated expressions.  Fixing `is_open` would change the
//! meaning of the `open` bitset for `meta_vars` and `constraints`, which are
//! outside this change, so [`check_solved`] scans instantiations directly
//! instead.  **This is a real defect in `monad/base.rs` and should be fixed
//! there.**
//!
//! ## 3. `freeVarsToApply` was the identity, so parameterised modules could not be checked
//!
//! **Resolved.**  It used to be, and that is why `check_section` refused any
//! module with a telescope: a definition inside `module P (x : A)` would have
//! been recorded with a type mentioning `x` and a use of it from outside would
//! have applied *nothing*, so `x` would have been a dangling de Bruijn index
//! pointing at whatever was in the caller's context.  That is a wrong accept,
//! not a crash.
//!
//! The blocker was a missing table.  `Signature` now has
//! [`sections`](crate::monad::state::Section) — `sigSections` fused with
//! `stModuleCheckpoints`, see there — and this module has the four functions
//! that read it: [`add_section`], [`module_params_to_apply`],
//! [`free_vars_to_apply`] and [`instantiate_def`], plus the `abstract tel`
//! half in [`add_constant`].  [`check_section`] says what is checked and what
//! still refuses.
//!
//! # Not ported, and why
//!
//! * `checkDeclCached` — the serialisation/caching layer; there is no
//!   interface file yet.
//! * `mutualChecks`' *other four* checks — termination,
//!   projection-likeness, injectivity, `revisitRecordPatternTranslation`.
//!   Positivity now runs; see [`mutual_checks`] for the table of what does
//!   and does not, and why only termination's absence is a soundness gap
//!   rather than a completeness one.  The termination half keeps its warning
//!   ([`crate::rules::data::warn_checks_not_run`]) until
//!   `Agda.Termination.TermCheck` has a port; `crate::termination` is only
//!   the size-change *machinery* (`CallGraph`, `CallMatrix`, `Order`,
//!   `Termination.hs`), with nothing that turns clauses into a call graph.
//! * `checkGeneralizeTelescope` — `TypeChecking/Generalize.hs`'s
//!   `generalizeTelescope`.  `checkGeneralize` and `generalizeType` **are**
//!   ported ([`check_generalize`], [`crate::generalize`]), so a `variable`
//!   declaration and a signature that mentions one are checked; a generalisable
//!   variable in a *module* telescope or in a `data`/`record` signature's
//!   parameters is still refused.
//! * `checkSectionApplication`, `checkModuleArity` — the section table they
//!   need now exists, but `applySection`'s *copying* of a whole module's
//!   definitions (`Monad/Signature.hs`) does not, so `A.Apply` still raises
//!   `NotImplemented`.  This is the 32-file item next door to this one.
//! * `checkUnquoteDecl`, `checkPrimitive`'s primitive table,
//!   `highlight_`, `defaultLevelsToZero` (needs `--cumulativity`),
//!   `solveSizeConstraints` (needs `SizedTypes/Solve.hs`),
//!   `whenAbstractFreezeMetasAfter` (needs a freezing pass).
//! * `checkPragma` **is** here — see [`check_pragma`] — but only its two
//!   `BUILTIN` arms do anything, and those defer to
//!   [`crate::rules::builtin`]'s deliberately partial table.  Every other
//!   pragma raises, one message each; the table in [`check_pragma`]'s
//!   documentation says which and why.

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::KindOfName;
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{self, ArgInfo, Erased, Modality};

use crate::monad::base::{MetaInstantiation, Tc, TCErr, TCM, TypeError};
use crate::monad::state::{
    Constraint, Defn, Definition, DefnPatch, EtaEquality, Language, MutualId,
};
use crate::positivity::graph::OccGraph;
use crate::positivity::occurrence::{Node, Occurrence};
use crate::positivity::{self, Positivity, PositivityPolicy, RecordRecursion};
use crate::termination::term_check::TerminationCheckMode;
use crate::termination::{BlockVerdict, TerminationPolicy, term_mutual};
use crate::rules::{generic_error, modality, term, type_error};
use crate::syntax_internal::{Blocker, Elim, QNameId, Term, TermId, Tier, Type};

/* -------------------------------------------------------------------------- */
/* checkDecls / checkDecl                                                     */
/* -------------------------------------------------------------------------- */

/// `checkDecls`.
///
/// ```haskell
/// checkDecls ds = mapM_ checkDecl ds
/// ```
///
/// Iterative, not `for`-with-recursion: `ScopedDecl` and `Mutual` nest with the
/// source text, which is user-controlled depth, and the port bans unbounded
/// recursion over that.  The nesting is pushed onto an explicit stack in
/// [`check_decl`] instead.
pub fn check_decls(tc: &mut Tc<'_>, ds: &[a::Declaration]) -> TCM<()> {
    for (i, d) in ds.iter().enumerate() {
        let reclaim = tc.env.cold.mutual_block.is_none();
        let mark = tc.st.terms.scratch_mark();
        let undo = tc.st.reclaim_watermark();
        let census = crate::promote_state::census_on()
            .then(|| (tc.st.terms.scratch_nodes_hw(), tc.st.meta_count()));
        let r = check_decl(tc, d);
        if let Some(before) = census {
            crate::promote_state::decl_census(tc.st, before, d, r.is_ok());
        }
        if r.is_err() && i + 1 < ds.len() {
            tc.st.decls_skipped_after_error = true;
        }
        r?;
        if reclaim && crate::promote_state::reclaim_enabled() {
            tc.st.promote_since(&undo);
            tc.st.terms.reclaim_scratch(mark);
        }
    }
    Ok(())
}

/// `mapM_ checkDeclCached ds` (`Rules/Decl.hs:85-138`): [`check_decls`],
/// with the loaded-file cache's reads and writes logged for the driver
/// ([`crate::interaction::highlighting::CacheMark`]).  This port has no
/// cache of checked declarations: every declaration is checked, and the
/// driver replays the cache's effect on the highlighting.
///
/// ```haskell
/// checkDeclCached d@A.ScopedDecl{} = checkDecl d
/// checkDeclCached d@(A.Section _ erased mname (A.GeneralizeTel _ tbinds) _) = do
///   e <- readFromCachedLog
///   ...                                      -- EnterSection
///   writeToCurrentLog $ EnterSection erased mname tbinds
///   checkDecl d
///   readFromCachedLog >>= ...                -- LeaveSection
///   writeToCurrentLog $ LeaveSection mname
/// checkDeclCached d = do
///   e <- readFromCachedLog
///   case e of
///     Just (Decl d', s) | compareDecl d d' -> restorePostScopeState s >> printSyntaxInfo (getRange d)
///     _ -> cleanCachedLog >> checkDeclWrap d
///   writeToCurrentLog $ Decl d
/// ```
pub fn check_decls_cached(tc: &mut Tc<'_>, ds: &[a::Declaration]) -> TCM<()> {
    use crate::interaction::highlighting::{cache_mark, logging, CacheMark};
    if !logging(tc) {
        return check_decls(tc, ds);
    }
    for d in ds {
        match d {
            a::Declaration::ScopedDecl(..) => check_decls(tc, std::slice::from_ref(d))?,
            a::Declaration::Section(s) => {
                cache_mark(
                    tc,
                    CacheMark::SectionEnter {
                        erased: s.erased.clone(),
                        name: s.name.clone(),
                        tel: s.telescope.telescope.clone(),
                    },
                );
                check_decls(tc, std::slice::from_ref(d))?;
                cache_mark(tc, CacheMark::SectionLeave(s.name.clone()));
            }
            _ => {
                cache_mark(tc, CacheMark::DeclStart(Box::new(d.clone())));
                check_decls(tc, std::slice::from_ref(d))?;
                cache_mark(tc, CacheMark::DeclEnd);
            }
        }
    }
    Ok(())
}

/// `checkDecl`: one declaration, plus the post-typing check that ends it.
///
/// Upstream's `checkDecl` is `metasCreatedBy (case d of ...)` followed by the
/// `whenNothingM (viewTC eMutualBlock)` block.  Here the `case` is
/// `check_decl_body` and the post-typing block is [`check_solved`]; the
/// `eMutualBlock` test is the same, so a declaration inside a `mutual` block
/// does not get its own final check — [`check_mutual`] does it for the block.
pub fn check_decl(tc: &mut Tc<'_>, d: &a::Declaration) -> TCM<()> {
    let outside_mutual = tc.env.cold.mutual_block.is_none();
    let hl_mark = if outside_mutual && crate::interaction::highlighting::logging(tc) {
        Some(crate::interaction::highlighting::begin_declaration(tc))
    } else {
        None
    };
    // `checkDecl d = setCurrentRange d $ …` (`Rules/Decl.hs:149`).
    let dr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(d));
    tc.st.decl_depth += 1;
    // `RAGDA_STATS=decls`: the work counters this declaration moved.
    let stats_before = (outside_mutual
        && crate::stats::per_decl()
        && !matches!(d, a::Declaration::Section(..) | a::Declaration::ScopedDecl(..)))
    .then(crate::stats::snapshot);
    let r = tc.trace_range(dr, |tc| check_decl_(tc, d));
    if let Some(before) = stats_before {
        let names = agda_syntax::abstract_syntax::views::declared_names_vec(d);
        let names: Vec<String> = names.iter().map(|k| k.thing.to_string()).collect();
        crate::stats::print_delta(&names.join(","), &before);
    }
    tc.st.decl_depth -= 1;
    // `RAGDA_DECL_DEBUG`: the declaration an error escapes from, for triaging
    // a library module whose error has no range.  Env-gated; costs one
    // `var_os` on the error path only.
    if r.is_err() && std::env::var_os("RAGDA_DECL_DEBUG").is_some() {
        let names = agda_syntax::abstract_syntax::views::declared_names_vec(d);
        let names: Vec<String> = names.iter().map(|k| k.thing.to_string()).collect();
        let why = match &r { Err(TCErr::PatternErr(b)) => format!("PatternErr {b:?}"), Err(e) => format!("{e:?}").chars().take(200).collect(), _ => String::new() };
        eprintln!("DECLDEBUG error in {names:?}: {why}");
    }
    // `RAGDA_UNDO_DEBUG`: the kind of each declaration a hard error escapes
    // from, innermost first, to count the errors raised outside an
    // [`undo_on_error`] arm (which prints its own line).  Env-gated; one
    // `var_os` on the error path only.
    if matches!(&r, Err(e) if !matches!(e, TCErr::PatternErr(_)))
        && std::env::var_os("RAGDA_UNDO_DEBUG").is_some()
    {
        let kind = match d {
            a::Declaration::Axiom(..) => "Axiom",
            a::Declaration::Generalize(..) => "Generalize",
            a::Declaration::Field(..) => "Field",
            a::Declaration::Primitive(..) => "Primitive",
            a::Declaration::Mutual(..) => "Mutual",
            a::Declaration::Section(..) => "Section",
            a::Declaration::Apply(..) => "Apply",
            a::Declaration::Import(..) => "Import",
            a::Declaration::Pragma(..) => "Pragma",
            a::Declaration::Open(..) => "Open",
            a::Declaration::FunDef(..) => "FunDef",
            a::Declaration::DataSig(..) => "DataSig",
            a::Declaration::DataDef(..) => "DataDef",
            a::Declaration::RecSig(..) => "RecSig",
            a::Declaration::RecDef(..) => "RecDef",
            a::Declaration::PatternSynDef(..) => "PatternSynDef",
            a::Declaration::UnquoteDecl(..) => "UnquoteDecl",
            a::Declaration::UnquoteDef(..) => "UnquoteDef",
            a::Declaration::UnquoteData(..) => "UnquoteData",
            a::Declaration::ScopedDecl(..) => "ScopedDecl",
            a::Declaration::UnfoldingDecl(..) => "UnfoldingDecl",
        };
        eprintln!("UNDODEBUG decl {kind}");
    }
    // `whenNothingM (viewTC eMutualBlock) $ highlight_ DontHightlightModuleContents d`
    // (`Rules/Decl.hs:222`).  Interaction loads only: a no-op unless the
    // highlighting log is on.  Upstream runs it before the final checks; they
    // change no name kind, so running it after them highlights the same, and
    // its events are placed before theirs.
    if let Some(saved) = hl_mark {
        crate::interaction::highlighting::highlight_before_final_checks(tc, d, r.is_ok(), saved);
    }
    r?;
    Ok(())
}

fn check_decl_(tc: &mut Tc<'_>, d: &a::Declaration) -> TCM<()> {
    match d {
        // `A.Mutual i ds -> mutual i $ checkMutual i ds`: the one arm whose
        // `finalChecks` is `Just (mutualChecks ...)`.  It is dispatched here
        // rather than from [`check_decl_body`] because upstream's `checkDecl`
        // has exactly one `metasCreatedBy`, and `checkMutual` supplies it.
        a::Declaration::Mutual(m) => check_mutual(tc, m),

        // Upstream's `A.DataDef`/`A.RecDef` arms are `impossible`: the
        // nicifier is supposed to have wrapped every definition in an
        // `A.Mutual`, so `eMutualBlock` is always set by the time one is
        // reached.  *Asserting* that would trade a wrong accept for a crash
        // and *assuming* it would mean [`mutual_checks`] — and so the
        // positivity check — silently not running for a definition the front
        // end did not wrap.  Make it true instead: a definition with no
        // enclosing block gets a block of its own, and the checks run on it.
        a::Declaration::DataDef(dd) if tc.env.cold.mutual_block.is_none() => {
            check_mutual_block(
                tc,
                dd.positivity_check,
                TerminationCheckMode::Check,
                std::slice::from_ref(d),
                None,
            )
        }
        a::Declaration::RecDef(r) if tc.env.cold.mutual_block.is_none() => {
            check_mutual_block(
                tc,
                r.positivity_check,
                TerminationCheckMode::Check,
                std::slice::from_ref(d),
                None,
            )
        }
        // `A.FunDef` is `impossible` upstream for the same reason, and it needs
        // the same treatment — but for [`check_termination`] rather than for
        // the positivity check.
        //
        // **This arm is load-bearing for soundness, not tidiness.**
        // `rules::def` lands a function with `funTerminates = None` and relies
        // on `mutual_checks` to decide it.  Without this arm an unwrapped
        // `A.FunDef` would take the `_` arm below, never reach
        // `mutual_checks`, and end up in the signature with its termination
        // neither checked nor claimed — which is exactly the shape
        // `rules::def`'s old guard existed to prevent.
        //
        // `NO_POSITIVITY_CHECK` has no meaning for a function
        // (`data_or_record` is `None` for one), so the permissive value is
        // passed.  `TerminationCheckMode::Check` likewise: `TERMINATING` and
        // `NON_TERMINATING` live on `MutualInfo`, which a bare `A.FunDef` does
        // not have, and the nicifier puts a pragma-carrying definition in an
        // `A.Mutual` — so a `FunDef` that reaches *this* arm carries no
        // pragma, and running the check is the right default.
        a::Declaration::FunDef(_) if tc.env.cold.mutual_block.is_none() => check_mutual_block(
            tc,
            common::PositivityCheck::YesPositivityCheck,
            TerminationCheckMode::Check,
            std::slice::from_ref(d),
            None,
        ),
        // `A.UnquoteDef` is `impossible` outside a mutual block too: the
        // nicifier puts it beside its signature.  Should one arrive bare, it
        // gets the same singleton block an `A.FunDef` does, so the functions it
        // defines are termination-checked rather than left undecided.
        a::Declaration::UnquoteDef(_) if tc.env.cold.mutual_block.is_none() => check_mutual_block(
            tc,
            common::PositivityCheck::YesPositivityCheck,
            TerminationCheckMode::Check,
            std::slice::from_ref(d),
            None,
        ),

        // A declaration with no undo scope of its own in [`check_decl_body`]
        // that checks no other declaration: the scope goes around the
        // whole of it, [`check_solved`] included, so that an error raised
        // anywhere in it can be rendered by checking it again
        // ([`render_on_error`]).  Upstream needs none: its error carries the
        // state it was raised in.
        //
        // Not `A.Section` or `A.ScopedDecl`: they check the declarations
        // inside them (a section's telescope in continuation-passing style
        // around them), each of which has its own scope, and a mark held
        // over a whole module would keep its journal alive that long.
        a::Declaration::Axiom(_)
        | a::Declaration::Field(_)
        | a::Declaration::DataSig(_)
        | a::Declaration::RecSig(_)
        | a::Declaration::Pragma(_) => // A pragma's failing state is not kept: `test/Fail/BuiltinSharpBadType`
        // shows no `unsolvedmeta` for the metavariable its `BUILTIN` check
        // left open, which `computeUnsolvedInfo` would read from it.
        render_on_error(tc, false, !matches!(d, a::Declaration::Pragma(_)), |tc| {
            in_declaration_(tc, freezes_metas(d), |tc| check_decl_body(tc, d))
        }),

        _ => in_declaration_(tc, freezes_metas(d), |tc| check_decl_body(tc, d)),
    }
}

/// `metasCreatedBy (…)` followed by the `whenNothingM (viewTC eMutualBlock)`
/// block: run one declaration's worth of checking and then [`check_solved`].
///
/// Factored out because it is the *only* correct way to call the elaborator on
/// a declaration — running `check_expr` and reporting `Ok` without this is the
/// wrong accept described in the module header — and because the measuring
/// harness in `rules/tests.rs` has to share it rather than reimplement it.
///
/// `metasCreatedBy` upstream runs the action with an empty `stOpenMetaStore`
/// and diffs.  The meta store here is a dense `Vec` with monotone ids, so
/// "created by this action" is "id >= the count before", which is one `usize`
/// rather than two map traversals.
pub fn in_declaration<T>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    in_declaration_(tc, Freeze::Yes, k)
}

/// Does this declaration end with `freezeMetas`?
///
/// Upstream's `checkDecl` tags every arm with one of `none` / `meta` /
/// `mutual` / `impossible`, and the tag decides `finalChecks :: Maybe _`.  The
/// `whenJust finalChecks` block is the only caller of `freezeMetas`, so a
/// `none` arm never freezes; and inside the block `A.Generalize{}` is skipped
/// by name.  That is the whole of the classification this port needs.
///
/// # Why the `none` arms matter, and `RecSig` most of all
///
/// Upstream's own comment on `A.RecSig`:
///
/// > A record signature is always followed by a record definition. Metas
/// > should not be frozen until after the definition has been checked.
///
/// Freezing there would refuse a program upstream accepts.  `ScopedDecl` is
/// the other load-bearing one: it *wraps* other declarations, each of which
/// has already frozen its own metas, and freezing again at the wrapper would
/// catch exactly the ones an inner `none` arm deliberately left thawed.
#[must_use]
fn freezes_metas(d: &a::Declaration) -> Freeze {
    match d {
        // `none`: `finalChecks` is `Nothing`, so nothing runs.
        a::Declaration::Import(_)
        | a::Declaration::Pragma(_)
        | a::Declaration::ScopedDecl(_)
        | a::Declaration::RecSig(_)
        | a::Declaration::Open(_)
        | a::Declaration::UnfoldingDecl(_)
        | a::Declaration::PatternSynDef(_) => Freeze::No,
        // `meta`, but `case d of A.Generalize{} -> pure ()` skips the freeze:
        // a `variable`'s meta is frozen and thawed by `generalize.rs` on its
        // own schedule.
        a::Declaration::Generalize(_) => Freeze::No,
        _ => Freeze::Yes,
    }
}

/// Whether [`in_declaration_`] ends with the freeze.  A `bool` parameter at
/// three call sites is exactly the shape that gets passed the wrong way round.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Freeze {
    Yes,
    No,
}

fn in_declaration_<T>(
    tc: &mut Tc<'_>,
    freeze: Freeze,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    let meta_lo = tc.st.meta_count();
    let inside_mutual = tc.env.cold.mutual_block.is_some();

    // `newProblem_`: so that constraints this declaration leaves behind are
    // attributed to it and can be found again by `check_solved`.  Upstream
    // has no such problem: its id comes from a supply of its own
    // (`Counter::DeclProblem`), not upstream's `ProblemId` supply.
    let pid = agda_syntax::common::ProblemId(
        crate::monad::state::DECL_PROBLEM_BASE
            + u64::from(tc.st.fresh(crate::monad::state::Counter::DeclProblem)),
    );
    tc.st.note_declaration_problem(pid);
    let mut ps: Vec<agda_syntax::common::ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    ps.push(pid);
    let ps = std::rc::Rc::new(ps.into_boxed_slice());
    let r = tc.scoped(|e| e.active_problems = Some(ps), k)?;

    if inside_mutual {
        // Upstream: the final checks run at the end of the *block*.  Hand the
        // constraints to the enclosing problem so they are still reachable.
        crate::constraints::steal_constraints(tc, pid);
        return Ok(r);
    }
    check_solved(tc, meta_lo, pid)?;
    if freeze == Freeze::Yes {
        freeze_metas(tc, meta_lo, tc.st.meta_count());
    }
    Ok(r)
}

/// `void $ freezeMetas $ MapS.keys $ openMetas metas`.
///
/// **This is the mechanism that reports `agda/test/interaction/Issue731`, and
/// it is a soundness step.**  For
///
/// ```agda
/// foo : empty → _
/// foo ()
/// bar : empty → Set
/// bar = foo
/// ```
///
/// `agda` 2.9.0 blocks `_3 =< Set` and ends with two live constraints; this
/// port assigned `_3 := Set` and had nothing left over.  The recorded
/// diagnosis — "an over-eager `CmpLeq` assignment in the conversion checker" —
/// is wrong: `-v tc.meta.assign:30` on the reference binary shows `agda`
/// attempting the *same* shortcut (`term _3 :=< Set`) and failing with
/// `aborting: meta is frozen!`, because `_2` and `_3` were frozen at the end
/// of `foo`'s declaration.  `meta_vars::assign_go` already has both the frozen
/// check and `check_solution_sort`; nothing ever set `Frozen::Frozen`.
///
/// What it prevents is a later declaration retroactively deciding the *type of
/// an already-added constant*: `foo` is in the signature at `empty → _3` when
/// `bar = foo` runs, and without the freeze `bar` picks `_3`'s value.  A
/// second definition at a different type then contradicts the first.
///
/// `freezeMetas` only touches metas still in `stOpenMetaStore`, so a solved
/// meta is left alone — which is why this walks `is_open` rather than the
/// whole range.
fn freeze_metas(tc: &mut Tc<'_>, meta_lo: usize, meta_hi: usize) {
    for i in meta_lo..meta_hi {
        let m = agda_syntax::common::MetaId::new(
            i as u64,
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        );
        if tc.st.meta(m).instantiation.is_open() {
            tc.st
                .set_frozen(m, crate::monad::base::Frozen::Frozen);
        }
    }
}

/// The `case d of` of upstream's `checkDecl`.
fn check_decl_body(tc: &mut Tc<'_>, d: &a::Declaration) -> TCM<()> {
    match d {
        // `A.ScopedDecl scope ds -> none $ setScope scope >> mapM_ checkDeclCached ds`.
        // The scope's one reader in the type checker is instance search's
        // `isNameInScope` filter.
        a::Declaration::ScopedDecl(s) => {
            crate::rules::term::set_scope(tc, &s.scope);
            check_decls_cached(tc, s.decls.as_slice())
        }
        a::Declaration::Mutual(m) => check_mutual(tc, m),

        // `A.Axiom{} -> meta $ checkTypeSignature d`.
        a::Declaration::Axiom(ax) => check_type_signature(tc, ax),

        // `A.Field{} -> typeError FieldOutsideRecord`.
        a::Declaration::Field(_) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::FieldOutsideRecord,
        ),

        // `A.DataSig i er x ps t -> checkSig DataName i er x ps t`
        // `A.RecSig  i er x ps t -> checkSig RecName  i er x ps t`
        a::Declaration::DataSig(s) => check_sig(
            tc,
            KindOfName::DataName,
            &s.info,
            &s.erased,
            &s.name,
            &s.telescope,
            &s.ty,
        ),
        a::Declaration::RecSig(s) => check_sig(
            tc,
            KindOfName::RecName,
            &s.info,
            &s.erased,
            &s.name,
            &s.telescope,
            &s.ty,
        ),

        // `A.Section _r er x tel ds -> meta $ checkSection er x tel ds`.
        a::Declaration::Section(s) => {
            check_section(tc, &s.erased, &s.name, &s.telescope, &s.decls, true)
        }

        // `A.Import _ _ dir -> none $ checkImportDirective dir`
        // `A.Open   _ _ dir -> none $ checkImportDirective dir`
        //
        // `checkImportDirective` only emits `UselessHiding`/`UselessRenaming`
        // warnings; there is nothing to check and nothing to add to the
        // signature, so upstream's `none` is faithfully `Ok(())`.
        a::Declaration::Import(_) | a::Declaration::Open(_) => Ok(()),

        // `A.UnfoldingDecl{} -> none $ return ()`
        // `A.PatternSynDef{} -> none $ return ()`
        //
        // Upstream's comment: "Open and PatternSynDef are just artifacts from
        // the concrete syntax, retained for highlighting purposes."
        a::Declaration::UnfoldingDecl(_) | a::Declaration::PatternSynDef(_) => Ok(()),

        // `A.Primitive i x e -> meta $ checkPrimitive i x e`.
        a::Declaration::Primitive(p) => {
            undo_on_error(tc, |tc| crate::error_pretty::opaque_call_ranged(tc, "CheckPrimitive", crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&p.info)), |tc| check_primitive(tc, &p.info, &p.name, &p.ty)))
        }
        // `A.Generalize s i info x e -> meta $ inConcreteMode $ checkGeneralize s i info x e`.
        //
        // Same undo scope as `check_data_def`: `check_generalize` runs
        // `TypeChecking/Generalize.hs`, which writes a whole record type into
        // the signature before it knows whether the generalisation will
        // succeed, and a failure part-way through must not leave that record
        // behind for the next declaration to resolve against.
        a::Declaration::Generalize(g) => undo_on_error(tc, |tc| check_generalize(tc, g)),
        // `A.Pragma i p -> none $ checkPragma i p`.
        a::Declaration::Pragma(p) => check_pragma(tc, &p.range, &p.pragma),
        // `A.Apply i er x mapp ci d -> meta $ checkSectionApplication i er x mapp ci d`.
        //
        // Same undo scope as `check_data_def` and friends: `applySection`
        // writes a whole module's worth of definitions and sections into the
        // signature, and a failure part-way through must not leave half a copy
        // behind for the next declaration to resolve against.
        a::Declaration::Apply(ap) => undo_on_error(tc, |tc| {
            crate::error_pretty::opaque_call_ranged(tc, "CheckSectionApplication", crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&ap.info)), |tc| {
                check_section_application(tc, &ap.erased, &ap.name, &ap.application, &ap.copy_info)
            })
        }),
        // `A.FunDef i x cs -> impossible $ check x i $ checkFunDef i x cs`.
        //
        // Same undo scope as `check_data_def`/`check_rec_def`, and for the
        // same reason: `def::check_fun_def` writes the completed definition
        // into the signature, and a later failure in the same declaration
        // (`check_solved`, `mutual_checks`) must not leave it there.
        a::Declaration::FunDef(f) => undo_on_error(tc, |tc| {
            check_maybe_abstractly(tc, &f.info, |tc| {
                crate::rules::def::check_fun_def(tc, &f.info, &f.name, f.clauses.as_slice())
            })
        }),
        // `A.DataDef i x pc uc ps cs -> impossible $ check x i $ checkDataDef i x pc uc ps cs`
        a::Declaration::DataDef(d) => check_data_def(tc, d),
        // `A.RecDef i x pc uc eta dir ps tel cs -> impossible $ check x i $ checkRecDef …`
        a::Declaration::RecDef(r) => check_rec_def(tc, r),
        // `A.UnquoteDecl mi is xs e -> checkMaybeAbstractly is $ checkUnquoteDecl mi is xs e`
        // `A.UnquoteDef is xs e     -> impossible $ checkMaybeAbstractly is $ checkUnquoteDef is xs e`
        //
        // Same undo scope as `A.FunDef`: `defineFun` writes definitions into
        // the signature, and a later failure must not leave them there.
        // `NON_COVERING` before an `unquoteDecl`: the scope checker wraps the
        // declaration in its own `A.Mutual mi` (`ConcreteToAbstract.hs:2167`),
        // so [`check_mutual`] has set `eCoverageCheck` (`Rules/Decl.hs:881`)
        // by the time `tcDefineFun`'s `checkFunDef` reaches the coverage
        // check (`Coverage.hs:211`).  Nothing more is set here.
        a::Declaration::UnquoteDecl(u) => undo_on_error(tc, |tc| {
            check_unquote_abstractly(tc, &u.infos, |tc| {
                crate::reflection::decls::check_unquote_decl(tc, &u.names, &u.expr)
            })
        }),
        a::Declaration::UnquoteDef(u) => undo_on_error(tc, |tc| {
            check_unquote_abstractly(tc, &u.infos, |tc| {
                crate::reflection::decls::check_unquote_decl(tc, &u.names, &u.expr)
            })
        }),
        // ```haskell
        // A.UnquoteData is x uc js cs e -> checkMaybeAbstractly (is ++! js) $ do
        //   Nothing <$ unquoteTop (x:cs) e
        // ```
        // (`Rules/Decl.hs:215-217`).
        a::Declaration::UnquoteData(u) => undo_on_error(tc, |tc| {
            let infos: Vec<a::DefInfo> =
                u.infos.iter().chain(u.con_infos.iter()).cloned().collect();
            check_unquote_abstractly(tc, &infos, |tc| {
                let names: Vec<a::name::QName> =
                    std::iter::once(&u.name).chain(u.con_names.iter()).cloned().collect();
                crate::reflection::decls::check_unquote_decl(tc, &names, &u.expr)
            })
        }),
    }
}

/* -------------------------------------------------------------------------- */
/* checkPragma                                                                */
/* -------------------------------------------------------------------------- */

/// `checkPragma r p`.
///
/// # Which pragmas are accepted, and why the rest raise
///
/// A pragma that this build silently ignored would be a **wrong accept in the
/// worst shape**: `{-# BUILTIN LEVELMAX _⊔_ #-}` dropped on the floor means
/// `Level` exists as a postulate and is not registered as the builtin, so
/// level arithmetic silently stops being Agda's, and *every* module checked
/// afterwards is certified against arithmetic that may differ.  So the default
/// here is to raise, and an arm is added only where the pragma's upstream
/// effect is either reproduced exactly or provably empty for type checking.
///
/// | pragma | upstream | here |
/// |---|---|---|
/// | `BUILTIN` (has a definition) | `bindBuiltin` | [`crate::rules::builtin::bind_builtin`], which refuses any builtin not in its table |
/// | `BUILTIN` (declares its name) | `bindBuiltinNoDef` | [`crate::rules::builtin::bind_builtin_no_def`], likewise |
/// | `BUILTIN FROMNAT`/`FROMNEG`/`FROMSTRING` | `return ()` — already bound by the scope checker | `Ok(())` |
/// | `OPTIONS` | `uselessPragma`: a *warning*, "only allowed at beginning of file" | `Ok(())`; a pragma upstream merely warns about must not be an error here |
/// | everything else | a real effect on the signature | `NotImplemented`, one message per pragma |
///
/// `COMPILE`, `FOREIGN`, `STATIC`, `INLINE`, `INJECTIVE`,
/// `NOT_PROJECTION_LIKE` and `OVERLAP` all write a field of a `Definition`
/// that this build never reads, so accepting them would be *almost* safe —
/// but "almost" is the wrong standard while the goal is a certificate, and
/// `INLINE` in particular changes `AllowedReductions::INLINE`, i.e. what
/// reduces.  They raise until their field has a reader.
///
/// `REWRITE` and `DISPLAY` are not near-misses at all: `addRewriteRules`
/// installs equations the conversion checker must then respect, and
/// `checkDisplayPragma` installs a display form; ignoring the first is
/// unsound in the accepting direction the moment a proof relies on it.
///
/// # The non-`BUILTIN` arms are not reachable yet, and that is not this
/// function's gap
///
/// `agda_syntax`'s `scope_check_pragma` produces an `A.Pragma` for a `BUILTIN`
/// and **drops every other concrete pragma**, so today nothing but the two
/// `BUILTIN` arms and `OPTIONS` can arrive here.  The arms below are written
/// anyway, and are the right thing to write: the moment the scope checker
/// stops dropping a pragma, the choice of what to do with it has to already be
/// made *here* rather than being decided by whoever happens to land that
/// change.  Until then the compensating gate is `agda-cli`'s `certifiable`,
/// which refuses to certify any file containing a pragma at all.
///
/// # Deviation from the Haskell original
///
/// Upstream wraps the whole thing in `traceCall (CheckPragma r p)`.
/// [`Call`](crate::monad::base::Call) has no such variant and adding one is
/// not this function's to do; the range is on the enclosing declaration
/// either way.
/// `warning $ OldBuiltin b new` (`Rules/Builtin.hs:905-917`), under
/// `traceCall (CheckPragma r p)`:
///
/// ```haskell
/// OldBuiltin old new -> fwords $
///   "Builtin " ++ getBuiltinId old ++ " no longer exists. " ++
///   "It is now bound by BUILTIN " ++ getBuiltinId new
/// ```
///
/// (`Pretty/Warning.hs:232`.)  The frame is `when checking the pragma BUILTIN
/// B x`, where `toConcrete` of the resolved name is that of its first
/// candidate (`instance ToConcrete ResolvedName`, `AbstractToConcrete.hs`).
fn old_builtin(
    tc: &mut Tc<'_>,
    r: &agda_syntax::position::Range,
    b: BuiltinId,
    new: BuiltinId,
    x: &agda_syntax::scope::base::ResolvedName,
) -> TCM<()> {
    use agda_syntax::common::pretty::{fsep, pwords, render};
    use agda_syntax::scope::base::ResolvedName;
    let message = render(&fsep(pwords(&format!(
        "Builtin {} no longer exists. It is now bound by BUILTIN {}",
        b.as_str(),
        new.as_str()
    ))));
    let head = match x {
        ResolvedName::DefinedName(_, d, a::Suffix::NoSuffix) => Some(&d.name),
        ResolvedName::FieldName(xs) => xs.iter().next().map(|d| &d.name),
        ResolvedName::ConstructorName(_, xs) => xs.iter().next().map(|d| &d.name),
        _ => None,
    };
    match head {
        Some(q) => {
            let q = tc.st.terms.intern_qname(q.clone());
            crate::warning_pretty::warn_in_pragma(tc, "OldBuiltin", r, &message, q, |n| {
                format!("BUILTIN {} {n}", b.as_str())
            });
        }
        // A name `toConcrete` prints some other way: the body alone.
        None => {
            let range = tc.st.side.intern_range(r.clone());
            tc.st.warn(crate::monad::state::TCWarning {
                name: "OldBuiltin",
                range,
                message: message.into(),
                context: None,
                deferred: true,
                terms: crate::monad::state::PrintedTerms::No,
            });
        }
    }
    Ok(())
}

fn check_pragma(tc: &mut Tc<'_>, r: &agda_syntax::position::Range, p: &a::Pragma) -> TCM<()> {
    // `traceCall (CheckPragma r p)`, for error rendering only.
    crate::error_pretty::opaque_call_ranged(tc, crate::error_pretty::CHECK_PRAGMA, crate::monad::base::CallRange::of(r.clone()), |tc| {
        check_pragma_(tc, r, p)
    })
}

/// `DuplicateBuiltinBinding b x y` raised by `bindBuiltinName` under
/// `traceCall (CheckPragma r (BuiltinPragma b x))`, rendered as `agda`
/// prints it (`Errors.hs:673`, `Pretty/Call.hs:155`):
///
/// ```haskell
/// DuplicateBuiltinBinding b x y -> fsep $
///   pwords "Duplicate binding for built-in thing" ++ [pretty b <> comma] ++
///   pwords "previous binding to" ++ [prettyTCM x]
/// ```
///
/// over `when checking the pragma BUILTIN b x`, `x` the previous binding
/// (`bindBuiltinName b x = … Just (Builtin y) -> typeError $
/// DuplicateBuiltinBinding b y x`).  Ported for a previous binding that is
/// a definition or constructor alone (`prettyTCM` of `Def q []` is `q` as
/// the scope spells it) and a pragma name the scope spells; anything else
/// keeps the tag-only `GenericError`.  Any other error passes through.
fn duplicate_builtin_binding(
    tc: &mut Tc<'_>,
    e: TCErr,
    b: BuiltinId,
    old: Option<crate::syntax_internal::TermId>,
    x: &agda_syntax::scope::base::ResolvedName,
) -> TCErr {
    use agda_syntax::common::pretty::{fsep, pwords, text, vcat};
    use agda_syntax::scope::base::ResolvedName;
    let TCErr::TypeError(d) = &e else { return e };
    if !matches!(&d.kind, TypeError::GenericError(m) if m.starts_with("DuplicateBuiltinBinding: ")) {
        return e;
    }
    let Some(old) = old else { return e };
    // `toConcrete` of the reified `Def q []` / `Con c []`: `knownIdent
    // Function` / `knownIdent (Constructor Inductive)`
    // (`AbstractToConcrete.hs:831,839`).
    use agda_syntax::common::aspect::{Induction as AspInduction, NameKind};
    let (old_name, old_kind) = match tc.st.terms.view(old) {
        crate::syntax_internal::Term::Def(q, _) if tc.st.terms.spine(old).is_empty() => (q, NameKind::Function),
        crate::syntax_internal::Term::Con(c, _, _) if tc.st.terms.spine(old).is_empty() => {
            (tc.st.terms.con_head(c).name, NameKind::Constructor(AspInduction::Inductive))
        }
        _ => return e,
    };
    let new_name = match x {
        ResolvedName::DefinedName(_, d, a::Suffix::NoSuffix) => Some(&d.name),
        ResolvedName::FieldName(xs) => xs.iter().next().map(|d| &d.name),
        ResolvedName::ConstructorName(_, xs) => xs.iter().next().map(|d| &d.name),
        _ => None,
    };
    let Some(new_name) = new_name else { return e };
    let new_name = tc.st.terms.intern_qname(new_name.clone());
    // `printing_scope`'s `enabled` gate is `-W`'s, for warnings; an error is
    // printed whatever the warning flags say, so the gate is lifted here.
    let enabled = tc.st.printing.enabled.take();
    let docs = crate::warning_pretty::printing_scope(tc, "DuplicateBuiltinBinding").and_then(|scope| {
        // `prettyTCM x`, `x` the previous binding's term.
        let old_doc = crate::interaction::abs_to_con::known_ident_doc(
            tc.st,
            old_name,
            old_kind,
            text(crate::warning_pretty::qname_in_scope(tc, &scope, old_name)?),
        );
        let frame = crate::warning_pretty::pragma_frame_doc(tc, "DuplicateBuiltinBinding", new_name, |n| {
            crate::warning_pretty::builtin_pragma_doc(b.as_str(), n)
        })?;
        Some((old_doc, frame))
    });
    tc.st.printing.enabled = enabled;
    let Some((old_doc, frame)) = docs else { return e };
    let mut ws = pwords("Duplicate binding for built-in thing");
    // `pretty b <> comma`.
    ws.push(text(b.as_str()).beside(agda_syntax::common::pretty::comma()));
    ws.extend(pwords("previous binding to"));
    ws.push(old_doc);
    let body = agda_syntax::common::pretty::render_noted(&vcat([fsep(ws), frame]));
    let mut d = d.clone();
    d.kind = TypeError::Rendered { name: "DuplicateBuiltinBinding", body: body.into() };
    TCErr::TypeError(d)
}

fn check_pragma_(tc: &mut Tc<'_>, r: &agda_syntax::position::Range, p: &a::Pragma) -> TCM<()> {
    match p {
        // ```haskell
        // A.BuiltinPragma rb x
        //   | any isUntypedBuiltin b -> return ()
        //   | Just b' <- b -> bindBuiltin b' x
        //   | otherwise -> typeError $ NoSuchBuiltinName ident
        // ```
        a::Pragma::BuiltinPragma(p) => {
            let (rb, x) = &**p;
            let Some(b) = BuiltinId::by_id(rb.thing.as_str()) else {
                return Err(no_such_builtin_name(rb.thing.as_str()));
            };
            let old = crate::monad::builtin::get_builtin(tc.st, b);
            if crate::rules::builtin::is_untyped_builtin(b) {
                // Upstream `bindUntypedBuiltin`s these in the *scope* checker
                // and `checkPragma` then does nothing.  This port's scope
                // checker does not reach the builtin table, so the binding
                // happens here instead; the observable effect is the same, and
                // the duplicate check `bindBuiltinName` performs is not lost.
                return crate::rules::builtin::bind_untyped_builtin(tc, b, x)
                    .map_err(|e| duplicate_builtin_binding(tc, e, b, old, x));
            }
            // `bindBuiltin`'s first arms (`Rules/Builtin.hs:905-909`), in the
            // top context:
            //
            // ```haskell
            // if | b == builtinRefl  -> warning $ OldBuiltin b builtinEquality
            //    | b == builtinZero  -> now builtinNat b
            //    | b == builtinSuc   -> now builtinNat b
            //    | b == builtinNil   -> now builtinList b
            //    | b == builtinCons  -> now builtinList b
            //   where now new b = warning $ OldBuiltin b new
            // ```
            //
            // A warning and nothing else: the name is not bound.  (Under a
            // context `bind_builtin` decides first, as upstream does.)
            let new = match b {
                BuiltinId::BuiltinRefl => Some(BuiltinId::BuiltinEquality),
                BuiltinId::BuiltinZero | BuiltinId::BuiltinSuc => Some(BuiltinId::BuiltinNat),
                BuiltinId::BuiltinNil | BuiltinId::BuiltinCons => Some(BuiltinId::BuiltinList),
                _ => None,
            };
            if let (Some(new), true) = (new, tc.env.context.len() == 0) {
                return old_builtin(tc, r, b, new, x);
            }
            crate::rules::builtin::bind_builtin(tc, b, x)
                .map_err(|e| duplicate_builtin_binding(tc, e, b, old, x))
        }
        // ```haskell
        // A.BuiltinNoDefPragma rb _kind x
        //   | Just b' <- builtinById b -> bindBuiltinNoDef b' x
        //   | otherwise -> typeError $ NoSuchBuiltinName b
        // ```
        a::Pragma::BuiltinNoDefPragma(p) => {
            let (rb, _kind, x) = &**p;
            let Some(b) = BuiltinId::by_id(rb.thing.as_str()) else {
                return Err(no_such_builtin_name(rb.thing.as_str()));
            };
            crate::rules::builtin::bind_builtin_no_def(tc, b, x)
        }
        // ```haskell
        // A.OptionsPragma{} -> uselessPragma $
        //   "OPTIONS pragma only allowed at beginning of file, before top module declaration"
        // ```
        // (`Rules/Decl.hs:849`).  A benign warning, raised under
        // `traceCall (CheckPragma r p)`, whose `prettyTCM` is "when checking
        // the pragma OPTIONS …" (`Pretty/Call.hs`); the options themselves are
        // **not** applied — only the file-head pragmas set options.
        a::Pragma::OptionsPragma(opts) => {
            // `traceCall (CheckPragma r p)` sets the current range to `r`.
            let range = tc.st.side.intern_range(r.clone());
            let mut ctx = String::from("when checking the pragma OPTIONS");
            for o in opts.iter() {
                ctx.push(' ');
                ctx.push_str(o);
            }
            tc.st.warn(crate::monad::state::TCWarning {
                deferred: false,
                terms: crate::monad::state::PrintedTerms::No,
                name: "UselessPragma",
                range,
                message: "OPTIONS pragma only allowed at beginning of file, before top \
                          module declaration"
                    .into(),
                context: Some(ctx.into()),
            });
            Ok(())
        }
        // `A.RewritePragma _ qs -> addRewriteRules qs` (`Rules/Decl.hs:816`).
        // `addRewriteRules []` checks nothing and adds nothing (every name may
        // have been dropped by the scope checker's `unambiguousConOrDef`). A rule that
        // passes every ported check is refused; see `crate::rewriting`.
        a::Pragma::RewritePragma(p) => {
            let qs: Vec<_> = p.1.iter().map(|x| tc.st.terms.intern_qname(x.clone())).collect();
            // `getRange q` for `checkRewriteRule`'s `setCurrentRange q`
            // (`Rewriting.hs:225`): the name as written in the pragma.
            let ranges: Vec<_> = p
                .1
                .iter()
                .map(|x| tc.st.side.intern_range(agda_syntax::position::HasRange::range(x)))
                .collect();
            // `prettyTCM (CheckPragma _ p)` (`Pretty/Call.hs:155`): "when
            // checking the pragma REWRITE x y", printed by the warnings
            // raised under it (`rewriting::pragma_frame`).
            let frame: Option<std::rc::Rc<[_]>> = (!qs.is_empty()).then(|| qs.as_slice().into());
            // `traceCall (CheckPragma r p)` sets the current range to `r`
            // (`Rules/Decl.hs:~800`, `Monad/Trace.hs` traceCall), so the
            // warnings raised outside the per-name `setCurrentRange q`
            // (`ConfluenceForCubicalNotSupported`) carry the pragma's range.
            let prange = tc.st.side.intern_range(r.clone());
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).range = prange,
                |tc| crate::rewriting::add_rewrite_rules(tc, &qs, &ranges, frame),
            )
        }

        // ```haskell
        // A.CompilePragma b x s -> do
        //   -- Check that x resides in the same module (or a child) as the pragma.
        //   x' <- defName <$> getConstInfo x
        //   ifM ((x' `isInModule`) <$> currentModule)
        //     (addPragma (rangedThing b) x s)
        //     (uselessPragma "COMPILE pragmas must appear in the same module …")
        // ```
        //
        // `addPragma` is `modifySignature . addCompilerPragma`
        // (`Monad/Signature.hs:254`) and nothing else: no validation, no
        // error, no check that the backend exists.  Its only reader is
        // `getUniqueCompilerPragma`, which only backends call, and this build
        // has none — so the *recorded* pragma would be a field with no reader,
        // which the port's memory rules forbid.  What is ported is the half
        // that can reject: the `isInModule` guard.
        //
        // Measured against `agda` 2.9.0 before any of this was written, since
        // it is the whole design: typechecking without a backend loaded,
        // `{-# COMPILE JS … #-}`, `{-# COMPILE GHC … #-}`,
        // `{-# COMPILE NoSuchBackend … #-}` and `{-# FOREIGN NoSuchBackend … #-}`
        // all **exit 0 in silence**.  An unknown backend name is not an error
        // and not even a warning; only an unresolvable *name* warns, and that
        // is the scope checker's arm, not this one.
        //
        // # The `else` branch
        //
        // `uselessPragma` is `warning . UselessPragma r` (`Rules/Decl.hs:803`),
        // a benign warning raised under `traceCall (CheckPragma r p)`: the
        // pragma's range, the fixed text (a `Doc` from a string literal, so
        // one unbroken line), and the frame `when checking the pragma COMPILE
        // GHC x …` (`crate::warning_pretty::warn_in_pragma`).  Checking goes
        // on; `test/Succeed/Issue215`.
        a::Pragma::CompilePragma(p) => {
            let (backend, x, text) = &**p;
            let q = tc.st.terms.intern_qname(x.clone());
            // `defName <$> getConstInfo x`.
            let Some(name) = tc
                .st
                .def_id(q)
                .and_then(|d| tc.st.definition(d))
                .map(|d| d.name)
            else {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::NoSuchName(q),
                );
            };
            // `(x' `isInModule`) <$> currentModule`.
            //
            // **A `None` current module accepts.**  It means this declaration
            // was not reached through [`with_current_module`], and the only
            // caller that does that is `agda_cli::typecheck`'s `seed_decls`,
            // which flattens an imported module's `ScopedDecl`s and
            // parameter-free `Section`s and hands `check_decl` the individual
            // declarations — deliberately, so that one unported declaration
            // skips rather than losing the whole module.  With nothing to
            // compare against there is nothing this guard can decide, and the
            // honest answer is upstream's exit code: both branches of
            // `ifM` exit 0 in `agda` (the `else` is `uselessPragma`, a benign
            // warning), so accepting matches it and refusing would refuse
            // every imported module that carries a `COMPILE` pragma —
            // `Agda.Builtin.Bool` among them, measured.  What is lost is the
            // `-Werror` promotion of that warning for a pragma inside an
            // *import*; it is still caught for the file being checked.
            let in_module = tc.env.cold.current_module.is_none_or(|m| {
                let cur = tc.st.side.module(m).clone();
                tc.st.terms.qname(name).is_in_module(&cur)
            });
            if !in_module {
                // `C.CompilePragma r b x s` prints `hsep ["COMPILE", b, x,
                // textNonEmpty s]` (`Concrete/Pretty.hs`).
                crate::warning_pretty::warn_in_pragma(
                    tc,
                    "UselessPragma",
                    r,
                    "COMPILE pragmas must appear in the same module as their corresponding definitions,",
                    q,
                    |n| {
                        let mut s = format!("COMPILE {} {n}", backend.thing);
                        if !text.is_empty() {
                            s.push(' ');
                            s.push_str(text);
                        }
                        s
                    },
                );
            }
            Ok(())
        }
        // `A.ForeignPragma rb s -> addForeignCode (rangedThing rb) s`, which
        // is `modifyTCLens stForeignCode $ Map.insertWith (<>) backend [code]`
        // and nothing else.  `stForeignCode`'s only readers are the GHC and JS
        // backends' `getForeignCode`; this build has none, so there is nothing
        // to record and nothing that could read it.  No check upstream, so
        // none here — an unknown backend name is accepted in silence by `agda`
        // too (measured; see the `CompilePragma` arm above).
        a::Pragma::ForeignPragma(_) => Ok(()),
        // `Rules/Decl.hs:825-835`:
        //
        // ```haskell
        // A.StaticPragma x -> do
        //   def <- ignoreAbstractMode $ getConstInfo x
        //   case theDef def of
        //     Function{} -> markStatic x
        //     _          -> uselessPragma "STATIC directive only applies to functions"
        // A.InjectiveForInferencePragma x -> do
        //   … Function{} -> markFirstOrder x
        //     _ -> uselessPragma "INJECTIVE_FOR_INFERENCE directive only applies to functions"
        // ```
        //
        // `funStatic`'s one reader is the treeless compiler
        // (`Compiler/ToTreeless.hs:576`), and `funFirstOrder`'s is
        // `Conversion.hs:204`, only under `--no-require-unique-meta-solutions`,
        // which this build refuses.  Both flags are recorded all the same.
        a::Pragma::StaticPragma(x) | a::Pragma::InjectiveForInferencePragma(x) => {
            let (word, bit) = match p {
                a::Pragma::StaticPragma(_) => ("STATIC", crate::monad::state::FunctionFlags::STATIC),
                _ => ("INJECTIVE_FOR_INFERENCE", crate::monad::state::FunctionFlags::FIRST_ORDER),
            };
            let q = tc.st.terms.intern_qname((**x).clone());
            let Some(did) = tc.st.def_id(q) else {
                return crate::rules::type_error(tc, crate::monad::base::TypeError::NoSuchName(q));
            };
            let (direct, is_fun) = tc.st.definition(did).map_or((false, false), |d| {
                let mut dd = &d.the_def;
                while let Defn::AbstractDefn(inner) = dd {
                    dd = inner;
                }
                (matches!(d.the_def, Defn::Function(_)), matches!(dd, Defn::Function(_)))
            });
            if is_fun && !direct {
                return Err(TCErr::NotImplemented(
                    "a STATIC or INJECTIVE_FOR_INFERENCE pragma on a function stored \
                     under an AbstractDefn wrapper",
                ));
            }
            if is_fun {
                tc.st.patch_defn(did, DefnPatch::FunFlag(bit, true));
            } else {
                crate::warning_pretty::warn_in_pragma(
                    tc,
                    "UselessPragma",
                    r,
                    &format!("{word} directive only applies to functions"),
                    q,
                    |n| format!("{word} {n}"),
                );
            }
            Ok(())
        }
        a::Pragma::InjectivePragma(x) => {
            // `markInjective x` (`Rules/Decl.hs:830`, `Monad/Signature.hs:279`)
            // sets `defInjective`, which `injectivePragmaStrategy` reads
            // (`rules::lhs::unify::injective_pragma_strategy`), and nothing
            // else upstream does.  `modifyGlobalDefinition` of a name with no
            // definition is a no-op there too.
            let q = tc.st.terms.intern_qname((**x).clone());
            if let Some(did) = tc.st.def_id(q) {
                tc.st.patch_defn(did, crate::monad::state::DefnPatch::DefInjective(true));
            }
            Ok(())
        }
        // `Rules/Decl.hs:842`:
        //
        // ```haskell
        // A.InlinePragma b x -> do
        //   def <- ignoreAbstractMode $ getConstInfo x
        //   case theDef def of
        //     Function{} -> markInline b x
        //     d@Constructor{ conSrcCon } | copatternMatchingAllowed conSrcCon
        //       -> modifyGlobalDefinition x $ set lensTheDef d{ conInline = b }
        //     _ -> uselessPragma $ … "INLINE directive only works on functions
        //            or constructors of records that allow copattern matching"
        // ```
        //
        // `b` is `INLINE` (true) versus `NOINLINE` (false); both write the same
        // flag, so `NOINLINE` after `INLINE` really does turn it off again —
        // `test/Succeed/Issue6660-greet-inline-scoping.agda` alternates them.
        //
        // The `uselessPragma` arm is a benign warning (exit 0), raised under
        // `traceCall (CheckPragma r p)`: `test/Succeed/Issue6660-data-constructor`.
        a::Pragma::InlinePragma(b, x) => {
            let b = *b;
            let q = tc.st.terms.intern_qname((**x).clone());
            let Some(did) = tc.st.def_id(q) else {
                return crate::rules::type_error(tc, crate::monad::base::TypeError::NoSuchName(q));
            };
            // `ignoreAbstractMode`: look through an `AbstractDefn` wrapper.
            let kind = tc.st.definition(did).map(|d| {
                let mut dd = &d.the_def;
                while let Defn::AbstractDefn(inner) = dd {
                    dd = inner;
                }
                match dd {
                    Defn::Function(_) => 1u8,
                    Defn::Constructor(c) => {
                        use agda_syntax::common::CopatternMatchingAllowed;
                        if tc.st.terms.con_head(c.src_con).data_record.copattern_matching_allowed() {
                            2
                        } else {
                            0
                        }
                    }
                    _ => 0,
                }
            });
            match kind {
                Some(1) => {
                    tc.st.patch_defn(did, DefnPatch::FunInline(b));
                    Ok(())
                }
                Some(2) => {
                    tc.st.patch_defn(did, DefnPatch::ConInline(b));
                    Ok(())
                }
                // `uselessPragma $ P.text $ applyUnless b ("NO" ++) "INLINE
                // directive only works on …"` (`Rules/Decl.hs:848`): the
                // warning, and nothing is marked.
                Some(_) => {
                    let word = if b { "INLINE" } else { "NOINLINE" };
                    crate::warning_pretty::warn_in_pragma(
                        tc,
                        "UselessPragma",
                        r,
                        &format!(
                            "{word} directive only works on functions or constructors of \
                             records that allow copattern matching"
                        ),
                        q,
                        |n| format!("{word} {n}"),
                    );
                    Ok(())
                }
                None => Err(TCErr::NotImplemented(
                    "INLINE on a name whose definition is not in the signature",
                )),
            }
        }
        // `Rules/Decl.hs:836`:
        //
        // ```haskell
        // A.NotProjectionLikePragma qn -> do
        //   def <- ignoreAbstractMode $ getConstInfo qn
        //   case theDef def of
        //     it@Function{} ->
        //       modifyGlobalDefinition qn $ \def -> def { theDef = it { funProjection = Left NeverProjection } }
        //     _ -> uselessPragma "NOT_PROJECTION_LIKE directive only applies to functions"
        // ```
        //
        // # Deviation: a function that already has a `Projection` is refused
        //
        // Upstream overwrites `funProjection` whatever it held.  On a function
        // `makeProjection` has *already* made projection-like (the pragma
        // follows the definition, and a non-mutual definition's
        // `checkProjectionLikeness_` ran when its own block closed), that
        // leaves clauses with their parameters dropped under a definition no
        // longer marked as dropping them: measured with `agda` 2.9.0, the
        // manual's own example shape `get : (n : Nat) (p : P n) → Bool` with
        // the pragma after it makes `get 3 (mk true)` reduce to `3`.  On a
        // proper field it turns a postfix projection into a function with no
        // clauses.  Neither is a state this port can reason about, so both
        // are refusals; the `Left` case (the pragma inside the mutual block,
        // before `mutualChecks`, or on a function that was never a candidate)
        // is upstream's.
        a::Pragma::NotProjectionLikePragma(x) => {
            let q = tc.st.terms.intern_qname((**x).clone());
            let Some(did) = tc.st.def_id(q) else {
                return crate::rules::type_error(tc, crate::monad::base::TypeError::NoSuchName(q));
            };
            let has_proj = match tc.st.definition(did).map(|d| {
                let mut dd = &d.the_def;
                while let Defn::AbstractDefn(inner) = dd {
                    dd = inner;
                }
                match dd {
                    Defn::Function(f) => Some(f.projection.is_some()),
                    _ => None,
                }
            }) {
                Some(Some(p)) => p,
                // `uselessPragma "NOT_PROJECTION_LIKE directive only applies
                // to functions"`.
                _ => {
                    crate::warning_pretty::warn_in_pragma(
                        tc,
                        "UselessPragma",
                        r,
                        "NOT_PROJECTION_LIKE directive only applies to functions",
                        q,
                        |n| format!("NOT_PROJECTION_LIKE {n}"),
                    );
                    return Ok(());
                }
            };
            if has_proj {
                return Err(TCErr::NotImplemented(
                    "NOT_PROJECTION_LIKE on a function that is already a projection or \
                     projection-like (Rules/Decl.hs:840 would leave its dropped clauses \
                     under a non-projection)",
                ));
            }
            tc.st
                .patch_defn(did, crate::monad::state::DefnPatch::FunNeverProjection(true));
            Ok(())
        }
        // `Rules/Decl.hs:852`:
        //
        // ```haskell
        // A.OverlapPragma q new -> do
        //   ifNotM ((q `isInModule`) <$> currentModule)
        //     (uselessPragma =<< fsep (pwords "This" ++! [pretty new] ++
        //        pwords "pragma must appear in the same module as the definition of" ++
        //        [prettyTCM q]))
        //   {- else -} do
        //   def <- getConstInfo q
        //   case defInstance def of
        //     Just i@InstanceInfo{ instanceOverlap = DefaultOverlap } ->
        //       modifyGlobalDefinition q \x -> x { defInstance = Just i{ instanceOverlap = new } }
        //     Just InstanceInfo{ instanceOverlap = old } -> typeError $ DuplicateOverlapPragma q old new
        //     Nothing -> uselessPragma =<< pretty new <+> "pragma can only be applied to instances"
        // ```
        //
        // # The module test with no current module
        //
        // `agda_cli::typecheck`'s import driver checks an imported module's
        // top-level declarations without [`with_current_module`], so there is
        // no current module to compare with.  The scope checker runs the same
        // test (`concrete_to_abstract::scope_check_pragma`, which has the
        // module) and drops the pragma with the same warning, so a pragma
        // that reaches here with no current module already passed it.
        a::Pragma::OverlapPragma(p) => {
            let (x, new) = (&p.0, p.1);
            let q = tc.st.terms.intern_qname(x.clone());
            // `traceCall (CheckPragma r p)` (`Rules/Decl.hs:804`) sets the
            // current range to `r`, which is where a warning is printed
            // (`warning'_`, `Warnings.hs:100`).
            let range = tc.st.side.intern_range(r.clone());
            let in_module = match tc.env.cold.current_module {
                Some(m) => {
                    let cur = tc.st.side.module(m).clone();
                    x.is_in_module(&cur)
                }
                // An imported module: its scope check made the test (see
                // above).  The checked file's own pragmas are tested here,
                // and need the module.
                None if tc.st.printing.top_module.is_some() => {
                    return Err(TCErr::NotImplemented(
                        "an OVERLAP pragma of the checked file with no current module",
                    ))
                }
                None => true,
            };
            // `prettyTCM (CheckPragma _ p)` (`Pretty/Call.hs:155`):
            // `"when checking the pragma" <+> prettyA p`, and the concrete
            // pragma is `OverlapPragma r [x] mode`, printed `MODE [x]`.
            // `x` goes through `abstractToConcrete`; only a name defined
            // directly in the current module is printed here (it is then
            // unqualified), and any other gets no frame rather than a
            // guessed qualification.
            let frame: Option<Box<str>> = tc.env.cold.current_module.and_then(|m| {
                (tc.st.side.module(m) == &x.module_name)
                    .then(|| format!("when checking the pragma {new} [{}]", x.name.concrete).into())
            });
            if !in_module {
                // `uselessPragma =<< fsep (pwords "This" ++ [pretty new] ++
                // pwords "pragma must appear in the same module as the
                // definition of" ++ [prettyTCM q])` (`Rules/Decl.hs:854`),
                // `q` spelled by the scope; with no spelling, nothing is
                // printed.
                use agda_syntax::common::pretty::{fsep, pwords, render, text};
                let name = crate::warning_pretty::printing_scope(tc, "UselessPragma")
                    .and_then(|scope| crate::warning_pretty::qname_in_scope(tc, &scope, q));
                match name {
                    Some(n) => {
                        let mut ws = pwords("This");
                        ws.push(text(new.to_string()));
                        ws.extend(pwords("pragma must appear in the same module as the definition of"));
                        ws.push(text(n));
                        let message = render(&fsep(ws));
                        crate::warning_pretty::warn_in_pragma(tc, "UselessPragma", r, &message, q, |n| {
                            format!("{new} [{n}]")
                        });
                    }
                    None => tc.st.warn(crate::monad::state::TCWarning {
                        deferred: true,
                        terms: crate::monad::state::PrintedTerms::No,
                        context: None,
                        name: "UselessPragma",
                        range,
                        message: "".into(),
                    }),
                }
                return Ok(());
            }
            // `getConstInfo q`.
            let Some(d) = tc.st.def_id(q) else {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::NoSuchName(q),
                );
            };
            let Some((class, old)) = tc
                .st
                .definition(d)
                .map(|def| (def.instance, def.instance_overlap))
            else {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::NoSuchName(q),
                );
            };
            match class {
                Some(_) if old == agda_syntax::common::OverlapMode::DefaultOverlap => {
                    tc.st.patch_defn(
                        d,
                        crate::monad::state::DefnPatch::DefInstanceOverlap(new),
                    );
                    Ok(())
                }
                Some(_) => crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::DuplicateOverlapPragma(q, old, new),
                ),
                None => {
                    tc.st.warn(crate::monad::state::TCWarning {
                        deferred: false,
                        terms: crate::monad::state::PrintedTerms::No,
                        context: frame,
                        name: "UselessPragma",
                        range,
                        message: format!("{new} pragma can only be applied to instances").into(),
                    });
                    Ok(())
                }
            }
        }
        // `checkDisplayPragma` (`Rules/Display.hs:27`) only installs a
        // display form, which only the printer reads: verdicts never depend
        // on it, and every problem it finds is the `InvalidDisplayForm`
        // warning.  The form goes into the signature's table and from there
        // into the module's interface.  A form this port cannot build is
        // counted, and a printer that sees the count refuses.
        a::Pragma::DisplayPragma(d) => {
            if !matches!(crate::interaction::display_form::check_display_pragma(tc, d), Ok(true)) {
                let x = tc.st.terms.intern_qname(d.name.clone());
                tc.st.fail_pragma_display_form(x);
            }
            Ok(())
        }
    }
}

/// `NoSuchBuiltinName`, rendered as `monad/builtin.rs`'s errors are; see its
/// deviation note on why the shared `TypeError` enum is not widened here.
fn no_such_builtin_name(s: &str) -> TCErr {
    TCErr::TypeError(Box::new(crate::monad::base::TypeErrorData {
        call: None,
        range: crate::monad::base::RangeId::NONE,
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: crate::monad::context::CheckpointId::ROOT,
        site: 0,
        kind: TypeError::GenericError(
            format!("NoSuchBuiltinName: There is no built-in thing called {s}").into_boxed_str(),
        ),
    }))
}

/* -------------------------------------------------------------------------- */
/* checkDataDef / checkRecDef                                                 */
/* -------------------------------------------------------------------------- */

/// `A.DataDef i x pc uc ps cs -> impossible $ check x i $ checkDataDef i x pc uc ps cs`.
///
/// # Why the undo scope
///
/// [`data::check_data_def`](crate::rules::data::check_data_def) registers the
/// data type as a `Defn::Datatype` with **no constructors** before it checks
/// any of them — it has to, because `constructs` resolves the constructors'
/// target against the entry it finds in the signature.  Upstream does the same
/// thing and leaves the half-built `Datatype` behind on failure, because its
/// `checkDecl` is inside `Imports.createInterface`'s state rollback anyway.
/// There is no such enclosing rollback here, so the scope is taken at the
/// point where the partial state is created.
///
/// The `PatternErr` asymmetry is [`try_speculative`](crate::monad::base::try_speculative)'s
/// and upstream's `catchError`: a pattern violation keeps whatever pruning it
/// managed (Agda issue #2978).  It is re-raised either way — this combinator
/// undoes state, it does not swallow errors, which is the difference between
/// it and `try_speculative`.
///
/// Upstream's `check x i` is `Bench.billTo` plus [`check_maybe_abstractly`].
fn check_data_def(tc: &mut Tc<'_>, d: &a::decl::DataDef) -> TCM<()> {
    undo_on_error(tc, |tc| {
        check_maybe_abstractly(tc, &d.info, |tc| {
            crate::rules::data::check_data_def(
                tc,
                &d.info,
                &d.name,
                d.positivity_check,
                d.universe_check,
                &d.params,
                &d.constructors,
            )
        })
    })
}

/// `A.RecDef i x pc uc eta dir ps tel cs -> impossible $ check x i $ checkRecDef …`.
///
/// # `checkProjs` falls through to `checkDecl`
///
/// Upstream's `checkProjs` walks the record body and hands anything that is
/// not an `A.Field` to `checkDecl` — that is how a `record` body may contain
/// an ordinary definition after the last field.  `Rules/Record.hs` cannot call
/// `Rules/Decl.hs` without a cycle, so the port passes it in as
/// [`record::CheckDecl`](crate::rules::record::CheckDecl); the callback is
/// this module's own [`check_decl`], so a nested declaration gets the full
/// treatment, `in_declaration` included.
///
/// # `A.RecDef`'s `ty` is upstream's `contel`
///
/// Upstream threads the record constructor's telescope (`recordConstructorType
/// fields`) as a separate argument, and `r.ty` is exactly that: the field
/// signatures rebuilt as an `A.Pi` in which **an earlier field is a bound
/// variable**, which is what makes a dependent record checkable.  It used to be
/// unread here, and `record::check_rec_def` re-derived the telescope from the
/// `A.Field` declarations, where a later field's type still names an earlier
/// one as an `A.Proj`.
///
/// The undo scope and the omitted `check x i` are as in [`check_data_def`].
fn check_rec_def(tc: &mut Tc<'_>, r: &a::decl::RecDef) -> TCM<()> {

    undo_on_error(tc, |tc| {
        check_maybe_abstractly(tc, &r.info, |tc| {
            crate::rules::record::check_rec_def(
                tc,
                &r.info,
                &r.name,
                r.positivity_check,
                r.universe_check,
                r.eta,
                &r.directives,
                &r.params,
                &r.ty,
                &r.decls,
                &mut check_decl,
            )
        })
    })
}


/// Run `k`; if it fails, undo everything it did to the state, and **re-raise**.
///
/// Not [`try_speculative`](crate::monad::base::try_speculative): that one
/// returns `Option` and drops the error, which at declaration level would turn
/// a rejection into a silent skip.  The rollback is the same journal and the
/// `PatternErr` asymmetry is the same.
///
/// `k` is `Fn`: after the rollback a type error whose body can be rendered
/// has `k` run a second time from the same state, recording what the
/// printers need (`crate::error_pretty::render_in_place`), and rolled back
/// again.  The error re-raised is the first run's.
fn undo_on_error<T>(tc: &mut Tc<'_>, k: impl Fn(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let mark = tc.st.undo_mark();
    // `setScope` is not journaled: what `k` installs stays installed.
    let scope = crate::rules::term::save_scope(tc);
    match k(tc) {
        Ok(v) => {
            tc.st.commit(mark);
            Ok(v)
        }
        // Deliberately no rollback: see `try_speculative`, issue #2978.
        Err(e @ TCErr::PatternErr(_)) => {
            tc.st.commit(mark);
            Err(e)
        }
        Err(e) => {
            // `RAGDA_UNDO_DEBUG`: the meta counter the declaration started
            // from and the one the rollback leaves (a re-check of the
            // declaration mints the same numbers iff they agree).
            let debug = std::env::var_os("RAGDA_UNDO_DEBUG").is_some();
            let before = mark.metas();
            let first_metas = tc.st.meta_count();
            let first_problems = tc.st.problem_supply();
            tc.st.rollback_keeping_error_warnings(mark);
            if debug {
                eprintln!("UNDODEBUG arm metas-at-start={before} metas-after-rollback={}", tc.st.meta_count());
            }
            // The state is the one `k` started from: check the declaration
            // again to render the error's body, if it is one that has one.
            if crate::error_pretty::renders_in_place(tc, &e, false) {
                crate::rules::term::restore_scope(tc, scope);
                crate::error_pretty::render_in_place(tc, &e, false, (first_metas, first_problems), &k);
            }
            Err(e)
        }
    }
}

/// [`undo_on_error`] for a declaration that had no undo scope before error
/// bodies were rendered in place, and has one only for that: the state is
/// rolled back, and `k` run again, only for an error whose body is rendered
/// (`crate::error_pretty::renders_in_place`, which says what `wider` is).
/// Any other error leaves the state as it always did.
///
/// `keep`: the declaration's failing state stays (a mutual block's, which
/// `handleErr`'s `computeUnsolvedInfo` reads), the second check's standing
/// in for the first's; otherwise the state is the one before it.
fn render_on_error<T>(tc: &mut Tc<'_>, wider: bool, keep: bool, k: impl Fn(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let mark = tc.st.undo_mark();
    let scope = crate::rules::term::save_scope(tc);
    match k(tc) {
        Err(e) if crate::error_pretty::renders_in_place(tc, &e, wider) => {
            // Rolled back to check the declaration again; under `keep` that
            // check's failing state is kept, as the first's is for an error
            // with no body (below).
            let first_metas = tc.st.meta_count();
            let first_problems = tc.st.problem_supply();
            tc.st.rollback_keeping_error_warnings(mark);
            crate::rules::term::restore_scope(tc, scope);
            crate::error_pretty::render_in_place(tc, &e, keep, (first_metas, first_problems), &k);
            Err(e)
        }
        r => {
            tc.st.commit(mark);
            r
        }
    }
}

/* -------------------------------------------------------------------------- */
/* checkMutual                                                                */
/* -------------------------------------------------------------------------- */

/// `checkMutual`.
///
/// ```haskell
/// checkMutual i ds = inMutualBlock $ \ blockId -> defaultOpenLevelsToZero $ do
///   insertMutualBlockInfo blockId i
///   localTC (...) $ mapM_ checkDecl ds
///   (blockId, ) . mutualNames <$> lookupMutualBlock blockId
/// ```
///
/// `mutualChecks` runs from here — see [`mutual_checks`] for which of its
/// five checks are actually ported.  It runs *after* [`in_declaration`], which
/// is upstream's order: the block's metas are given their last chance to be
/// solved before the positivity checker looks at the types.
pub fn check_mutual(tc: &mut Tc<'_>, m: &a::decl::Mutual) -> TCM<()> {
    // `localTC (… . set eCoverageCheck (Info.mutualCoverageCheck i)) $ mapM_
    // checkDecl ds` (`Rules/Decl.hs:881`).  Set by every `A.Mutual`, the
    // nested ones too (a `where` block's functions join the enclosing mutual
    // block but are under their own block's flag), and read by
    // `compiled_clause::coverage_verdict`.
    let no_coverage_check =
        m.info.coverage_check == common::CoverageCheck::NoCoverageCheck;
    // `set eTerminationCheck (() <$ Info.mutualTerminationCheck i)`
    // (`Rules/Decl.hs:880`), as far as `useTerPragma` (`Rules/Def.hs:479`)
    // reads it.
    let termination_pragma = match &m.info.termination_check {
        common::TerminationCheck::NonTerminating => Some(false),
        common::TerminationCheck::Terminating => Some(true),
        _ => None,
    };
    tc.scoped(
        |e| {
            if e.cold.no_coverage_check != no_coverage_check
                || e.cold.termination_pragma != termination_pragma
            {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.no_coverage_check = no_coverage_check;
                cold.termination_pragma = termination_pragma;
            }
        },
        |tc| {
            check_mutual_block(
                tc,
                m.info.positivity_check,
                termination_mode(&m.info.termination_check),
                m.decls.as_slice(),
                Some(agda_syntax::position::HasRange::range(&m.info)),
            )
        },
    )
}

/// `Info.mutualTerminationCheck mi`, as the three-way flag
/// [`crate::termination::term_check`] takes.
///
/// The grouping is `termMutual`'s own:
///
/// ```haskell
/// if (Info.mutualTerminationCheck i `elem` [ NoTerminationCheck, Terminating ]) …
/// else if (Info.mutualTerminationCheck i == NonTerminating) …
/// ```
///
/// `TerminationMeasure` is neither, so it runs the check — which is upstream's
/// behaviour, since `TermCheck` never reads the measure.
fn termination_mode(t: &common::TerminationCheck<a::name::Name>) -> TerminationCheckMode {
    match t {
        common::TerminationCheck::NoTerminationCheck
        | common::TerminationCheck::Terminating => TerminationCheckMode::SkipAsTerminating,
        common::TerminationCheck::NonTerminating => TerminationCheckMode::SkipAsNonTerminating,
        common::TerminationCheck::TerminationCheck
        | common::TerminationCheck::TerminationMeasure(..) => TerminationCheckMode::Check,
    }
}

/// The body of [`check_mutual`], shared with the synthesised singleton block
/// that [`check_decl`] wraps an unwrapped `A.DataDef`/`A.RecDef`/`A.FunDef` in.
///
/// `pc` is `Info.mutualPositivityCheck mi` — the `NO_POSITIVITY_CHECK` pragma
/// of the block.  The nicifier has already folded each member's own pragma
/// into it (`combine_positivity_checks`), which is why one flag suffices here
/// where upstream reads `dataPositivityCheck` per definition.  `tcheck` is
/// `Info.mutualTerminationCheck mi`, folded the same way.  `range` is the
/// declaration's own for an explicit `mutual` block (its `MutualInfo`'s,
/// which `checkDecl`'s `setCurrentRange d` installs); otherwise the
/// declarations'.
fn check_mutual_block(
    tc: &mut Tc<'_>,
    pc: common::PositivityCheck,
    tcheck: TerminationCheckMode,
    ds: &[a::Declaration],
    range: Option<agda_syntax::position::Range>,
) -> TCM<()> {
    // `inMutualBlock`: "Don't create a new mutual block if we're already
    // inside one."  The enclosing block's `mutualChecks` covers these names
    // too, so this level runs none of its own.
    if tc.env.cold.mutual_block.is_some() {
        return in_declaration(tc, |tc| check_decls(tc, ds));
    }

    // `inMutualBlock`.  The block is entered *inside* `in_declaration`, so the
    // `eMutualBlock` test there sees the enclosing state and the block as a
    // whole gets exactly one `check_solved` — which is upstream's structure,
    // where the inner `checkDecl`s see `eMutualBlock` set and skip their own.
    // One undo scope around the block and its final checks, for an error
    // raised outside every member's own scope (a constraint woken by
    // `check_solved`, `mutual_checks`): see [`render_on_error`].
    render_on_error(tc, ds.len() > 1, true, |tc| check_mutual_block_(tc, pc, tcheck, ds, range.clone()))
}

/// [`check_mutual_block`] outside any block.
fn check_mutual_block_(
    tc: &mut Tc<'_>,
    pc: common::PositivityCheck,
    tcheck: TerminationCheckMode,
    ds: &[a::Declaration],
    range: Option<agda_syntax::position::Range>,
) -> TCM<()> {
    let block = tc.st.new_mutual_block();
    // Until this block's own `mutualChecks` start, a member whose clauses
    // arrive late (a resumed `CheckFunDef`) will still be covered by them;
    // see [`TCState::mutual_checks_pending`](crate::monad::state::TCState).
    let depth = tc.st.mutual_checks_pending.len();
    tc.st.mutual_checks_pending.push(block);
    let checked = in_declaration(tc, |tc| {
        tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.mutual_block = Some(block);
            },
            |tc| check_decls(tc, ds),
        )
    });
    // Popped on the error path too, and before the post-passes: a
    // `CheckFunDef` resumed from here on has missed them.
    tc.st.mutual_checks_pending.truncate(depth);
    if checked.is_err() && std::env::var_os("RAGDA_DECL_DEBUG").is_some() { eprintln!("DECLDEBUG   (in the block body or check_solved)"); }
    checked?;

    // `whenJust finalChecks \ theMutualChecks -> ... theMutualChecks`.
    // The range of the block, for the warnings its checks record: upstream's
    // `envRange` there is the declaration's (`checkDecl`'s `setCurrentRange d`).
    let block_range = range.unwrap_or_else(|| {
        ds.iter().fold(agda_syntax::position::Range::None, |acc, d| {
            acc.fuse(&agda_syntax::position::HasRange::range(d))
        })
    });
    // Not in `mutual_checks`: `mutual_checks_late` runs it for a definition
    // nested in the declaration (an extended lambda's), whose checks are not
    // the declaration's final ones (`test/Fail/Issue8161`).
    crate::interaction::highlighting::mark_final_checks(tc);
    // `termDecl`'s `getNames ds`: the names the user declared, for the
    // `TerminationIssue`'s report only.
    let mut user_names = Vec::new();
    term_decl_names(tc, ds, &mut user_names);
    let r = mutual_checks(tc, pc, tcheck, block, Some(block_range), Some(&user_names));
    if r.is_err() && std::env::var_os("RAGDA_DECL_DEBUG").is_some() { eprintln!("DECLDEBUG   (in mutual_checks)"); }
    r
}

/* -------------------------------------------------------------------------- */
/* mutualChecks                                                               */
/* -------------------------------------------------------------------------- */

/// `mutualChecks mi d mid names`.
///
/// ```haskell
/// mutualChecks mi d mid names = do
///   mapM_ instantiateDefinitionType nameList
///   modifyAllowedReductions (SmallSet.delete UnconfirmedReductions) $
///     checkPositivity_ mi names
///   localTC (set eMutualBlock (Just mid)) $ checkTermination_ d
///   revisitRecordPatternTranslation nameList
///   mapM_ checkIApplyConfluence_ nameList
///   checkInjectivity_        names
///   checkProjectionLikeness_ names
/// ```
///
/// # What runs, and what does not
///
/// | upstream | here |
/// |---|---|
/// | `checkPositivity_` | [`check_positivity`] — **runs** |
/// | `checkTermination_` | [`check_termination`] — **runs** |
/// | `instantiateDefinitionType` | **runs** (its `etaOnce` is observable; see below) |
/// | `revisitRecordPatternTranslation` | needs `translateCompiledClauses` |
/// | `checkIApplyConfluence_` | [`crate::iapply_confluence`] — **runs** (over `funClauses`; see there) |
/// | `checkInjectivity_` | needs `TypeChecking/Injectivity.hs` |
/// | `checkProjectionLikeness_` | [`crate::projection_like::make_projection`] — **runs** (at the end of this function) |
///
/// The three refinements at the bottom (all but `checkIApplyConfluence_`) are *optimisations and refinements*, not
/// rejections: injectivity and projection-likeness only ever make more
/// programs check, and `revisitRecordPatternTranslation` rewrites compiled
/// clauses that this port does not produce.  Not running them is a loss of
/// completeness, never of soundness.
///
/// # Where the termination obligation is discharged
///
/// On this line, which is where two earlier revisions of this comment said it
/// would have to end up.
///
/// The first said nothing in the wave could define a recursive function.  The
/// second, once `Rules/Def.hs` landed, said the obligation had been discharged
/// *by refusing*: `def::calls_an_incomplete_function` rejected any definition
/// whose body called a function that was not yet complete, which made the call
/// graph over accepted functions acyclic by construction.  Sound, but it
/// refused **every recursive function**.
///
/// `Agda.Termination.TermCheck` is now ported
/// ([`crate::termination::term_check`]), so [`check_termination`] runs the real
/// size-change analysis for the block and `rules::def`'s guard is gone.  Three
/// consequences, and the third is the one to keep in view:
///
/// 1. A recursive function can now be *accepted*, for the reason Agda accepts
///    it: a decreasing argument.
/// 2. `FunctionData::terminates` is the checker's verdict rather than a
///    blanket `Some(true)`; `rules::def` lands a function with `None` ("not
///    yet analysed") and this pass writes the answer.
/// 3. A function the checker **cannot decide** is still refused — see
///    [`check_termination`]'s ladder.  The guard over-rejected, which is the
///    safe direction; replacing it with anything that under-rejects would have
///    been strictly worse than leaving it in place.
///
/// The order is upstream's: positivity first, then termination.  It has to be,
/// because the coinductive-constructor arm of the call extraction reads
/// `recMutual`, and `checkPositivity_`'s `setMutual` is what writes it.
///
/// `instantiateDefinitionType` instantiates the metas in each definition's
/// type before the analysis.  [`check_solved`] has already run for this block
/// and *rejects* any declaration that left an open meta behind, so there is
/// no uninstantiated meta left for it to find; what it still does is the
/// `etaOnce` of `instantiateFull`, which `getType` makes visible
/// (`Succeed/Issue1269`).
/// The mutual-block post-passes for a definition whose clauses arrived late
/// (`rules::def::check_fun_def_resumed`): positivity, termination and
/// IApply-confluence with the default modes.
///
/// # Deviation: stricter than upstream
///
/// Upstream runs `checkTermination_` at the end of the declaration, when a
/// postponed definition (`CheckFunDef`) still has no clauses, and never again,
/// so the clauses that arrive later are not termination checked.  Here they
/// are.  That can only refuse a program upstream accepts, never accept one it
/// refuses.
pub(crate) fn mutual_checks_late(tc: &mut Tc<'_>, block: MutualId) -> TCM<()> {
    mutual_checks(
        tc,
        common::PositivityCheck::YesPositivityCheck,
        TerminationCheckMode::default(),
        block,
        None,
        None,
    )
}

/// Where a recorded call `rec` was written, when its callee was written at
/// several places of its clause (`at`) or at none: upstream reads it off
/// the call's `Def f` (`getRange f`), and this port off the terms the
/// applications of the callee elaborated to ([`PrintSites::call_terms`]).
/// An application is the call when it was elaborated in the call's context
/// (the clause telescope and the binders gone under since, by length) and,
/// instantiated, is the call (`Def g`, its trailing `Inserted` arguments
/// dropped as `CallInfo`'s are).
///
/// - Several places in the clause: the one place whose application,
///   elaborated in this clause (a with-clause's is the with-function's),
///   is the call.  Refused when a place has no recorded application, or
///   when two places elaborated to the same call (`f n ⋆ f n`, which
///   upstream reports at one of them and this port extracts once).
/// - No place in the clause (a call a module application's argument or a
///   constructor's type made, `Issue7751`, `Issue3032-termination`): the
///   one place anywhere whose application is the call.  Refused unless
///   there is exactly one.
///
/// [`PrintSites::call_terms`]: crate::monad::state::PrintSites::call_terms
fn call_place(
    tc: &mut Tc<'_>,
    rec: &crate::termination::term_check::TermCallRecord,
    at: &[(u32, u32, agda_syntax::position::Range)],
    span: impl Fn(&agda_syntax::position::Range) -> Option<(agda_syntax::position::SrcFile, u32, u32)>,
) -> Result<agda_syntax::position::Range, &'static str> {
    use crate::syntax_internal::{Elim, Term, Tier};
    let context = rec.tel.len() as u32 + rec.raise;
    let clause = span(&rec.clause_range);
    let entries: Vec<crate::monad::state::CallTerm> =
        tc.st.printing.call_terms.iter().filter(|c| c.target == rec.target).cloned().collect();
    // The places with an application elaborated anywhere, and those with
    // one elaborated in this clause rather than in a with-clause of it,
    // whose calls are the with-function's.
    let mut placed: Vec<(u32, u32)> = Vec::new();
    let mut found: Vec<((agda_syntax::position::SrcFile, u32, u32), agda_syntax::position::Range)> = Vec::new();
    for c in &entries {
        let Some(p) = span(&c.range) else { continue };
        if !at.is_empty() {
            if clause.as_ref().map(|(f, _, _)| f) != Some(&p.0) || !at.iter().any(|(s, e, _)| (*s, *e) == (p.1, p.2)) {
                continue;
            }
            placed.push((p.1, p.2));
            if c.clause.as_ref().and_then(&span) != clause {
                continue;
            }
        }
        if c.context != context || found.iter().any(|(q, _)| *q == p) {
            continue;
        }
        let Ok(v) = crate::meta_vars::instantiate_full::instantiate_full(tc, c.term) else {
            continue;
        };
        let v = match tc.st.terms.view(v) {
            Term::Def(g, es) if g == rec.target => {
                let es = tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                let mut keep = es.len();
                while keep > 0 {
                    match es[keep - 1] {
                        Elim::Apply(i, _)
                            if tc.st.terms.arg_info(i).origin == agda_syntax::common::Origin::Inserted =>
                        {
                            keep -= 1
                        }
                        _ => break,
                    }
                }
                tc.st.terms.def(Tier::Scratch, g, &es[..keep])
            }
            _ => continue,
        };
        if crate::conversion::syn_eq::syntactic_equal(tc, v, rec.term).unwrap_or(false) {
            found.push((p, c.range.clone()));
        }
    }
    if at.iter().any(|(s, e, _)| !placed.contains(&(*s, *e))) {
        return Err("a place of the callee with no recorded application");
    }
    match &found[..] {
        [(_, r)] => Ok(r.clone()),
        [] => Err("a call no place of the callee elaborated to"),
        _ => Err("a call several places of the callee elaborated to"),
    }
}

/// `termDecl'`'s `getNames` (`Termination/TermCheck.hs:139`): "the mutual
/// names mentioned in the abstract syntax for symbols that need to be
/// termination-checked".
///
/// ```haskell
/// getName (A.FunDef i x cs)   = [x]
/// getName (A.RecDef _ x _ _ _ _ _ _ ds) = x : getNames ds
/// getName (A.Mutual _ ds)             = getNames ds
/// getName (A.Section _ _ _ _ ds)      = getNames ds
/// getName (A.ScopedDecl _ ds)         = getNames ds
/// getName (A.UnquoteDecl _ _ xs _)    = xs
/// getName (A.UnquoteDef _ xs _)       = xs
/// getName _                           = []
/// ```
///
/// A name this state never interned (a definition whose check did not get
/// as far as adding it) cannot be a member of the block, which is all
/// `termMutual` intersects it with.
fn term_decl_names(tc: &Tc<'_>, ds: &[a::Declaration], out: &mut Vec<QNameId>) {
    let push = |q: &a::name::QName, out: &mut Vec<QNameId>| {
        if let Some(id) = tc.st.terms.lookup_qname(q) {
            out.push(id);
        }
    };
    for d in ds {
        match d {
            a::Declaration::FunDef(f) => push(&f.name, out),
            a::Declaration::RecDef(r) => {
                push(&r.name, out);
                term_decl_names(tc, &r.decls, out);
            }
            a::Declaration::Mutual(m) => term_decl_names(tc, &m.decls, out),
            a::Declaration::Section(s) => term_decl_names(tc, &s.decls, out),
            a::Declaration::ScopedDecl(s) => term_decl_names(tc, &s.decls, out),
            a::Declaration::UnquoteDecl(u) => u.names.iter().for_each(|q| push(q, out)),
            a::Declaration::UnquoteDef(u) => u.names.iter().for_each(|q| push(q, out)),
            _ => {}
        }
    }
}

/// `user_names`: `termDecl`'s `getNames` of the block's declarations
/// ([`term_decl_names`]); `None` where there is no declaration
/// ([`mutual_checks_late`]).
fn mutual_checks(
    tc: &mut Tc<'_>,
    pc: common::PositivityCheck,
    tcheck: TerminationCheckMode,
    block: MutualId,
    block_range: Option<agda_syntax::position::Range>,
    user_names: Option<&[QNameId]>,
) -> TCM<()> {
    // `(blockId, ) . mutualNames <$> lookupMutualBlock blockId`.
    let mut names: Vec<QNameId> = tc.st.mutual_block(block).iter().copied().collect();
    if names.is_empty() {
        return Ok(());
    }
    // Upstream's `Set QName` iterates in name order (`Ord QName` = `Ord
    // NameId`); this is an `FxHashSet`, whose order is the hash's.  The
    // verdicts below are reported in this order, and the scope checker
    // allocates `NameId`s in declaration order, so this makes the *first*
    // rejection the textually first one.  Not by `QNameId`: that is the
    // order this state happened to intern the names in, and the order is
    // written into the image (each definition's `funMutual`/`dataMutual`
    // list), so a module checked after other modules in one process wrote
    // other bytes than one checked against its imports' images.
    names.sort_unstable_by_key(|&q| (tc.st.terms.qname(q).name.id, q));

    // `mapM_ instantiateDefinitionType nameList` (`Rules/Decl.hs:281,381`):
    // `t' <- instantiateFull t; modifySignature $ updateDefinition q $
    // updateDefType $ const t'`.  The metas are all solved by now (see the
    // doc comment), but `instantiateFull`'s `Term` instance ends in `etaOnce`
    // (`Reduce.hs:1629`), and that half is observable: `getType` on
    // `input1 : ∃ (λ n → Even n)` reflects `∃ Even` (`Succeed/Issue1269`).
    for &q in &names {
        let Some(d) = tc.st.def_id(q) else { continue };
        let Some(ty) = tc.st.definition(d).map(|def| def.ty.get()) else { continue };
        let ty2 = crate::meta_vars::instantiate_full::instantiate_full_eta_type(tc, ty)?;
        if ty2.term != ty.term || ty2.sort != ty.sort {
            let p = tc.st.terms.promote_ty(ty2);
            tc.st.patch_defn(d, crate::monad::state::DefnPatch::DefType(p));
        }
    }

    // `modifyAllowedReductions (SmallSet.delete UnconfirmedReductions) $
    //    checkPositivity_ mi names` (`Rules/Decl.hs:284`).  Termination has not
    // run yet, so every function of the block is unconfirmed, and the
    // positivity checker's `normalise tel1` must not unfold one: `A = P B` in
    // `Fail/Issue653.agda` unfolds forever otherwise ("Now functions that do
    // not pass the termination checker are not unfolded any more").  The
    // constructor-type `telView` re-adds the flag itself
    // (`putAllowedReductions allReductions`), as upstream's does.
    tc.scoped(
        |e| {
            e.allowed_reductions = crate::monad::base::AllowedReductions(
                e.allowed_reductions.0 & !crate::monad::base::AllowedReductions::UNCONFIRMED.0,
            );
        },
        |tc| check_positivity(tc, pc, &names, block_range.clone()),
    )?;

    // `localTC (set eMutualBlock (Just mid)) $ checkTermination_ d`.  The
    // block is already the environment's here, so there is nothing to set.
    check_termination(tc, tcheck, block, block_range, user_names)?;

    // `mapM_ checkIApplyConfluence_ nameList` (`Rules/Decl.hs:293`).  Not an
    // optimisation: a clause matching an interval variable that disagrees
    // with the path's boundary is rejected here and nowhere else.
    for f in &names {
        crate::iapply_confluence::check_iapply_confluence_(tc, *f)?;
    }

    // `checkInjectivity_ names` runs in `rules::def` (on the clauses, before
    // `addConstant`), so `funInv` is already what `makeProjection` reads.
    //
    // `checkProjectionLikeness_ names` (`Rules/Decl.hs:528`): only a single,
    // non-abstract function.  "For abstract identifiers, getConstInfo returns
    // Axiom", so an abstract one is looked at through the visibility filter.
    if std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
        let ns: Vec<String> = names.iter().map(|n| tc.st.terms.qname(*n).to_string()).collect();
        eprintln!("tc.proj.like: checkProjectionLikeness_ {ns:?}");
    }
    if let [d] = names[..] {
        let is_fun = tc.st.def_id(d).is_some_and(|i| {
            crate::opacity::visible_def(tc.st, &tc.env, i)
                .is_some_and(|def| matches!(def.the_def, Defn::Function(_)))
        });
        if is_fun {
            crate::projection_like::make_projection(tc, d)?;
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* checkTermination_                                                          */
/* -------------------------------------------------------------------------- */

/// `checkTermination_ d` → `Termination.TermCheck.termDecl`.
///
/// ```haskell
/// checkTermination_ d = Bench.billTo [Bench.Termination] $ do
///   -- If there are some termination errors, we throw a warning.
///   termErrs <- termDecl d
///   unless (null termErrs) $ warning $ TerminationIssue termErrs
/// ```
///
/// Upstream's `termDecl` walks the *abstract* declaration to collect the names
/// the user wrote, purely for error reporting, and then calls `termMutual`,
/// which takes the real name set from the mutual block.  This port computes
/// the same user names (`term_decl_names`, `getNames`) in
/// `check_mutual_block_` and passes them as `names0`; the late checks of a
/// block, which no longer have the declaration, pass none, and their message
/// body falls back to the block's own names.
///
/// # The verdict ladder
///
/// The same shape as [`check_positivity`]'s, deliberately:
///
/// * [`BlockVerdict::Terminates`] — the only pass.
/// * [`BlockVerdict::TerminatesNot`] — upstream's `TerminationIssue` warning,
///   which is in `errorWarnings`, so `agda` exits 42 and the golden carries
///   `error: [TerminationIssue]`.  Recorded here as the same warning; see
///   "The warning is recorded" below.
/// * [`BlockVerdict::CannotDecide`] — **the extraction could not see the whole
///   program**, which is not a pass.  [`TCErr::NotImplemented`], exit 86, "we
///   did not check this", rather than exit 42, "your program is wrong".  This
///   is not reachable from a call graph that is merely hard: a comparison that
///   runs out of depth answers `Order::Unknown`, which rejects.  It means a
///   missing call or an option that cannot be read here.
/// * [`BlockVerdict::NotChecked`] — `NO_TERMINATION_CHECK`, `TERMINATING` or
///   `--no-termination-check`.  The user has taken responsibility.  Note that
///   this is *not* `accepts()`; see `term_check`'s test of that name.
///
/// # Which options this reads
///
/// `TCState` carries `PragmaOptions` now, so the policy comes from
/// [`TerminationPolicy::from_options`] rather than from the dialect's
/// defaults: `--termination-check`, `--guardedness`, `--without-K`,
/// `--sized-types` and `--termination-depth` are all read.  Three are now
/// *obeyed*: the cut-off (which can only reject more), and `--without-K`,
/// whose `setResultMask` / `argumentMasksForPath` are ported as
/// `termination::term_check::masks` — that is what lets a `--cubical` file,
/// which implies `--without-K`, contain a definition and still reach exit 0.
/// The remaining two make `term_mutual` answer `CannotDecide` when they are
/// on, because the machinery each switches on (`Monad/SizedTypes.hs` for
/// `--sized-types`, `terSetTarget` for `--guardedness`) is not ported and both
/// would otherwise change the verdict in the accepting direction.  See
/// `termination::term_check`'s module header, rule 3.
///
/// # The warning is recorded and checking goes on
///
/// As upstream (`Rules/Decl.hs:468`): `termMutual` has already written
/// `funTerminates = Just False` on the block's functions, so nothing later
/// unfolds them; the `TerminationIssue` goes into the sink
/// (`monad::state::NON_FATAL_ERROR_WARNINGS`) and the block's remaining
/// checks and the rest of the module run.  The range is `envRange`, the
/// declaration `checkDecl` traced: the block's (`block_range`).
fn check_termination(
    tc: &mut Tc<'_>,
    tcheck: TerminationCheckMode,
    block: MutualId,
    block_range: Option<agda_syntax::position::Range>,
    user_names: Option<&[QNameId]>,
) -> TCM<()> {
    let range = match block_range {
        Some(r) if !matches!(r, agda_syntax::position::Range::None) => {
            tc.st.side.intern_range(r)
        }
        _ => tc.closure_range(),
    };
    let policy = TerminationPolicy::from_options(tc.st.policy(), tc.st.pragma_options());
    // `termMutual (getNames ds)`.
    let names0 = user_names.unwrap_or(&[]);
    match term_mutual(tc, policy, tcheck, names0, block) {
        BlockVerdict::Terminates | BlockVerdict::NotChecked => Ok(()),
        // `List1.unlessNullM (termDecl d) \ termErrs -> warning $
        // TerminationIssue termErrs` (`Rules/Decl.hs:468`): recorded, and
        // checking goes on.  "The termination checker already marked
        // non-terminating functions as such" (`term_mutual`'s
        // `set_terminates(.., Some(false))`).
        BlockVerdict::TerminatesNot(errs) => {
            let (message, terms, sites) = match termination_issue_text(tc, policy, tcheck, block, user_names, &errs) {
                Some((m, sites)) => (m, crate::monad::state::PrintedTerms::Body, Some(sites)),
                // An empty body: the driver refuses to list it.
                None => (String::new(), crate::monad::state::PrintedTerms::No, None),
            };
            tc.st.warn(crate::monad::state::TCWarning {
                context: None,
                name: "TerminationIssue",
                deferred: false,
                terms,
                range,
                message: message.into(),
            });
            // `highlightWarning`'s `terminationErrorHighlighting termErrs`
            // (`Generate.hs:647`): the failing functions' binding sites and
            // every problematic call, as `TerminationProblem`.  Only where
            // the body was rendered, which is where those ranges are known;
            // otherwise nothing is logged and the load's highlighting is
            // refused.
            if let Some(rs) = sites {
                let items = rs
                    .into_iter()
                    .flat_map(|r| {
                        crate::interaction::highlighting::other_aspect(
                            r,
                            agda_syntax::common::aspect::OtherAspect::TerminationProblem,
                        )
                    })
                    .collect();
                crate::interaction::highlighting::log_warning(tc, "TerminationIssue", items);
            }
            Ok(())
        }
        BlockVerdict::CannotDecide(..) => Err(TCErr::NotImplemented(
            "the termination checker could not extract the whole call graph \
             (Termination/TermCheck.hs); see term_check::Incompleteness",
        )),
    }
}

/// The body of `TerminationIssue errs` (`Pretty/Warning.hs:117`), for the
/// errors `errs` the termination checker found in `block`:
///
/// ```haskell
/// report hint because = … vcat
///   [ fsep $ pwords "Termination checking failed for the following" ++ [ pluralS fs "function" <> colon ]
///   , fwords hint
///   , nest 2 $ fsep $ map (prettyTCM . dropTopLevel) fs
///   , fsep [ "Problematic", pluralS calls "call" <> colon ]
///   , nest 2 $ fmap (P.vcat . List.nub) $ mapM prettyTCM $ List.sortOn getRange calls
///   ]
/// ```
///
/// and each call `prettyTCM callInfoCall $$ nest 2 ("(at" <+> prettyTCM r) <>
/// ")"` (`Pretty/Call.hs:35`), `r` the range of the callee's name where the
/// call was written.
///
/// The calls' closures are not kept on the run that decides (see
/// [`CallInfoData`](crate::termination::term_check::CallInfoData)), so the
/// block's call graph is extracted once more here with
/// [`PrintSites::term_calls`](crate::monad::state::PrintSites::term_calls)
/// on; that run decides nothing (it sets the same `funTerminates` again).
/// This port's names do not carry the range they were written at, so `r` is
/// the one place the callee was written as a head in the calling clause
/// ([`PrintSites::def_occurrences`](crate::monad::state::PrintSites::def_occurrences)),
/// and nothing is printed for a call written at none or several, or under a
/// binder, or for errors of which guardedness might help some and not
/// others (two reports), or anything the term printer refuses.
fn termination_issue_text(
    tc: &mut Tc<'_>,
    policy: TerminationPolicy,
    tcheck: TerminationCheckMode,
    block: MutualId,
    user_names: Option<&[QNameId]>,
    errs: &[crate::termination::term_check::TerminationError],
) -> Option<(String, Vec<agda_syntax::position::Range>)> {
    use agda_syntax::common::pretty::{fsep, nest, pwords, render, text, vcat, Doc};
    use agda_syntax::position::Range;
    let debug = |why: &str| {
        if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
            eprintln!("termination_issue_text: not rendered: {why}");
        }
    };
    let Some(opts) = tc.st.printing.print_opts else {
        debug("no printing options");
        return None;
    };
    if crate::error_pretty::printing_as_checked(tc.st, opts).is_err() {
        debug("printing options");
        return None;
    }
    // ```haskell
    // if guardedness == Value False then report empty errs else do
    //   let hint = concat $ concat
    //         [ [ "(Option --guardedness might fix this problem" ]
    //         , [ ", but it is not --safe to use with --sized-types" | haveSizedTypes ]
    //         , [ ".)" ] ]
    //   vcat [ report hint guardednessHelps, report empty guardednessHelpsNot ]
    // ```
    //
    // One report only: a block whose errors guardedness helps in part would
    // print two.
    let helps = |e: &crate::termination::term_check::TerminationError| {
        matches!(e.guardedness_helps, crate::termination::termination::GuardednessHelps::GuardednessHelpsYes)
    };
    let hint: Option<String> = if tc.st.pragma_options().guardedness_off || !errs.iter().any(helps) {
        None
    } else if errs.iter().all(helps) {
        Some(format!(
            "(Option --guardedness might fix this problem{}.)",
            if tc.st.pragma_options().sized_types { ", but it is not --safe to use with --sized-types" } else { "" }
        ))
    } else {
        debug("errors guardedness helps in part");
        return None;
    };
    let Some(scope) = crate::warning_pretty::printing_scope(tc, "TerminationIssue") else {
        debug("no printing scope");
        return None;
    };
    // The run that keeps the calls' closures.
    let saved = tc.st.printing.term_calls.replace(Vec::new());
    let again = term_mutual(tc, policy, tcheck, user_names.unwrap_or(&[]), block);
    let Some(recs) = std::mem::replace(&mut tc.st.printing.term_calls, saved) else {
        debug("no call records");
        return None;
    };
    let BlockVerdict::TerminatesNot(errs2) = again else {
        debug("the second extraction decided otherwise");
        return None;
    };
    let shape = |es: &[crate::termination::term_check::TerminationError]| -> Vec<(Vec<QNameId>, Vec<QNameId>)> {
        es.iter().map(|e| (e.functions.clone(), e.calls.iter().map(|c| c.target).collect())).collect()
    };
    if shape(errs) != shape(&errs2) {
        debug("the second extraction found other errors");
        return None;
    }
    // `fs = concatMap termErrFunctions`, in `Set QName` order (`nameId`).
    //
    // `termErrFunctions` are `terGetUserNames`, the names `termDecl` takes
    // from the declaration (`getName (A.FunDef i x cs) = [x]`, …), which do
    // not include the functions of a `where` block: those are checked in the
    // enclosing block (`test/Fail/Issue847`: `bad` alone).  This port's
    // `term_mutual` names every member, so a `where` function is dropped
    // here, and a member that is neither in the current module nor in a
    // `where` module (a record module's function) is not printed.
    //
    // A member in a submodule of the current module is a `where` block's
    // (this port does not keep `clauseWhereModule`), unless the block has a
    // record, whose module's functions `getName (A.RecDef …)` does name.
    let mut fs: Vec<QNameId> = Vec::new();
    if user_names.is_some() {
        // `termDecl`'s `getNames ds` reached `term_mutual` (`names0`), which
        // kept those mentioned in the calls (`terminationError`'s `names'`),
        // or every member where there were none (`names = allNames`).
        fs.extend(errs2.iter().flat_map(|e| e.functions.iter().copied()));
    } else {
        // No declaration (`mutual_checks_late`): every member is named, and
        // upstream's user names are approximated.  A member in a submodule
        // of the current module is a `where` block's (this port does not
        // keep `clauseWhereModule`), unless the block has a record, whose
        // module's functions `getName (A.RecDef …)` does name.
        let here = tc.env.cold.current_module?;
        let here_name = tc.st.side.module(here).clone();
        let has_record = tc.st.mutual_block(block).iter().any(|&q| {
            matches!(
                tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def),
                Some(crate::monad::state::Defn::Record(_))
            )
        });
        for q in errs2.iter().flat_map(|e| e.functions.iter().copied()) {
            let m = tc.st.terms.qname(q).module_name.clone();
            if m == here_name {
                fs.push(q);
            } else if m.is_lt_child_module_of(&here_name) && !has_record {
                continue;
            } else {
                debug("a member outside the current module, or in a record's");
                return None;
            }
        }
    }
    fs.sort_by_key(|q| tc.st.terms.qname(*q).name.id);
    let mut fdocs = Vec::with_capacity(fs.len());
    for &f in &fs {
        let Some(n) = crate::warning_pretty::qname_in_scope(tc, &scope, f) else {
            debug("a function name not in scope");
            return None;
        };
        // `prettyTCM . dropTopLevel`.
        fdocs.push(crate::interaction::abs_to_con::pretty_tcm_qname(tc, f, text(n)));
    }
    let calls: Vec<crate::termination::term_check::CallInfoData> =
        errs2.iter().flat_map(|e| e.calls.iter().copied()).collect();
    let span = |r: &Range| -> Option<(agda_syntax::position::SrcFile, u32, u32)> {
        Some((r.file(), r.start()?.pos, r.end()?.pos))
    };
    let top = tc.st.printing.top_module;
    let mut located: Vec<(bool, Range, Doc)> = Vec::with_capacity(calls.len());
    for c in &calls {
        let Some(rec) = c.call.checked_sub(1).and_then(|i| recs.get(i as usize)) else {
            debug("a call with no record");
            return None;
        };
        if rec.raise as usize != rec.binders.len() {
            debug("a call under binders not recorded");
            return None;
        }
        // `getRange callInfoTarget`: the range the callee's name carries in
        // the call.  A name the type checker made (a with-function, an
        // extended lambda, a `♯-i`) is never written, and carries the range
        // it was made with: none for a with-function (`withFunctionName`'s
        // `freshName_`), the lambda's for an extended lambda, the `♯`'s for
        // a `♯-i`.  Any other is where the callee was written as
        // the head of an application, which this port's names do not carry
        // (`PrintSites::def_occurrences`): the one place in the clause.
        let generated = tc.st.printing.generated_defs.contains_key(&rec.target)
            || matches!(
                tc.st.def_id(rec.target).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def),
                Some(crate::monad::state::Defn::Function(fd)) if fd.ext_lam.is_some()
            );
        let r: Range = if generated {
            agda_syntax::position::HasRange::range(tc.st.terms.qname(rec.target))
        } else {
            let Some((cf, cs, ce)) = span(&rec.clause_range) else {
                debug("a call outside a clause");
                return None;
            };
            // Where the callee was written in the clause.
            let mut at: Vec<(u32, u32, Range)> = Vec::new();
            if let Some(rs) = tc.st.printing.def_occurrences.as_ref().and_then(|o| o.get(&rec.target)) {
                for r in rs {
                    if let Some((f, s, e)) = span(r) {
                        if f == cf && s >= cs && e <= ce && !at.iter().any(|(s2, e2, _)| (*s2, *e2) == (s, e)) {
                            at.push((s, e, r.clone()));
                        }
                    }
                }
            }
            // Written at several places, or at none: the one whose
            // application elaborated to this call (`call_place`).
            if at.len() != 1 {
                match call_place(tc, rec, &at, span) {
                    Ok(r) => {
                        let (_, s, e) = span(&r)?;
                        at = vec![(s, e, r)];
                    }
                    Err(why) => {
                        debug(why);
                        return None;
                    }
                }
            }
            let [(s, e, r)] = &at[..] else {
                if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
                    let q = tc.st.terms.qname(rec.target);
                    eprintln!(
                        "termination_issue_text: callee {} (defined at {:?}) written at {} places of clause {:?}; all occurrences {:?}",
                        q,
                        agda_syntax::position::HasRange::range(q),
                        at.len(),
                        rec.clause_range,
                        tc.st.printing.def_occurrences.as_ref().and_then(|o| o.get(&rec.target)).map(|v| v.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>())
                    );
                }
                debug("a callee written at none or several places of the clause");
                return None;
            };
            let _ = (s, e);
            r.clone()
        };
        // `withCurrentModule (qnameModule g)`, in the clause telescope's
        // context (`addContext tel`: fresh, not-in-scope names).
        // Under the binders gone under since (`addContext x`, with
        // `__DUMMY_DOM__` for a lambda's).
        let gm = tc.st.side.intern_module(tc.st.terms.qname(rec.target).module_name.clone());
        let mut tel = rec.tel.clone();
        for &(name, dom) in &rec.binders {
            let dom = match dom {
                Some(d) => d,
                None => {
                    let s = tc.st.terms.dummy_s(crate::syntax_internal::Tier::Scratch, agda_utils::Symbol::from("termination"));
                    let v = tc.st.terms.dummy(crate::syntax_internal::Tier::Scratch, agda_utils::Symbol::from("termination"), &[]);
                    let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
                    let d = tc.st.terms.alloc_dom(
                        crate::syntax_internal::Tier::Scratch,
                        crate::syntax_internal::Dom {
                            info,
                            name: crate::syntax_internal::NamedNameId::NONE,
                            is_finite: false,
                            tactic: None,
                            sort: Some(s),
                            value: v,
                        },
                    );
                    tc.st.terms.promote_dom_pub(d)
                }
            };
            tel.entries.push(crate::syntax_internal::TeleEntry { name, dom });
        }
        // `termMutual`'s `inTopContext`: the clause telescope is closed, the
        // section's parameters included.
        let mut site = tc.in_top_context(|tc| tc.add_context_tele(&tel, |tc| crate::error_pretty::current_site(tc)));
        site.module = Some(gm);
        let n = tel.len() as u32;
        // A `♯-i` lifted over `k` variables, defined upstream in a fresh
        // module whose `k` parameters `getDefFreeVars` drops when the call
        // is printed: printed with none of its arguments when it has just
        // those.
        let mut term = rec.term;
        if let Some(&Some(k)) = tc.st.printing.generated_defs.get(&rec.target) {
            let es = match tc.st.terms.view(term) {
                crate::syntax_internal::Term::Def(_, es) => tc.st.terms.elims(crate::syntax_internal::Tier::of(term.raw()), es).to_vec(),
                _ => {
                    debug("a call to a ♯ function that is not a Def");
                    return None;
                }
            };
            if es.len() != k as usize || !es.iter().all(|e| matches!(e, crate::syntax_internal::Elim::Apply(..))) {
                debug("a call to a ♯ function with other than its context arguments");
                return None;
            }
            let v = tc.st.terms.def(crate::syntax_internal::Tier::Scratch, rec.target, &[]);
            term = tc.st.terms.promote(v).get();
        }
        let printed = match crate::error_pretty::terms_at_docs(tc.st, top, &site, n, &[term], opts) {
            Ok(mut v) if v.len() == 1 => v.pop().expect("one term"),
            Ok(_) => {
                debug("not one printed term");
                return None;
            }
            Err(why) => {
                debug(why);
                return None;
            }
        };
        if render(&printed).contains('\n') {
            debug("a call printed on several lines");
            return None;
        }
        located.push((generated, r, printed));
    }
    // The same call written twice in one clause at one place, but recorded
    // for two different terms (a call this port inserted that upstream
    // ranges elsewhere): not printed.
    for (i, (g, p, s)) in located.iter().enumerate() {
        if !g && located[..i].iter().any(|(g2, p2, s2)| !g2 && p2 == p && render(s2) != render(s)) {
            debug("two different calls at one place");
            return None;
        }
    }
    // `List.sortOn getRange calls`, stable.
    located.sort_by(|(_, p, _), (_, p2, _)| p.cmp(p2));
    // `prettyTCM (CallInfo _ call)`: `prettyTCM call $$ nest 2 ("(at" <+>
    // prettyTCM r <> ")")`.
    let mut docs: Vec<(String, Doc)> = Vec::with_capacity(located.len());
    for (_, r, s) in &located {
        let pr = agda_syntax::common::pretty::Pretty::pretty(r);
        // `if null $ P.pretty r then call else …`.
        let d: Doc = if render(&pr).is_empty() {
            s.clone()
        } else {
            let at = text("(at").beside_sp(pr).beside(text(")"));
            vcat([s.clone(), nest(2, at)])
        };
        let k = render(&d);
        // `List.nub`.
        if !docs.iter().any(|(k2, _)| *k2 == k) {
            docs.push((k, d));
        }
    }
    let plural = |n: usize, w: &str| if n == 1 { w.to_string() } else { format!("{w}s") };
    let mut head = pwords("Termination checking failed for the following");
    head.push(text(plural(fs.len(), "function")).beside(agda_syntax::common::pretty::colon()));
    let mut body: Vec<Doc> = vec![fsep(head)];
    // `fwords hint`; `fwords ""` is `empty`, which `vcat` drops.
    if let Some(h) = &hint {
        body.push(agda_syntax::common::pretty::fwords(h));
    }
    // `nest 2 $ fsep []` is `empty`, which `vcat` drops.
    if !fdocs.is_empty() {
        body.push(nest(2, fsep(fdocs)));
    }
    body.push(fsep(vec![text("Problematic"), text(plural(calls.len(), "call")).beside(agda_syntax::common::pretty::colon())]));
    body.push(nest(2, vcat(docs.into_iter().map(|(_, d)| d).collect::<Vec<_>>())));
    // `terminationErrorHighlighting`'s ranges: `nameBindingSite` of each of
    // `fs`, then `getRange` of every call (not `nub`bed).
    let mut sites: Vec<Range> =
        fs.iter().map(|&f| tc.st.terms.qname(f).name.binding_site.clone()).collect();
    sites.extend(located.iter().map(|(_, r, _)| r.clone()));
    Some((agda_syntax::common::pretty::render_noted(&vcat(body)), sites))
}

/* -------------------------------------------------------------------------- */
/* checkPositivity_                                                           */
/* -------------------------------------------------------------------------- */

/// `checkPositivity_ mi names` → `Positivity.checkStrictlyPositive`.
///
/// Deliberately *not* [`positivity::check::check_strictly_positive`], which
/// throws the occurrence graph away and returns only the verdicts: upstream's
/// `checkStrictlyPositive` also writes `setMutual` and `setArgOccurrences`
/// from that graph, and the second of those is load-bearing rather than
/// cosmetic.  With `defArgOccurrences` left empty, every argument of an
/// *already-checked* data type reads back as
/// [`Occurrence::Mixed`](crate::positivity::occurrence::Occurrence::Mixed)
/// (see `analysis.rs`'s `Def` case), so
///
/// ```agda
/// data List (A : Set) : Set where … cons : A → List A → List A
/// data Rose : Set where node : List Rose → Rose
/// ```
///
/// would be rejected — `Rose` occurring `Mixed` in itself through `List`'s
/// parameter.  That is the conservative direction, so it is not a soundness
/// hole, but it rejects a pattern half the standard library is built on.  So
/// the graph is built here and used for all three of upstream's writes.
///
/// # The verdict ladder
///
/// * [`Positivity::StrictlyPositive`] — the only pass.
/// * [`Positivity::NotStrictlyPositive`] — upstream's `NotStrictlyPositive`
///   warning, which is in `errorWarnings`; raised here as
///   [`TypeError::NotStrictlyPositive`], same verdict and same tag.
/// * [`Positivity::CannotDecide`] — **this port could not see enough of the
///   definition to answer**, which is not a pass.  It becomes
///   [`TCErr::NotImplemented`]: exit 86, "we did not check this", rather than
///   exit 42, "your program is wrong".
/// * [`Positivity::NotChecked`] — `NO_POSITIVITY_CHECK`.  The user has taken
///   responsibility for positivity; the *record* half of the check (eta and
///   inductivity) still runs, because upstream computes the loop occurrence
///   for it regardless of the pragma.
fn check_positivity(
    tc: &mut Tc<'_>,
    pc: common::PositivityCheck,
    names: &[QNameId],
    block_range: Option<agda_syntax::position::Range>,
) -> TCM<()> {
    // `if Info.mutualPositivityCheck mi == nopc || pc == nopc || not posCheck
    // then pure Nothing` (`Positivity.hs:180-183`): `posCheck` is
    // `positivityCheckEnabled = optPositivityCheck <$> pragmaOptions`
    // (`Monad/Options.hs:463`), so `--no-positivity-check` is the pragma on
    // every block of the module.
    let policy = PositivityPolicy::from_dialect(tc.st.policy()).with_check(
        pc != common::PositivityCheck::NoPositivityCheck && tc.st.pragma_options().positivity_check,
    );

    // `getBuiltinName' builtinInf`: `Nothing` until the module binds `∞`,
    // which is what makes `UnderInf` unreachable in a plain development.
    let inf = crate::monad::builtin::get_builtin_name(
        tc,
        agda_syntax::builtin::BuiltinId::BuiltinInf,
    );

    // `buildOccurrenceGraph qs`, in this port's two passes.
    let plans = positivity::check::plan_block(tc, names)?;
    positivity::check::force_plans(&mut tc.st.terms, &plans);
    let graph = positivity::check::run_plans(tc.st, policy, inf, &plans, positivity::check::red_envs(tc, names));

    // `inAbstractMode $ forM_ qs $ whenM (isNothing <$> getMutual q) $
    //    setMutual q (sccMap ! q)`
    let components = std::cell::OnceCell::new();
    for &q in names {
        set_mutual(tc, &graph, &components, names, q);
    }

    // `forM_ blockInfo \(q, …) -> inConcreteOrAbstractMode q \_ -> do …
    //    when (arity > 0) $ setArgOccurrences q (mergeOccs args oldOccs)`
    for &q in names {
        match tc.st.def_id(q) {
            Some(did) => crate::opacity::in_concrete_or_abstract_mode(tc, did, |tc| {
                set_arg_occurrences(tc, &graph, q)
            })?,
            None => set_arg_occurrences(tc, &graph, q)?,
        }
    }

    // `forM_ blockInfo $ \(q, _, dataTypeOrRec, _) -> case dataTypeOrRec of …`
    for &q in names {
        let Some(is_record) = data_or_record(tc, q) else {
            continue;
        };
        // `pc == nopc`: the type's own pragma (`dataTypeOrRec`'s `pc`,
        // issue #3355), beside the block's.
        let qpolicy = policy.with_check(!tc.st.printing.no_positivity_check.contains(&q));
        let verdict = positivity::decide_positivity(&graph, qpolicy, q);
        // Record which of the two the verdict actually was, because `set_mutual`
        // above cannot tell them apart: it runs whether or not the check was
        // cancelled, exactly as upstream's does, so `mutual.is_some()` is not
        // evidence that anything was decided.
        //
        // `StrictlyPositive` is the only verdict that *decided* this type.
        // `NotChecked` is `{-# NO_POSITIVITY_CHECK #-}` — the user asked us not
        // to, `agda` accepts it, and the certificate must say so rather than
        // claiming a check that did not happen.
        let decided = matches!(&verdict, Positivity::StrictlyPositive { .. });
        mark_positivity_checked(tc, q, decided);

        match &verdict {
            Positivity::StrictlyPositive { .. } | Positivity::NotChecked { .. } => {}
            Positivity::NotStrictlyPositive { .. } => {
                if std::env::var_os("RAGDA_POSITIVITY_DEBUG").is_some() {
                    eprintln!("positivity: {} not strictly positive: {verdict:?}", tc.st.terms.qname(q));
                }
                // `when (loop <= JustPos) $ warning $ NotStrictlyPositive q
                // (reason JustPos)` (`Positivity.hs:187`): recorded, and the
                // loop goes on to the record check and to the other names of
                // the block (`monad::state::NON_FATAL_ERROR_WARNINGS`).  The
                // range is `envRange`, the declaration `check_decl` traced.
                let range = match &block_range {
                    Some(r) if !matches!(r, agda_syntax::position::Range::None) => {
                        tc.st.side.intern_range(r.clone())
                    }
                    _ => tc.closure_range(),
                };
                // `reason JustPos`, the walk round the graph the body
                // explains.  A graph the traversal gave up on is not
                // upstream's, so its walk is not printed.
                let walk = if graph.is_complete() {
                    let terms = &tc.st.terms;
                    positivity::warnings::reason(&graph, q, &|n| terms.qname(n).name.id)
                } else {
                    None
                };
                let ocs: Option<Vec<positivity::warnings::WOccursWhere>> =
                    walk.as_ref().map(|w| w.iter().map(|(o, _, _)| o.clone()).collect());
                let message = ocs
                    .as_deref()
                    .and_then(|ocs| crate::warning_pretty::not_strictly_positive(tc, q, ocs, inf));
                if message.is_none() && std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
                    eprintln!(
                        "not_strictly_positive: not rendered ({})",
                        if ocs.is_none() { "no walk" } else { "a name not in scope" }
                    );
                }
                tc.st.warn(crate::monad::state::TCWarning {
                    context: None,
                    name: "NotStrictlyPositive",
                    deferred: false,
                    range,
                    // An empty body: the driver refuses to list it.
                    message: message.unwrap_or_default().into(),
                    terms: crate::monad::state::PrintedTerms::No,
                });
                // `NotStrictlyPositive d ocs -> positivityErrorHighlighting d
                // ocs` (`Generate.hs:435, 660`): `several (rToR <$> getRange
                // q : rs)` with `PositivityProblem`, `rs` the occurrences'
                // ranges.  Without the walk, or a range for each of its
                // occurrences, there is nothing faithful to log, and the load
                // refuses (`highlightWarning` not matched).
                let ranges = walk.as_ref().and_then(|w| {
                    w.iter()
                        .map(|(o, s, t)| positivity_occurrence_range(tc, &graph, o, *s, *t))
                        .collect::<Option<Vec<_>>>()
                });
                if ranges.is_none() && std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
                    eprintln!("not_strictly_positive: no highlighting (an occurrence's range is not known)");
                }
                // `getRange q`: the definition's name (`data D where`), which
                // for a record is not recorded and refuses.
                let qr = tc.st.printing.def_name_ranges.as_ref().and_then(|m| m.get(&q)).cloned();
                if let (Some(ranges), Some(qr)) = (ranges, qr) {
                    let builder = std::iter::once(qr)
                        .chain(ranges)
                        .flat_map(|r| {
                            crate::interaction::highlighting::other_aspect(
                                r,
                                agda_syntax::common::aspect::OtherAspect::PositivityProblem,
                            )
                        })
                        .collect();
                    crate::interaction::highlighting::log_warning(tc, "NotStrictlyPositive", builder);
                }
            }
            Positivity::CannotDecide { why, .. } => {
                if std::env::var_os("RAGDA_POSITIVITY_DEBUG").is_some() {
                    eprintln!("positivity: cannot decide {q:?} ({}) in block {:?}: {why:?}", tc.st.terms.qname(q), names.iter().map(|&n| tc.st.terms.qname(n).to_string()).collect::<Vec<_>>());
                }
                return Err(TCErr::NotImplemented(
                    "the positivity checker met syntax it cannot analyse                      (TypeChecking/Positivity.hs); see Incompleteness",
                ));
            }
        }
        if is_record {
            check_record_recursion(tc, &graph, &verdict, q)?;
        }
    }

    // `checkPositivity_`'s second half (`Rules/Decl.hs:479`):
    //
    //     -- Andreas, 2012-02-13: Polarity computation uses information from
    //     -- the positivity check, so it needs happen after the positivity
    //     -- check.
    //     computePolarity $ Set.toList names
    //
    // It reads the `defArgOccurrences` `set_arg_occurrences` has just written.
    // Without it `Definition::polarity` stays `[]`, `compareElims` treats every
    // argument as `Invariant`, and a `Nonvariant` argument gets *unified*
    // instead of skipped — which closes a metavariable `agda` leaves open.  See
    // `crate::polarity`.
    crate::polarity::compute_polarity(tc, names)?;
    Ok(())
}

/// The range of one edge of a `NotStrictlyPositive` walk, which this port's
/// occurrence graph does not carry (its names do not keep where they were
/// written).  Upstream's edges have one only where a mutual definition `d`
/// occurs (`addEdge (getRange d) (DefNode d)`, `OccurrenceAnalysis.hs:489`):
/// the edge from `DefNode d`.  The edges from an argument node are
/// `noRange` (`addEdge noRange (ArgNode …)`), except an over-applied mutual
/// definition's (`addRawEdge range Mixed (ArgNode d i) (DefNode d)`), which
/// is not told apart here and so is `None`.
///
/// For `DefNode d` the range is where `d` was written as a head
/// ([`PrintSites::def_occurrences`](crate::monad::state::PrintSites)) in
/// the part of the source the occurrence's path starts in (the declaration
/// of the constructor whose type it is in, or the clause of the function):
/// the `k`-th such place for the `k`-th occurrence the traversal met there
/// ([`OccursWhere::ordinal`](positivity::occurrence::OccursWhere)), when it
/// met as many as were written.  `None` for anything else.
fn positivity_occurrence_range(
    tc: &Tc<'_>,
    g: &OccGraph,
    o: &positivity::warnings::WOccursWhere,
    src: Node,
    tgt: Node,
) -> Option<agda_syntax::position::Range> {
    use positivity::occurrence::Step;
    let d = match src {
        Node::ArgNode(d, _) => {
            return (tgt != Node::DefNode(d)).then_some(agda_syntax::position::Range::None);
        }
        Node::DefNode(d) => d,
    };
    let steps: Vec<Step> = o.context.iter().chain(o.main.iter()).copied().collect();
    let k = steps.iter().position(|s| matches!(s, Step::InDefOf(_)))?;
    let Step::InDefOf(f) = steps[k] else { return None };
    let region_step = positivity::analysis::occurrence_region(f, steps.get(k + 1));
    let record = matches!(
        tc.st.def_id(f).and_then(|x| tc.st.definition(x)).map(|x| &x.the_def),
        Some(Defn::Record(_))
    );
    let region = match &region_step {
        Step::ConArgType(c) | Step::IndArgType(c) | Step::ConEndpoint(c) => {
            tc.st.printing.constructor_ranges.as_ref()?.get(c)?.clone()
        }
        // A record's fields, recorded under the record's name.
        Step::InDefOf(_) if record => tc.st.printing.constructor_ranges.as_ref()?.get(&f)?.clone(),
        Step::InClause(i) => match &tc.st.def_id(f).and_then(|x| tc.st.definition(x))?.the_def {
            Defn::Function(fd) => fd.clauses.get(*i as usize)?.full_range.clone(),
            _ => return None,
        },
        _ => return None,
    };
    let span = |r: &agda_syntax::position::Range| -> Option<(agda_syntax::position::SrcFile, u32, u32)> {
        Some((r.file(), r.start()?.pos, r.end()?.pos))
    };
    let (rf, rs, re) = span(&region)?;
    let mut at: Vec<((u32, u32), agda_syntax::position::Range)> = Vec::new();
    for r in tc.st.printing.def_occurrences.as_ref()?.get(&d)? {
        if let Some((f, s, e)) = span(r) {
            if f == rf && s >= rs && e <= re && !at.iter().any(|(p, _)| *p == (s, e)) {
                at.push(((s, e), r.clone()));
            }
        }
    }
    at.sort_by_key(|(p, _)| *p);
    if o.ordinal == 0 {
        return None;
    }
    // Which of the written places: in a clause, the `ordinal`-th.  In a
    // constructor's declaration the traversal meets the argument types
    // (`ConArgType`) and the target's indices (`IndArgType`), each counted
    // apart, and not the target's own head, which is written between the
    // two when it is the data type `d` itself.
    let (index, expected) = match region_step {
        Step::InClause(_) | Step::InDefOf(_) => {
            (o.ordinal as usize - 1, g.occurrence_count(d, (f, region_step)) as usize)
        }
        Step::ConArgType(c) | Step::IndArgType(c) => {
            let args = g.occurrence_count(d, (f, Step::ConArgType(c))) as usize;
            let indices = g.occurrence_count(d, (f, Step::IndArgType(c))) as usize;
            // A record's target is not written: its constructor's type is
            // made from the fields.
            let head = usize::from(d == f && !record);
            let index = match region_step {
                Step::ConArgType(_) => o.ordinal as usize - 1,
                _ => args + head + o.ordinal as usize - 1,
            };
            (index, args + head + indices)
        }
        _ => return None,
    };
    if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
        eprintln!(
            "positivity_occurrence_range: {} at {index} of {expected} met, {} written",
            tc.st.terms.qname(d),
            at.len()
        );
    }
    if expected != at.len() {
        return None;
    }
    at.get(index).map(|(_, r)| r.clone())
}

/// The `IsRecord`/`IsData` half of upstream's `isDatatype`: `Some(true)` for a
/// record, `Some(false)` for a data type, `None` for everything else — and for
/// a data or record type that is a *copy* (`dataClause`/`recClause` set),
/// which upstream also declines to check here.
fn data_or_record(tc: &Tc<'_>, q: QNameId) -> Option<bool> {
    let def = tc.st.def_id(q).and_then(|i| tc.st.definition(i))?;
    match &def.the_def {
        Defn::Datatype(d) if d.clause.is_none() => Some(false),
        Defn::Record(r) if r.clause.is_none() => Some(true),
        _ => None,
    }
}

/// `setMutual q qs`, with `qs` read off the occurrence graph's strongly
/// connected components exactly as upstream's `sccMap` is.
///
/// Upstream guards with `whenM (isNothing <$> getMutual q)`: a definition that
/// already knows its block is left alone.

/// Write [`crate::monad::state::DatatypeData::positivity_checked`].
///
/// Separate from [`set_mutual`] on purpose: `setMutual` runs for a cancelled
/// check too, so the two must not share a write.
fn mark_positivity_checked(tc: &mut Tc<'_>, q: QNameId, decided: bool) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    if !matches!(&def.the_def, Defn::Datatype(_) | Defn::Record(_)) {
        return;
    }
    tc.st.patch_defn(did, DefnPatch::PositivityChecked(decided));
}
fn set_mutual(
    tc: &mut Tc<'_>,
    g: &OccGraph,
    components: &std::cell::OnceCell<Vec<Option<u32>>>,
    names: &[QNameId],
    q: QNameId,
) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else { return };
    let already = match &def.the_def {
        Defn::Datatype(d) => d.mutual.is_some(),
        Defn::Record(r) => r.mutual.is_some(),
        Defn::Function(f) => f.mutual.is_some(),
        // `getMutual_` is `Nothing` for every other `Defn`, and `setMutual`
        // has nowhere to write it.
        _ => return,
    };
    if already {
        return;
    }
    let scc = scc_of(g, components.get_or_init(|| g.cyclic_components()), names, q);
    let patch = match &def.the_def {
        Defn::Datatype(_) => DefnPatch::DataMutual(Some(scc)),
        Defn::Record(_) => DefnPatch::RecMutual(Some(scc)),
        Defn::Function(_) => DefnPatch::FunMutual(Some(scc)),
        _ => return,
    };
    tc.st.patch_defn(did, patch);
}

/// Upstream's `sccMap`: `[]` for an acyclic node, the whole component for a
/// cyclic one.
///
/// `p` and `q` are in one component exactly when each reaches the other
/// (`transitive_occurrence(p, q) != Unused`), and `q` is cyclic exactly when
/// it reaches itself: that is what this used to compute with `O(n²)`
/// reachability queries over the block's names, each a search of the whole
/// graph (over half the instructions of checking TypeTopology
/// `Groups.Free`).  [`OccGraph::cyclic_components`] gives the same relation
/// from one Tarjan pass (`stronglyConnComp g`, `Positivity.hs:72`); the
/// component is still listed in the order of `names`.
fn scc_of(g: &OccGraph, components: &[Option<u32>], names: &[QNameId], q: QNameId) -> Box<[QNameId]> {
    let component = |a: QNameId| g.node_index(Node::DefNode(a)).and_then(|i| components[i]);
    let reaches = |a: QNameId, b: QNameId| component(a).is_some() && component(a) == component(b);
    // `AcyclicSCC (DefNode q) -> Map.singleton q []`.
    if !reaches(q, q) {
        return Box::new([]);
    }
    names
        .iter()
        .copied()
        .filter(|&p| p == q || (reaches(q, p) && reaches(p, q)))
        .collect()
}

/// `setArgOccurrences q (mergeOccs args oldOccs)`.
fn set_arg_occurrences(tc: &mut Tc<'_>, g: &OccGraph, q: QNameId) -> TCM<()> {
    let Some(did) = tc.st.def_id(q) else {
        return Ok(());
    };
    let Some(def) = tc.st.definition(did) else {
        return Ok(());
    };
    // `hasDefinition`: upstream declines to give argument occurrences to
    // anything without a body, because "things without a definition would be
    // judged constant in all arguments, since no occurrence could possibly be
    // found" (issue #3404) — i.e. the empty analysis would read as `Unused`,
    // which is a *pass*.
    //
    // A `Function` with no clauses is, in this port, also a thing without a
    // definition, and the same reasoning applies to it.  Upstream never
    // analyses one: every function of a checked block has its clauses, and a
    // projection has its defining clause `p (c x₀ … xₙ) = xᵢ`.  Here a
    // projection has no clause (`rules::record`; positivity stands one in,
    // see `positivity::check::plan_definition`), and a definition whose check
    // was postponed (`CheckFunDef`) has none until the constraint is solved,
    // after which `mutual_checks_late` analyses the block again.  The first
    // run must not record `Unused` for it: `merge_occurrences` lets a
    // recorded non-`Mixed` occurrence win over the later analysis
    // (`mergeOccs`, `Positivity.hs:145`), so the empty analysis would stick
    // and `computePolarity` would make every argument `Nonvariant`.  Leaving
    // the occurrences unset reads as `Mixed`, which skips nothing.
    let clauseless_function = matches!(
        &def.the_def,
        Defn::Function(f) if f.clauses.is_empty() && f.projection.is_none()
    );
    if clauseless_function
        || !matches!(
            def.the_def,
            Defn::Function(_) | Defn::Datatype(_) | Defn::Record(_)
        )
    {
        return Ok(());
    }
    let old = def.arg_occurrences.clone();
    let ty = def.ty.get();
    // `getDefArity`: the number of `Pi`s, minus `projectionArgs`.
    let projection_args = match &def.the_def {
        Defn::Function(f) => f
            .projection
            .as_ref()
            .map_or(0, |p| p.index.saturating_sub(1)),
        _ => 0,
    };
    // `telView` does not reduce, and upstream's `getDefArity` does — a `Pi`
    // whose codomain is a defined name has arity 2, not 1.  See
    // [`positivity::check::def_arity`], which records what that cost.
    let arity = positivity::check::def_arity(tc, ty, projection_args)?;
    if arity == 0 {
        return Ok(());
    }
    // A graph the traversal gave up on is missing edges, and a missing edge
    // reads as `Unused` here — which `computePolarity` turns into
    // `Nonvariant`, which `compareElims` SKIPS.  For a data or record type the
    // verdict below refuses the whole block, but nothing refuses a *function*
    // block, so this is the only place that can stop it.  Measured: at
    // `eaff9d4`, when a projection in a clause body was a gap,
    // `scripts/positivity-proj-oracle.sh`'s three `Rej*Polarity` rows
    // (`F a x ≡ F b x` by refl) were wrong accepts.  Upstream has no gaps, so
    // there is nothing to port; `Mixed` is the answer that skips nothing.
    let inferred = if g.is_complete() {
        positivity::check::arg_occurrences(g, q, arity)
    } else {
        vec![positivity::occurrence::Occurrence::Mixed; arity as usize]
    };
    let merged = positivity::check::merge_occurrences(&inferred, &old);
    if std::env::var_os("RAGDA_POSITIVITY_DEBUG").is_some() {
        eprintln!("args of {} = {:?} (complete {})", tc.st.terms.qname(q), merged, g.is_complete());
    }
    tc.st
        .patch_defn(did, DefnPatch::DefArgOccurrences(merged));
    Ok(())
}

/// The record arm of `checkStrictlyPositive`: eta must be off for an
/// unguardedly recursive record, and a recursive record must have declared
/// itself `inductive` or `coinductive`.
///
/// ```haskell
/// case loop of
///   o | o <= StrictPos -> unguardedRecord q >> checkInduction q
///   o | o <= GuardPos  -> checkInduction q
///   Unused             -> {- not recursive -}
///   _                  -> return ()
/// ```
///
/// Leaving eta *on* for an unguardedly recursive record is not a cosmetic
/// miss: `etaExpandRecord` on one does not terminate.  So a verdict this port
/// cannot turn into one of the three cases is
/// [`TCErr::NotImplemented`](crate::monad::base::TCErr::NotImplemented)
/// rather than "assume not recursive".
fn check_record_recursion(
    tc: &mut Tc<'_>,
    g: &OccGraph,
    verdict: &Positivity,
    q: QNameId,
) -> TCM<()> {
    // `loop <- case loop of Nothing -> transitiveOccurrence …; Just l -> pure l`:
    // under `NO_POSITIVITY_CHECK` upstream still computes the occurrence for
    // *this* ladder.  Reading it off a graph that gave up would be a guess, so
    // that case raises instead.
    let recursion = match verdict {
        Positivity::StrictlyPositive { .. } => positivity::record_recursion(verdict),
        // `Just loop` from the positivity arm: `loop <= JustPos`, so the
        // ladder's first case (`o <= StrictPos`).
        Positivity::NotStrictlyPositive { loop_occurrence, .. } if g.is_complete() => {
            positivity::record_recursion(&Positivity::StrictlyPositive { loop_occurrence: *loop_occurrence })
        }
        Positivity::NotChecked { .. } if g.is_complete() => {
            let loop_occurrence =
                g.transitive_occurrence(Node::DefNode(q), Node::DefNode(q));
            positivity::record_recursion(&Positivity::StrictlyPositive { loop_occurrence })
        }
        _ => None,
    };
    let Some(recursion) = recursion else {
        return Err(TCErr::NotImplemented(
            "the recursion of a record the positivity checker could not decide              (Positivity.hs: unguardedRecord / checkInduction)",
        ));
    };
    match recursion {
        RecordRecursion::NotRecursive => Ok(()),
        RecordRecursion::Guarded => check_induction(tc, q),
        RecordRecursion::Unguarded => {
            unguarded_record(tc, q)?;
            check_induction(tc, q)
        }
    }
}

/// `unguardedRecord q` (`Records.hs:511`), as of Agda 2.9.0:
///
/// ```haskell
/// unguardedRecord q = getConstInfo q <&> theDef >>= \case
///     Record{ recEtaEquality' = EtaEquality eta etaProvenance } -> do
///       when (eta == YesEta) do
///         case etaProvenance of
///           -- Default eta: user might not be aware of the danger, so give a hard error.
///           EtaFromOption    -> setCurrentRange q $ typeError $ UnguardedEtaRecord q
///           -- Declared eta: user has some awareness, so just give a warning.
///           EtaFromDirective -> setCurrentRange q $ warning $ UnguardedEtaRecordW q
///           -- User has turned off the warning with the @ETA_EQUALITY@ pragma.
///           EtaFromPragma    -> return ()
/// ```
///
/// # This used to be the pre-2.9 behaviour, and that was a wrong accept
///
/// Before PR #8533 upstream *repaired* an unguarded eta record by switching
/// eta off (`recEtaEquality' = Inferred NoEta`), and this function did the
/// same. 2.9.0 rejects it instead. The repair made
/// `test/Fail/UnguardedEtaRecord.agda` — `record R : Set where inductive;
/// field f : R` — exit 0 where `agda` exits 42. It was invisible only because
/// the post-pass audit's `Defn::Record` arm refused every recursive record
/// anyway; relaxing that arm to upstream's own rule is what exposed it.
///
/// Provenance mapping: [`EtaEquality::Inferred`] is `EtaFromOption` (no
/// directive) and [`EtaEquality::Specified`] is `EtaFromDirective`. The
/// `EtaFromDirective` arm is a benign warning upstream (exit 0, eta stays on),
/// which is what returning `Ok` with eta untouched reproduces, minus the
/// printed warning. `{-# ETA_EQUALITY #-}` (`EtaFromPragma`) is stored as
/// `Specified(true)` plus membership of [`TCState::eta_from_pragma`], and that
/// membership is upstream's `EtaFromPragma -> return ()`: no error, no warning.
///
/// [`TCState::eta_from_pragma`]: crate::monad::state::TCState::eta_from_pragma
fn unguarded_record(tc: &mut Tc<'_>, q: QNameId) -> TCM<()> {
    if tc.st.eta_from_pragma.contains(&q) {
        return Ok(());
    }
    let eta = tc
        .st
        .def_id(q)
        .and_then(|d| tc.st.definition(d))
        .and_then(|d| match &d.the_def {
            Defn::Record(r) => Some(r.eta_equality.clone()),
            _ => None,
        });
    match eta {
        // `EtaFromOption -> setCurrentRange q $ typeError $ UnguardedEtaRecord q`.
        Some(EtaEquality::Inferred(true)) => {
            let r = agda_syntax::position::HasRange::range(tc.st.terms.qname(q));
            tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
                type_error(tc, TypeError::UnguardedEtaRecord(q))
            })
        }
        // `EtaFromDirective -> setCurrentRange q $ warning $ UnguardedEtaRecordW q`,
        // printed by `Pretty/Warning.hs:206-209`.
        Some(EtaEquality::Specified(true)) => {
            let r = agda_syntax::position::HasRange::range(tc.st.terms.qname(q));
            let range = tc.st.side.intern_range(r);
            tc.st.warn(crate::monad::state::TCWarning {
                deferred: false,
                terms: crate::monad::state::PrintedTerms::No,
                name: "UnguardedEtaRecord",
                range,
                message: "Recursive occurrence of this record in its definition is \
                          unguarded, so eta-equality for this record might lead to \
                          non-termination in the type checker.\n\
                          To suppress this warning, use pragma {-# ETA_EQUALITY #-}"
                    .into(),
                context: None,
            });
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `checkInduction q`: a recursive record must say whether it is `inductive`
/// or `coinductive`.  Upstream's `RecursiveRecordNeedsInductivity` warning is
/// in `errorWarnings`, so it is a rejection.
fn check_induction(tc: &mut Tc<'_>, q: QNameId) -> TCM<()> {
    let declared = matches!(
        tc.st.def_id(q).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def),
        Some(Defn::Record(r)) if r.induction.is_some()
    );
    if declared {
        return Ok(());
    }
    // `setCurrentRange (nameBindingSite q) $ warning $ RecursiveRecordNeedsInductivity q`.
    let r = agda_syntax::abstract_syntax::name::HasNameBindingSite::name_binding_site(tc.st.terms.qname(q));
    tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
        type_error(tc, TypeError::RecursiveRecordNeedsInductivity(q))
    })
}

/* -------------------------------------------------------------------------- */
/* checkMaybeAbstractly                                                       */
/* -------------------------------------------------------------------------- */

/// `Info.defAbstract i` and `Info.defOpaque i`, the two `A.DefInfo` fields that
/// decide the reducibility environment a definition is checked in, translated
/// to the type checker's own types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DefAbstraction {
    pub abstr: crate::monad::state::IsAbstract,
    /// `Some(i)` is `OpaqueDef i`, `i` an index into
    /// [`crate::monad::state::TCState::opaque_blocks`].
    pub opaque: Option<u32>,
}

impl DefAbstraction {
    pub const CONCRETE: DefAbstraction = DefAbstraction {
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        opaque: None,
    };

    /// `defAbstract == ConcreteDef && defOpaque == TransparentDef`.
    #[must_use]
    pub fn is_plain(self) -> bool {
        self == DefAbstraction::CONCRETE
    }

    /// The `IsOpaque` to record on a `FunctionData`/`PrimitiveData`.
    #[must_use]
    pub fn is_opaque(self) -> crate::monad::state::IsOpaque {
        match self.opaque {
            Some(i) => crate::monad::state::IsOpaque::OpaqueDef(i),
            None => crate::monad::state::IsOpaque::TransparentDef,
        }
    }
}

/// Read [`DefAbstraction`] off an `A.DefInfo`.
///
/// An `opaque` definition is refused until opaque blocks are wired through:
/// there is no block table entry for its `OpaqueId` to resolve to.
pub fn def_abstraction(tc: &mut Tc<'_>, i: &a::DefInfo) -> TCM<DefAbstraction> {
    let abstr = crate::rules::data::is_abstract(i);
    let opaque = match i.is_opaque {
        common::IsOpaque::TransparentDef => None,
        common::IsOpaque::OpaqueDef(o) => Some(crate::opacity::opaque_index(tc, o)?),
    };
    Ok(DefAbstraction { abstr, opaque })
}

/// `checkMaybeAbstractly` (`Rules/Decl.hs:264`).
///
/// ```haskell
/// checkMaybeAbstractly abs cont = do
///   let k1 = localTC (set lensIsAbstract (anyIsAbstract abs))
///   k2 <- case jointOpacity abs of
///     UniqueOpaque i     -> pure $ localTC (set eCurrentOpaqueId (Just i))
///     NoOpaque           -> pure id
///     DifferentOpaque hs -> __IMPOSSIBLE__
///   k1 (k2 cont)
/// ```
///
/// Note the asymmetry upstream has and this keeps: `lensIsAbstract` is *set*
/// either way (a concrete definition is checked in `ConcreteMode`, even
/// inside an abstract one's `where` block), while a transparent definition
/// leaves `eCurrentOpaqueId` as it found it.
pub fn check_maybe_abstractly<R>(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let da = def_abstraction(tc, i)?;
    let run = |tc: &mut Tc<'_>| crate::opacity::with_is_abstract(tc, da.abstr, k);
    match da.opaque {
        Some(o) => crate::opacity::with_opaque_id(tc, Some(o), run),
        None => run(tc),
    }
}

/// `whenAbstractFreezeMetasAfter` (`Rules/Decl.hs:547`).
///
/// ```haskell
/// whenAbstractFreezeMetasAfter Info.DefInfo{defAccess, defAbstract, defOpaque} m = do
///   if (defAbstract == ConcreteDef && defOpaque == TransparentDef) then m else do
///     (a, ms) <- metasCreatedBy m
///     locallyTCState stInstanceHack (const True) $
///       wakeupConstraints_   -- solve emptiness and instance constraints
///     let oms = MapS.keys $ openMetas ms
///     xs <- freezeMetas oms
///     return a
/// ```
///
/// Issues #418 and #2102: "We freeze metas in type signatures of abstract
/// definitions, to prevent leakage of implementation details."  Without it,
/// `abstract f : _ ; f = zero` solves `f`'s type from its body, and every
/// later use of `f` learns that it is a `Nat` — which `agda` rejects
/// (`[UnsolvedMetaVariables]`) and this build would accept.
fn when_abstract_freeze_metas_after<R>(
    tc: &mut Tc<'_>,
    da: DefAbstraction,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if da.is_plain() {
        return k(tc);
    }
    let meta_lo = tc.st.meta_count();
    let r = k(tc)?;
    // `(a, ms) <- metasCreatedBy m`: the metas *m* created, fixed here,
    // before the wake.  A postponed problem of an earlier declaration that
    // the wake resumes and re-postpones gets a fresh meta, which is not one
    // of `ms` and must not be frozen: TypeTopology `Locales.InitialFrame`
    // re-postponed `meet`'s `Ɐ (P , Q) , …` lambda inside `dist`'s abstract
    // freeze, and the frozen meta was then never solved.
    let meta_hi = tc.st.meta_count();
    // `wakeupConstraints_` (`Constraints.hs:255-261`): wake every sleeping
    // constraint whose blocker names no *problem*, and drain the queue.
    // Under `stInstanceHack`, as upstream.
    //
    // This used to wake the ones blocked on a problem too, "which a retry
    // re-parks anyway".  It does not: an `UnBlock` parked on its problem
    // (`blockTermOnProblem`) is not a comparison that blocks again, it
    // *releases the blocked term* when run, problem solved or not.
    crate::instance_arguments::with_instance_hack(tc, |tc| {
        tc.st.wake_constraints_not_blocked_on_problems();
        crate::constraints::solve_awake_constraints(tc, true)
    })?;
    freeze_metas(tc, meta_lo, meta_hi);
    Ok(r)
}

/* -------------------------------------------------------------------------- */
/* checkTypeSignature / checkAxiom                                            */
/* -------------------------------------------------------------------------- */

/// `checkTypeSignature'` (`Rules/Decl.hs:902`).
///
/// ```haskell
/// checkTypeSignature' gtel (A.Axiom funSig i info mp x e) =
///     let abstr = case Info.defAccess i of
///           PrivateAccess{}
///             | Info.defAbstract i == AbstractDef -> inConcreteMode
///               -- Issue #2321, only go to AbstractMode for abstract definitions
///               -- Issue #418, #3744, in fact don't go to AbstractMode at all
///             | otherwise -> inConcreteMode
///           PublicAccess  -> inConcreteMode
///     in abstr $ checkAxiom gtel funSig i info mp x e
/// ```
///
/// Every arm is `inConcreteMode`: the *type* of an abstract definition may
/// not see through any abstract definition, its own block's included (issue
/// #418), or an abstract body could leak into a public type.
pub fn check_type_signature(tc: &mut Tc<'_>, ax: &a::decl::Axiom) -> TCM<()> {
    let da = def_abstraction(tc, &ax.info)?;
    crate::opacity::in_concrete_mode(tc, |tc| {
        check_axiom(
            tc,
            ax.kind,
            &ax.arg_info,
            &ax.name,
            None,
            &ax.ty,
            &ax.info.is_instance,
            &ax.info.access,
            da,
            ax.polarities.as_ref(),
        )
    })
}

/// `checkSig`.
///
/// ```haskell
/// checkSig kind i erased x gtel t =
///   checkTypeSignature' (Just gtel) $
///     A.Axiom kind i (setQuantity (asQuantity erased) defaultArgInfo) Nothing x t
/// ```
///
/// Note what the synthesised `ArgInfo` is: `defaultArgInfo` with only the
/// quantity set from `erased`.  A `data`/`record` signature therefore carries
/// the *erasure* of its `@0` annotation into `defArgInfo` and nothing else,
/// which is what `checkQuantity'` later reads.
pub fn check_sig(
    tc: &mut Tc<'_>,
    kind: KindOfName,
    i: &a::DefInfo,
    erased: &Erased,
    name: &a::name::QName,
    gtel: &a::GeneralizeTelescope,
    ty: &a::Expr,
) -> TCM<()> {
    // A signature that generalises (`gtel.vars` non-empty) goes through
    // `generalizeTelescope` inside `check_axiom_`; see
    // [`crate::generalize::generalize_telescope_sig`].
    let mut info = common::default_arg_info();
    info.modality.quantity = erased.as_quantity();
    // `checkTypeSignature'`'s `inConcreteMode`, and `checkAxiom`'s
    // `whenAbstractFreezeMetasAfter i` with the signature's own `i`.
    let da = def_abstraction(tc, i)?;
    crate::opacity::in_concrete_mode(tc, |tc| {
        check_axiom(
            tc,
            kind,
            &info,
            name,
            Some(gtel),
            ty,
            // `checkSig` synthesises its `A.Axiom` from `defaultArgInfo` and
            // never marks it an instance; a `data`/`record` *signature* is
            // not one.
            &common::IsInstance::NotInstanceDef,
            // Inert: only the instance path reads it.
            &common::Access::PublicAccess,
            da,
            // `A.Axiom kind i … Nothing x t`.
            None,
        )
    })
}

/// `checkAxiom`.
///
/// ```haskell
/// checkAxiom gentel kind i info0 mp x e = ... $ do
///   rel <- max (getRelevance info0) <$> viewTC eRelevance
///   checkIrrelevanceAllowed rel
///   let c    = getCohesion info0
///       p    = getModalPolarity info0
///       mod  = Modality rel (getQuantity info0) c p
///       info = setModality mod info0
///   applyWhen polarityEnabled (applyPolarityToContext p) $ applyCohesionToContext c $ do
///   (genParams, npars, t) <- workOnTypes $ isType_ e
///   ...
///   addConstant x =<< useTerPragma (defaultDefn info x t lang defn)
/// ```
///
/// # This is where `Definition.modality` is populated
///
/// `defaultDefn info x t lang` sets `defArgInfo = info`, and `info` is
/// `info0` with the *composed* modality — composed with the ambient
/// `eRelevance`, because of Agda issue #610: "if we are in irrelevant context,
/// axioms are irrelevant even if not declared as such".  Getting that
/// composition right is load-bearing: a postulate written inside an irrelevant
/// position must not be usable relevantly just because it was not written `.`.
///
/// # Deviations
///
/// * **`defBlocked` is not set to `MissingClauses`.**  Upstream's `Blocked_` is
///   `Blocked Blocker () | NotBlocked NotBlocked_ ()`; the port's `defBlocked`
///   is a bare [`Blocker`], which cannot express `NotBlocked (MissingClauses
///   x)`.  It affects error *messages* for a signature whose clauses have not
///   been seen, not what is accepted.
/// * **`checkIrrelevanceAllowed`, `PostulatedSizeInModule`, the polarity
///   occurrence computation, `TopLevelPolarity`/`DatatypeIndexPolarity`, the
///   instance table and `useTerPragma` are not here.**  Every one of them needs
///   either pragma options or a pass that does not exist; each is a missing
///   *rejection*, so the direction is over-acceptance **only** for programs
///   that upstream rejects for those specific reasons — `--sized-types` in a
///   parameterised module, a top-level polarity annotation, a polarity pragma
///   that is too long.  None of them is a logical-soundness hole in the way
///   `checkModality` was: they are all option- or annotation-well-formedness.
/// * **Generalisable telescopes.**  `gentel` is threaded only far enough to
///   reject it: `checkGeneralizeTelescope` is `TypeChecking/Generalize.hs`.
///   The *plain* telescope of a `data`/`record` signature is handled, because
///   that is just `check_pi_telescope`.
pub fn check_axiom(
    tc: &mut Tc<'_>,
    kind: KindOfName,
    info0: &ArgInfo,
    x: &a::name::QName,
    tel: Option<&a::GeneralizeTelescope>,
    e: &a::Expr,
    // `Info.defInstance i`, threaded so that the tail of this function can do
    // upstream's `addTypedInstance`.  A separate parameter rather than the
    // whole `A.DefInfo` because `check_sig` synthesises its own and has no
    // `DefInfo` to hand.
    is_instance: &common::IsInstance,
    // `Info.defAccess i`, for the same reason: `addTypedInstance` needs it to
    // stand in for `candidate`'s missing `isNameInScope` filter.
    access: &common::Access,
    // `Info.defAbstract i` / `Info.defOpaque i`: `whenAbstractFreezeMetasAfter
    // i`, and the `funAbstr`/`funOpaque` a function's signature is installed
    // with.
    da: DefAbstraction,
    // `mp`: the `POLARITY` pragma's occurrences, if any (`A.Axiom`'s `Maybe
    // PragmaPolarities`).
    mp: Option<&agda_syntax::concrete::fixity::PragmaPolarities>,
) -> TCM<()> {
    // `checkAxiom gentel kind i info0 mp x e = whenAbstractFreezeMetasAfter i $ …`
    when_abstract_freeze_metas_after(tc, da, |tc| {
        check_axiom_(tc, kind, info0, x, tel, e, is_instance, access, da, mp)
    })
}

/// A `POLARITY` pragma's occurrence, as the positivity checker's
/// `Occurrence` (upstream they are one type; see `agda_syntax::concrete`'s
/// deviation note).
fn occurrence_from_pragma(o: agda_syntax::concrete::Occurrence) -> Occurrence {
    use agda_syntax::concrete::Occurrence as C;
    match o {
        C::Mixed => Occurrence::Mixed,
        C::JustNeg => Occurrence::JustNeg,
        C::JustPos => Occurrence::JustPos,
        C::StrictPos => Occurrence::StrictPos,
        C::GuardPos => Occurrence::GuardPos,
        C::Unused => Occurrence::Unused,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_axiom_(
    tc: &mut Tc<'_>,
    kind: KindOfName,
    info0: &ArgInfo,
    x: &a::name::QName,
    tel: Option<&a::GeneralizeTelescope>,
    e: &a::Expr,
    is_instance: &common::IsInstance,
    access: &common::Access,
    da: DefAbstraction,
    mp: Option<&agda_syntax::concrete::fixity::PragmaPolarities>,
) -> TCM<()> {
    // `rel <- max (getRelevance info0) <$> viewTC eRelevance` (issue #610).
    // `composeRelevance` coincides with `max` — see `common::compose_relevance`.
    let rel = common::compose_relevance(&info0.modality.relevance, &tc.env.cold.modality.relevance);
    // `checkIrrelevanceAllowed rel` (`Rules/Decl.hs:608`), on the *composed*
    // relevance, exactly as upstream: an axiom in an irrelevant context is
    // irrelevant whether or not it says so (issue #610).  A no-op unless
    // `--no-irrelevance`.
    crate::rules::modality::check_irrelevance_allowed(tc, &rel)?;
    let c = info0.modality.cohesion;
    let p = info0.modality.polarity;
    let md = Modality {
        relevance: rel,
        quantity: info0.modality.quantity.clone(),
        cohesion: c,
        polarity: p,
    };

    // `applyCohesionToContext c $ workOnTypes $ isType_ e`.
    //
    // `applyWhen polarityEnabled (applyPolarityToContext p)` is *not* here:
    // `polarityEnabled` is `optPolarity`, which is off by default upstream, and
    // `rules::modality` exports no `apply_polarity_to_context` (only
    // `work_on_types`' internal use of it).  Under default flags this is the
    // identity, so omitting it is faithful rather than a gap — but it becomes
    // one the moment `--polarity` is threaded in.
    // ```haskell
    // (genParams, npars, t) <- workOnTypes $ case gentel of
    //   Nothing     -> ([], 0,) <$> isType_ e
    //   Just gentel -> checkGeneralizeTelescope fromData Nothing gentel $
    //     \genParams ptel -> do t <- workOnTypes $ isType_ e
    //                           return (genParams, size ptel, abstract ptel t)
    // ```
    //
    // With no generalisable variables `checkGeneralizeTelescope` is the plain
    // telescope check, fused here into the `Pi`.  With some, it is
    // [`crate::generalize::generalize_telescope_sig`].
    // `checkTacticAttribute (LamNotPi fromData)` on a parameter binder
    // (`Rules/Term.hs:460`): `TacticAttributeNotAllowed` for a data type,
    // checked and kept for anything else.  The telescope is fused into the
    // `Pi` below, which would treat the binder as an ordinary `Pi` binder and
    // *keep* the tactic, so the decision is taken here.  Only the shape whose
    // error upstream certainly reaches first is reported — the very first
    // binder of a data telescope; every other tactic-carrying parameter is
    // refused (the kept-tactic half needs record parameters' `domTactic`
    // threaded through `Rules/Record.hs`, which is not ported).
    if let Some(g) = tel {
        let tac_at = g.telescope.iter().enumerate().find_map(|(i, b)| match b {
            a::TypedBinding::TBind(t) => t.info.tactic.the_tactic_attribute().map(|tac| (i, tac)),
            _ => None,
        });
        if let Some((i, tac)) = tac_at {
            if i == 0 && g.vars.is_empty() && kind == KindOfName::DataName {
                // `checkTacticAttribute (LamNotPi ModTelData) (Ranged r e) =
                // setCurrentRange r $ typeError TacticAttributeNotAllowed`.
                let r = tac.range.clone();
                return tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
                    crate::rules::type_error(tc, TypeError::TacticAttributeNotAllowed)
                });
            }
            // A record signature's telescope is `LamNotPi ModTelNotData`:
            // the tactic is checked and kept, which is what the `Pi` below
            // does with it.
            if !(kind == KindOfName::RecName && g.vars.is_empty()) {
                return Err(TCErr::NotImplemented(
                    "@tactic attribute on a data parameter after the first, or with \
                     generalised variables",
                ));
            }
        }
    }
    let (ty, n_pars, gen_params) = modality::apply_cohesion_to_context(tc, c, |tc| {
        modality::work_on_types(tc, |tc| match tel {
            None => Ok::<_, TCErr>((term::is_type_(tc, e)?, 0, Vec::new())),
            Some(g) if g.vars.is_empty() => {
                // `npars`, upstream's `size ptel`.  `check_pi_telescope` fuses
                // the telescope into the `Pi` rather than materialising it, so
                // the count comes from the abstract binders;
                // [`data::sig_n_pars`] counts exactly the ones that become a
                // `Pi`, which is what `bindParameters` will strip back off.
                let t = term::check_pi_telescope(tc, &g.telescope, e)?;
                Ok((t, crate::rules::data::sig_n_pars(&g.telescope), Vec::new()))
            }
            Some(g) => {
                let (gp, n, t) = crate::generalize::generalize_telescope_sig(tc, g, |tc| {
                    modality::work_on_types(tc, |tc| term::is_type_(tc, e))
                })?;
                Ok((t, n, gp))
            }
        })
    })?;

    // `abstract ptel t`: `instance Abstract Type` is `telePi_`
    // (`Substitute.hs:653`), so every parameter of the signature stays an
    // `Abs`, named, even one the rest does not depend on.  Fusing the
    // telescope into the `Pi` (`check_pi_telescope`) made such a parameter a
    // `NoAbs`.  A data type's is re-added with `telePi` (`Rules/Data.hs:90`),
    // which is what the fused form already is; a record's keeps this one
    // (`Rules/Record.hs:235`, "we make sure we get the original names"), and
    // `Cmd_infer` on a record type printed `(A : Set) → (A → Set) → Set`
    // where agda prints `(A : Set) (B : A → Set) → Set`.
    let ty = match tel {
        Some(g) if g.vars.is_empty() && kind == KindOfName::RecName => params_as_abs(tc, ty, n_pars as usize),
        _ => ty,
    };

    // "Andreas, 2015-03-17 Issue 1428: Do not postulate sizes in parametrized
    // modules!" (`Rules/Decl.hs:657-659`).
    if kind == KindOfName::AxiomName {
        let s = crate::conversion::sorts::reduce_sort(tc, ty.sort)?.ignore();
        if crate::sized_types::is_size_univ(tc, s) && tc.env.context.len() > 0 {
            return crate::rules::generic_error(
                tc,
                "PostulatedSizeInModule: We don't like postulated sizes in parametrized modules.",
            );
        }
    }

    // ```haskell
    // occs <- case mp of
    //   Nothing -> return eoccs
    //   Just occs1 -> do
    //     when (any (/= Mixed) eoccs) $ typeError (ExplicitPolarityVsPragma x)
    //     let occs = List1.toList occs1
    //     let m = length occs
    //     TelV tel _core <- telViewUpTo m t
    //     let n = size tel
    //     when (n < m) do warning $ TooManyPolarities x $ …
    //     return $ map' rangedThing occs
    // …
    // let pols = map' polFromOcc occs
    // addConstant x =<< do useTerPragma $ defn
    //   { defArgOccurrences = occs, defPolarity = pols, … }
    // ```
    //
    // (`Rules/Decl.hs:661-724`.)  `eoccs` is `[]`: it is read off `@++`-style
    // annotations only under `--polarity`, which this build does not honour,
    // so `ExplicitPolarityVsPragma` cannot fire.
    let occs: Vec<Occurrence> = match mp {
        None => Vec::new(),
        // A pragma on something other than a postulate is upstream's
        // `PolarityPragmasButNotPostulates` warning (the occurrences are then
        // overwritten by the positivity pass of the definition's block).  No
        // warning can be printed here, so it is refused.
        Some(_) if kind != KindOfName::AxiomName => {
            return Err(TCErr::NotImplemented(
                "a POLARITY pragma on a name that is not a postulate \
                 (the PolarityPragmasButNotPostulates warning)",
            ));
        }
        // `TooManyPolarities` (`n < m`) is only a warning since #7851, and the
        // whole list is kept (`map' rangedThing occs`); the surplus names
        // argument positions that never occur
        // (`Succeed/TooManyPolarities`, exit 0 upstream).
        Some(occs1) => {
            // `TelV tel _core <- telViewUpTo m t; when (size tel < m) $
            // warning $ TooManyPolarities x $ drop n occs`.
            let m = occs1.len();
            let mut n = 0usize;
            let mut t = ty;
            while n < m {
                let r = crate::reduce::reduce(tc, t.term)?;
                let Term::Pi(_, cod) = tc.st.terms.view(r) else {
                    break;
                };
                // `absBody`: a `NoAbs` body is raised past the binder.
                t = if cod.is_no_abs() {
                    let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                    crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
                } else {
                    cod.body
                };
                n += 1;
            }
            if n < m {
                let qid = tc.st.terms.intern_qname(x.clone());
                crate::warning_pretty::too_many_polarities(tc, qid, m - n);
            }
            occs1.iter().map(|o| occurrence_from_pragma(o.thing)).collect()
        }
    };
    // `abstract tel'` in `addConstant` (`Substitute.hs:676-682`): a
    // non-empty list gets one `Mixed` / `Invariant` per module parameter in
    // front; an empty one stays empty.
    let n_cxt = tc.context_telescope().len();
    add_constant(tc, x, ty, md, kind, n_pars, da)?;
    if !occs.is_empty() {
        let mut all = vec![Occurrence::Mixed; n_cxt];
        all.extend(occs.iter().copied());
        let mut pols = vec![crate::monad::state::Polarity::Invariant; n_cxt];
        pols.extend(occs.iter().copied().map(crate::polarity::pol_from_occ));
        let qid = tc.st.terms.intern_qname(x.clone());
        let Some(d) = tc.st.def_id(qid) else {
            return crate::monad::base::impossible();
        };
        tc.st.patch_defn(d, DefnPatch::DefArgOccurrences(all));
        tc.st.patch_defn(d, DefnPatch::DefPolarity(pols.into_boxed_slice()));
    }
    // `defGeneralizedParams = genParams` (`Rules/Decl.hs:723`).
    if !gen_params.is_empty() {
        let qid = tc.st.terms.intern_qname(x.clone());
        tc.st.side.gen_param_names.insert(qid, gen_params);
    }

    // `case Info.defInstance i of { InstanceDef kwr -> addTypedInstance kwr x t
    // ; NotInstanceDef -> pure () }` (`Rules/Decl.hs:731`).
    //
    // **This is the only registration site this port has**, and it is the one
    // that matters: an `instance f : T` and an `instance postulate f : T` both
    // arrive here as `A.Axiom`, so both go into `sigInstances`.  `Rules/Def.hs`'s
    // `readdTypedInstance` (`:219`) only *refines* the entry for an alias
    // definition with no type signature, and `Rules/Record.hs`'s two sites
    // (instance fields and an `instance` record constructor) are not reached by
    // this port's `record.rs`.
    //
    // # ~~Both omissions lose candidates, which turns a success into
    // `InstanceNoCandidate` rather than into a wrong choice.~~  **False.**
    //
    // That sentence stood here and it is wrong, and `test/Fail/Issue8215` is
    // the counterexample.  It has `record B` with `instance a : A X`,
    // `open B {{…}}`, one unrelated `instance AT : A T`, and asks for an
    // `A T`.  Upstream has *two* candidates — the field projection
    // `a : {X} {{r : B X}} → A X` and `AT` — and the first one **stalls**,
    // because solving it needs a `B T` and there is none.  A stalled candidate
    // makes `checkCandidates` refuse to commit: the golden is
    // `[UnsolvedConstraints]`, printing both candidates and "(stuck)".  With
    // `a` never registered, `AT` is the *unique* candidate, the search
    // succeeds, and the file is **accepted** — measured at exit 0 on this
    // build the moment `open R {{…}}` became checkable.
    //
    // The general shape, because it is not about instances: **a lost
    // alternative is not automatically a stricter checker.**  It is stricter
    // only when the alternative would have been *chosen*; when it would have
    // *blocked the choice*, losing it converts a refusal into a decision.
    // "Dropping something can only make us stricter" is the assumption this
    // file has now been wrong about twice, and this is the case that breaks
    // it.
    //
    // `rules::record::check_record_projections` therefore **refuses** an
    // `instance` field rather than skipping it, which is what the fail-closed
    // note on `crate::instance_arguments` (the `private instance` hole) argues
    // for and what this comment used to claim was unnecessary.
    if *is_instance != common::IsInstance::NotInstanceDef {
        let qid = tc.st.terms.intern_qname(x.clone());
        let Some(d) = tc.st.def_id(qid) else {
            return crate::monad::base::impossible();
        };
        // `setCurrentRange x $ addTypedInstance kwr x t` (`Rules/Decl.hs:733`).
        let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(x));
        crate::instance_arguments::add_typed_instance(tc, qid, d, ty, access, range)?;
    }
    // "Andreas, 2016-06-21, issue #2054: Do not default size metas to ∞ in
    // local type signatures" (`Rules/Decl.hs:738-742`), under `traceCall
    // (IsType_ e)` ("need Range for error message").
    term::hl_call(tc, e, |tc| {
        use crate::sized_types::solve::{solve_size_constraints, DefaultToInfty};
        let flag = if tc.env.flags.checking_where() {
            DefaultToInfty::DontDefaultToInfty
        } else {
            DefaultToInfty::DefaultToInfty
        };
        solve_size_constraints(tc, flag)
    })?;
    Ok(())
}

/// The leading `n` `Pi` binders of `ty` as `Abs` (`telePi_` of the
/// telescope they make): a `NoAbs` codomain is raised under its binder.  A
/// type with fewer than `n` syntactic `Pi`s is returned as it is.
fn params_as_abs(tc: &mut Tc<'_>, ty: Type, n: usize) -> Type {
    let mut tel = crate::syntax_internal::Tele::empty();
    let mut cur = ty;
    for _ in 0..n {
        let Term::Pi(d, b) = tc.st.terms.view(cur.term) else {
            return ty;
        };
        let body = if b.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        } else {
            b.body
        };
        tel.extend(b.name, d);
        cur = body;
    }
    crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &tel, cur)
}

/// `checkPrimitive`: a `primitive` block's declaration.
///
/// ```haskell
/// checkPrimitive i x (Arg info e) =
///     traceCall (CheckPrimitive (getRange i) x e) $ do
///     (name, t', pf) <- lookupPrimitiveFunctionQ x
///     let builtinPrimitives = [ PrimNatPlus, …, PrimLevelMax ]
///     when (name `elem` builtinPrimitives) $
///       typeError $ NoSuchPrimitiveFunction (getBuiltinId name)
///     t <- case t' of
///       Nothing -> do
///         unlessM currentModuleIsBuiltinModuleWithSafePostulates $
///           typeError $ TrustedPrimitive x
///         noConstraints $ isType_ e
///       Just t' -> do
///         t <- isType_ e
///         noConstraints $ equalType t t'
///         return t
///     let expectedInfo = defaultArgInfo
///     unless (info == expectedInfo) $
///       typeError $ WrongArgInfoForPrimitive name info expectedInfo
///     bindPrimitive name pf
///     lang <- getLanguage
///     addConstant x (defaultDefn info x t lang Primitive{…})
///       { defArgOccurrences = primFunArgOccurrences pf }
/// ```
///
/// # The order of the two rejections matters
///
/// `builtinPrimitives` is checked **before** the table lookup, and that is not
/// cosmetic.  All ten of those names *are* in `primitiveFunctions`, so a lookup
/// first would find a perfectly good `PrimitiveImpl` for `primNatPlus` and
/// accept `primitive primNatPlus : Nat → Nat → Nat` — which upstream rejects,
/// because that name is spelled by a `{-# BUILTIN NATPLUS #-}` pragma and a
/// `primitive` block for it would install a second, unimplemented definition.
/// `crate::primitive`'s `builtin_primitives_are_all_upstream_primitives` test
/// is what keeps that ordering honest.
///
/// # What is not here
///
/// `noConstraints` is not available in this port, so the `isType_`/`equalType`
/// pair runs without it.  The difference is *when* an unsolved constraint is
/// reported, not whether: `check_solved` at the end of the declaration still
/// refuses a file with constraints left over, so a primitive whose type only
/// matched modulo an unsolved constraint is rejected a little later rather than
/// here.  It cannot be accepted.
fn check_primitive(
    tc: &mut Tc<'_>,
    i: &agda_syntax::info::DefInfo,
    x: &a::name::QName,
    ty: &common::Arg<a::Expr>,
) -> TCM<()> {
    use crate::primitive;
    let info = &ty.info;
    let e = &ty.thing;

    // An `abstract` primitive gets `primAbstr = AbstractDef`, and upstream's
    // `alwaysMakeAbstract` has `makeAbs Primitive{} = __IMPOSSIBLE__`: a use
    // of one from outside its block is an internal error in `agda`, not a
    // verdict this build could match.  Refuse it.
    if i.is_abstract == common::IsAbstract::AbstractDef {
        return Err(TCErr::NotImplemented(
            "an abstract primitive (Monad/Signature.hs alwaysMakeAbstract: \
             makeAbs Primitive{} is __IMPOSSIBLE__)",
        ));
    }

    // `let s = prettyShow (nameCanonical $ qnameName q)`.
    let s = x.name.canonical.to_string();
    let Some(name) = agda_syntax::builtin::PrimitiveId::by_id(&s) else {
        return Err(primitive::no_such_primitive_function(&s));
    };
    // `when (name `elem` builtinPrimitives) $ typeError $ NoSuchPrimitiveFunction`.
    if primitive::is_builtin_not_primitive(name) {
        return Err(primitive::no_such_primitive_function(&s));
    }
    // The primitive's own warnings (`primEraseEquality` under `--without-K`)
    // are raised by the lookup, under the `CheckPrimitive` call.
    let warned = tc.st.warnings().len();
    let pf = primitive::lookup_possibly_trusted_primitive_function(tc, name);
    {
        let xq = tc.st.terms.intern_qname(x.clone());
        crate::warning_pretty::in_primitive_call(tc, warned, agda_syntax::position::HasRange::range(i), xq, e);
    }
    let pf = pf?;

    let t = match pf.ty {
        // `Nothing -> …`: the trusted path.  No entry in this port's table
        // takes it, and it is refused rather than guessed because the guard it
        // needs — `currentModuleIsBuiltinModuleWithSafePostulates` — is not
        // ported, and without the guard "trusted" means "the declared type is
        // accepted unchecked" for *every* module, which is a wrong accept.
        None => {
            return Err(TCErr::NotImplemented(
                "a trusted primitive (Rules/Decl.hs checkPrimitive's `Nothing` arm needs \
                 currentModuleIsBuiltinModuleWithSafePostulates)",
            ))
        }
        Some(expected) => {
            let t = term::is_type_(tc, e)?;
            // `noConstraints $ equalType t t'` (`Rules/Decl.hs:775`).
            crate::constraints::no_constraints(tc, |tc| {
                crate::conversion::equal_type(tc, t, expected)
            })?;
            t
        }
    };

    // `unless (info == expectedInfo) $ typeError $ WrongArgInfoForPrimitive`.
    // Upstream's `expectedInfo` is `defaultArgInfo` for every primitive there
    // currently is ("Currently no special primitives").
    //
    // `Origin` and `FreeVariables` are not part of what upstream compares here
    // in practice — `defaultArgInfo` has `UserWritten`/`unknownFreeVariables`
    // and so does anything the parser builds for a `primitive` block — but
    // hiding and the modality are, and those are what a `{- ... -}`-annotated
    // or `@0`-annotated primitive would differ in.
    let expected = common::default_arg_info();
    if info.hiding != expected.hiding || info.modality != expected.modality {
        return generic_error(
            tc,
            format!("WrongArgInfoForPrimitive: Wrong definition properties for primitive {s}"),
        );
    }

    let qid = tc.st.terms.intern_qname(x.clone());
    add_constant(
        tc,
        x,
        t,
        expected.modality.clone(),
        KindOfName::PrimName,
        0,
        DefAbstraction::CONCRETE,
    )?;
    // `bindPrimitive name pf`, after `addConstant` so that a failure in
    // `addConstant` does not leave the primitive bound to a name with no
    // definition.  Upstream binds first; the `undo_on_error` wrapper around
    // this whole function makes the two orders equivalent, and this one is
    // also correct without it.
    crate::monad::builtin::bind_primitive(
        tc,
        name,
        crate::monad::builtin::PrimFun {
            name: qid,
            arity: pf.arity,
            arg_occurrences: pf.arg_occurrences.clone(),
        },
    )?;
    let Some(d) = tc.st.def_id(qid) else {
        return crate::monad::base::impossible();
    };
    tc.st.patch_defn(
        d,
        DefnPatch::TheDef(Box::new(Defn::Primitive(Box::new(
            crate::monad::state::PrimitiveData {
                abstr: match i.is_abstract {
                    common::IsAbstract::AbstractDef => crate::monad::state::IsAbstract::AbstractDef,
                    common::IsAbstract::ConcreteDef => crate::monad::state::IsAbstract::ConcreteDef,
                },
                name: agda_utils::intern(name.as_str()),
                clauses: Box::new([]),
                inv: Default::default(),
                compiled: None,
                opaque: crate::monad::state::IsOpaque::TransparentDef,
                // `checkPrimitive` installs no clauses at all, so there is
                // nothing for the coverage or termination checker to have run
                // on.
                covered: false,
                terminates: false,
            },
        )))),
    );
    // `{ defArgOccurrences = primFunArgOccurrences pf }`.
    tc.st
        .patch_defn(d, DefnPatch::DefArgOccurrences(pf.arg_occurrences));
    Ok(())
}

/// `checkGeneralize`: a `variable` declaration.
///
/// ```haskell
/// checkGeneralize s i info x e = do
///   (telNames, tGen) <-
///     generalizeType s $ locallyTC eGeneralizeMetas (const YesGeneralizeMeta) $
///       workOnTypes $ isType_ e
///   let n = length telNames
///   lang <- getLanguage
///   addConstant x $ defaultDefn info x tGen lang $
///     GeneralizableVar $ SomeGeneralizableArgs n
/// ```
///
/// `s` is the set of *other* generalisable variables this one's type mentions
/// — `variable A : Set; xs : Vec A n` puts `A` and `n` in `xs`'s set — and the
/// scope checker fills it in (`concrete_to_abstract.rs`'s `NiceGeneralize`
/// arm).  `telNames` is the telescope `generalizeType` abstracted over, so `n`
/// is how many binders a *use* of `x` has to supply metas for; that count is
/// what `Generalize.hs`'s `createGenValue` reads back out of the signature.
///
/// # Deviations
///
/// * **`inConcreteMode`** is not applied.  It is `locallyTC eAbstractMode (const
///   ConcreteMode)`, which only affects whether an `abstract` definition
///   reduces while the type is checked; this port has no `abstract`-aware
///   reduction to switch.
/// * **`defTactic`** (`@tactic` on a `variable`) is not recorded; the port has
///   no tactic machinery and `check_axiom` drops it too.
/// * `getLanguage` is `Language::WithoutK` throughout this port, as everywhere
///   else in this module.
fn check_generalize(tc: &mut Tc<'_>, g: &a::decl::Generalize) -> TCM<()> {
    // The set, as interned ids, sorted by the range of the name — upstream's
    // `sortBy (compare `on` getRange)` inside `createGenValues`.  Doing it here
    // keeps `Generalize.hs` free of `agda_syntax::position`.
    let names = generalizable_names(tc, g.vars.iter());

    // Two refusals that have to happen **before** `generalizeType` runs, not
    // after: `generalizeType` builds a record type and solves metas against it,
    // and if the situation is one this port cannot store the result of, the
    // failure shows up as whatever conversion error that machinery hits first.
    // `~/agda/test/Succeed/OverlapCtx` went from exit 86 to a *wrong reject* at
    // exit 42 that way, and the cause was this check sitting after the call.
    //
    // `addConstant`'s `abstract tel'`, whose precondition [`add_constant`]
    // states: the context must be exactly the enclosing module's parameters,
    // or the abstraction is not what `freeVarsToApply` re-applies at a use
    // site.  A `variable` under any other binders is refused.
    let cxt = tc.context_telescope();
    {
        let m = tc.st.side.intern_module(g.name.module_name.clone());
        let n_params = module_params_to_apply(tc, m)?.len();
        if cxt.len() != n_params {
            return Err(TCErr::NotImplemented(
                "a `variable` declaration under binders that are not module \
                 parameters (Rules/Decl.hs addConstant's `abstract tel`)",
            ));
        }
    }
    // `defaultDefn info x tGen lang` sets `defArgInfo = info`, i.e. the
    // *declared* `ArgInfo` of the `variable`.  `createGenValue` reads it back
    // out for two things: `setModality (getModality (defArgInfo def))` on the
    // meta, and `hideExplicit (defArgInfo def)` for the hiding of the binder
    // the generalisation introduces.
    //
    // This port's `Definition` carries a `Modality`, not a whole `ArgInfo`, so
    // the *hiding* does not survive the round trip.  For `NotHidden` and
    // `Hidden` that is harmless -- `hideExplicit` maps both to `Hidden`, which
    // is what `create_gen_value` reconstructs -- but an instance-declared
    // `variable` would come back `Hidden` where upstream keeps `Instance`, and
    // an instance binder that is merely hidden is a different type.  Refused
    // rather than guessed.
    if matches!(g.arg_info.hiding, common::Hiding::Instance(_)) {
        return Err(TCErr::NotImplemented(
            "an instance-declared generalisable variable (this port's `Definition` \
             stores a `Modality`, not the `ArgInfo` `createGenValue` reads the \
             hiding back out of)",
        ));
    }

    let (tel_names, t_gen) = crate::generalize::generalize_type(tc, &names, |tc| {
        tc.scoped(
            |e| {
                std::rc::Rc::make_mut(&mut e.cold).generalize_metas =
                    crate::generalize::DoGeneralize::YesGeneralizeMeta;
            },
            |tc| modality::work_on_types(tc, |tc| term::is_type_(tc, &g.ty)),
        )
    })?;
    // `abstract tel'` on the definition (`addConstant`):
    //
    // ```haskell
    // abstract tel (SomeGeneralizableArgs n) = SomeGeneralizableArgs (size tel + n)
    // ```
    //
    // (`Substitute.hs:686`).  The module parameters become the leading
    // generalisable arguments of the stored definition.  At a use inside the
    // module `createGenValue`'s `instantiateDef` applies them back off
    // (`apply (SomeGeneralizableArgs n) args = SomeGeneralizableArgs (n -
    // length args)`, `:307`); at a use outside it they stay, and are
    // generalised over like any other argument (`Succeed/Issue3164`'s
    // `check-bla : {Ty : Set} {Γ : Cxt Ty} → T Γ`).
    let n = tel_names.len() as u32 + cxt.len() as u32;
    let t_gen = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, t_gen);

    let qid = tc.st.terms.intern_qname(g.name.clone());
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    let md = g.arg_info.modality.clone();
    let ty = tc.st.terms.promote_ty(t_gen);
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        modality: md,
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: Blocker::never(),
        language: Language::WithoutK,
        the_def: Defn::GeneralizableVar { n_gen: n },
    });
    Ok(())
}

/// The generalisable variables an abstract node mentions, interned and ordered
/// by the range of the name.
///
/// `createGenValues` sorts by range and that order is what the dependency sort
/// falls back on when two variables are independent, so it decides the order of
/// the binders a user sees (issue #3354).  `A.Generalize::vars` and
/// `A.Generalized::names` are both ordered by `QName`'s `Ord`, which is by
/// `NameId` — *not* by range once a module has been opened — hence the explicit
/// sort here.
pub(crate) fn generalizable_names<'a>(
    tc: &mut Tc<'_>,
    xs: impl Iterator<Item = &'a a::name::QName>,
) -> Vec<(crate::syntax_internal::QNameId, agda_syntax::position::Range)> {
    let mut v: Vec<(agda_syntax::position::Range, crate::syntax_internal::QNameId)> = xs
        .map(|q| {
            // `getRange` of the `A.QName` (`Abstract/Name.hs:693`), i.e. of
            // `nameConcrete`, which `resolveName`'s `updateConcreteName`
            // (`Scope/Monad.hs:399`) set to the *use* site, and which
            // `addGeneralizable`'s left-biased `Set.union` keeps from the first
            // use.  Not `nameBindingSite`: sorting by the declaration put
            // `Fail/Issue3655b`'s `b` before `x` (agda: `x b`), which let the
            // generalisation succeed where upstream fails.
            let r = agda_syntax::position::HasRange::range(q);
            (r, tc.st.terms.intern_qname(q.clone()))
        })
        .collect();
    v.sort_by(|a, b| range_key(&a.0).cmp(&range_key(&b.0)).then(a.1.cmp(&b.1)));
    // The range is kept: it is `createGenValue x`'s `setCurrentRange x`.
    v.into_iter().map(|(r, q)| (q, r)).collect()
}

/// The start offset a [`Range`] sorts by; `noRange` sorts first, as upstream's
/// `Ord Range` does.
fn range_key(r: &agda_syntax::position::Range) -> (u32, u32) {
    match r.start() {
        Some(p) => (1, p.pos),
        None => (0, 0),
    }
}

/// `addConstant x (defaultDefn info x t lang defn)`.
///
/// `theDef` follows upstream's `case kind of` exactly for the kinds this wave
/// can produce; `FunName` gets `Function` with no clauses, because that is what
/// `emptyFunctionData` is and what `Rules/Def.hs` will later patch.
///
/// # The `abstract tel` that makes a parameterised module mean anything
///
/// ```haskell
/// addConstant q d = do
///   tel <- getContextTelescope
///   let d' = abstract tel' $ d { defName = q }
///   modifySignature $ updateDefinitions $ HMap.insert q d'
/// ```
///
/// **The signature stores closed definitions.**  A `postulate f : A → A`
/// inside `module M (A : Set)` is stored as `f : (A : Set) → A → A`, and every
/// *use* of `f` re-applies the module parameters (`freeVarsToApply`).  Without
/// the `abstract`, `f`'s recorded type would mention a de Bruijn index that
/// means nothing outside the module and something *else* inside a longer
/// context — which is precisely the wrong-accept this whole change exists to
/// avoid, and why the previous `check_section` refused rather than guessed.
///
/// `hideOrKeepInstance` (upstream's `Constructor{}` arm) and the
/// projection-telescope arm do not apply: [`add_constant`] never builds either
/// shape.
pub(crate) fn add_constant(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    ty: Type,
    md: Modality,
    kind: KindOfName,
    n_pars: u32,
    da: DefAbstraction,
) -> TCM<()> {
    add_constant_(tc, x, ty, md, kind, n_pars, da, true)
}

/// `addConstant' axn info t defaultAxiom` for a `let` axiom
/// (`Rules/Term.hs:2009-2012`): "if addConstant is called under a nontrivial
/// context then it'll automatically quantify the type we give it over the
/// context".  The axiom is abstracted over the *whole* context, whatever the
/// module's parameters are; its one use is the let-bound value
/// `Def axn <$> getContextArgs`, which applies it to exactly that context, so
/// nothing re-applies it through `freeVarsToApply`.
pub(crate) fn add_let_axiom(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    ty: Type,
    md: Modality,
) -> TCM<()> {
    add_constant_(tc, x, ty, md, KindOfName::AxiomName, 0, DefAbstraction::CONCRETE, false)
}

#[allow(clippy::too_many_arguments)]
fn add_constant_(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    ty: Type,
    md: Modality,
    kind: KindOfName,
    n_pars: u32,
    da: DefAbstraction,
    context_is_module_parameters: bool,
) -> TCM<()> {
    let qid = tc.st.terms.intern_qname(x.clone());
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    let the_def = match kind {
        KindOfName::DataName | KindOfName::RecName => {
            // `DataOrRecSig npars`.  The telescope has already been absorbed
            // into `ty` by `check_pi_telescope`, as upstream's `abstract ptel
            // t` does, so `npars` is how many of `ty`'s leading `Pi`s came from
            // it — which is what `checkDataDef`/`checkRecDef` peel back off.
            // Getting this wrong is not cosmetic: `bind_parameters` splits the
            // signature's type at `npars`, so a 0 here would make every
            // parameter of a parameterised `data` look like an *index*.
            Defn::DataOrRecSig { n_pars }
        }
        // `FunName -> FunctionDefn $ set funAbstr_ (Info.defAbstract i)
        //    funD{ _funOpaque = Info.defOpaque i }` — "#4833: set abstract
        // already here so it can be inherited by with functions"
        // (`Rules/Decl.hs:707`).
        // `MacroName -> set funMacro True fun` (`Rules/Decl.hs:709`).
        KindOfName::FunName | KindOfName::MacroName => {
            let mut f = empty_function();
            // `addConstant x =<< do useTerPragma $ defn {…}`
            // (`Rules/Decl.hs:720`).
            f.terminates = tc.env.cold.termination_pragma;
            f.abstr = da.abstr;
            f.opaque = da.is_opaque();
            if kind == KindOfName::MacroName {
                f.flags.0 |= crate::monad::state::FunctionFlags::MACRO;
            }
            Defn::Function(Box::new(f))
        }
        // `AxiomName -> defaultAxiom`.  Upstream's comment: "NB: used also for
        // data and record type sigs".
        _ => Defn::Axiom {
            constr_transp: false,
        },
    };
    // `abstract tel' $ d { defName = q }`, with `tel' = getContextTelescope`.
    //
    // The context must be **exactly** the enclosing module's parameters, for
    // the same reason `Rules/Def.hs`'s `check_fun_def` insists on it: the
    // abstraction is only recoverable at a use site if `freeVarsToApply`
    // re-applies the same binders, and that answers for `x`'s *module*.  The
    // one way to get here otherwise is `Rules/Record.hs`'s `checkProjs`
    // falling through to `checkDecl` for a declaration written after the last
    // field of a parameterised `record`, where the context holds the record's
    // parameters and there is no section to match them.  Upstream copes
    // because `checkRecDef` calls `addSection` for the record module; this
    // port's `record.rs` does not, so the declaration is refused rather than
    // stored with parameters nobody will re-apply.
    let cxt = tc.context_telescope();
    let m = tc.st.side.intern_module(x.module_name.clone());
    let n_params = module_params_to_apply(tc, m)?.len();
    if context_is_module_parameters && cxt.len() != n_params {
        return Err(TCErr::NotImplemented(
            "type signature under binders that are not module parameters \
             (Rules/Decl.hs addConstant's `abstract tel`; a record body needs \
             Rules/Record.hs's addSection)",
        ));
    }
    let (ty, the_def) = abstract_definition(tc, &cxt, ty, the_def)?;
    let ty = tc.st.terms.promote_ty(ty);
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        modality: md,
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: Blocker::never(),
        language: Language::WithoutK,
        the_def,
    });
    Ok(())
}

/// `emptyFunctionData`.
fn empty_function() -> crate::monad::state::FunctionData {
    crate::monad::state::FunctionData {
        clauses: Box::new([]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        projection: None,
        flags: crate::monad::state::FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: crate::monad::state::IsOpaque::TransparentDef,
    }
}

/* -------------------------------------------------------------------------- */
/* checkSection                                                               */
/* -------------------------------------------------------------------------- */

/// `checkSection` / `Rules/Def.hs`'s `newSection`.
///
/// ```haskell
/// checkSection e x tel ds = newSection e x tel $ mapM_ checkDeclCached ds
///
/// newSection e m gtel@(A.GeneralizeTel _ tel) cont =
///   setHardCompileTimeModeIfErased e $
///   checkGeneralizeTelescope ModTelNotData (Just m) gtel $ \ _ tel' -> do
///     addSection m
///     withCurrentModule m cont
/// ```
///
/// # What a parameterised module costs, and where it is paid
///
/// `addSection m` records the checked telescope in `sigSections`, and that
/// table is the entire input to `moduleParamsToApply`, which is the entire
/// input to `freeVarsToApply`.  Three things follow from it and all three are
/// ported:
///
/// 1. **The signature stores closed definitions.**  [`add_constant`] and
///    `Rules/Def.hs`'s `check_fun_def` quantify every definition over
///    `getContextTelescope`, so `f` inside `module P (A : Set)` is recorded as
///    `(A : Set) → …`.
/// 2. **Every use re-applies the parameters that are in scope at the use
///    site.**  [`free_vars_to_apply`], called from
///    [`crate::rules::term::const_info`].  From outside `P` that is none, so
///    the user must write them; from inside it is all of them, so `f` reads as
///    the user wrote it.
/// 3. **The telescope is cumulative.**  A module nested inside a parameterised
///    one records its parent's parameters too, so `getModuleFreeVars` is a
///    `size` rather than a walk.
///
/// Getting (2) wrong does not produce a clean failure: a definition applied to
/// too few parameters has a type with a dangling de Bruijn index, which
/// typechecks against whatever happens to be in the caller's context.  That is
/// why the tests for this in `rules/tests.rs` come in accept/reject *pairs*,
/// every pair checked against `agda` 2.9.0.
///
/// # What a `data` or `record` declaration inside one needs on top
///
/// `Rules/Data.hs`'s `checkDataDef` and `Rules/Record.hs`'s `checkRecDef` both
/// open `def <- instantiateDef =<< getConstInfo name` and then split the type
/// at `npars`, so both had to learn (1) and (2) for themselves; each also
/// calls `addSection (qnameToMName name)` for its own *datatype module*, which
/// is where the constructors' and fields' `QName`s live.  The parameter counts
/// — `dataPars`, `conPars`, `recPars`, `projIndex` — all gain `size Γ`, which
/// is what `Substitute.hs`'s `Abstract Defn` does, and the constructor's type
/// gains Γ *hidden* (`addConstant`'s `Constructor{} -> fmap hideOrKeepInstance
/// tel`) while the type itself gains it visible.  That asymmetry is why
/// `P.Box Ty` is written with the parameter and `P.box t` without it.
///
/// # What still refuses, and why it is a refusal rather than a guess
///
/// * A **generalisable variable** in the telescope — `Generalize.hs`.
/// * A function, signature, `data` or `record` under binders that are **not**
///   module parameters — a declaration written after the last field of a
///   `record`, which `checkProjs` hands to `checkDecl` with the record's
///   parameters in scope.  There is a section for the record module, but its
///   telescope is Γ, not Γ plus the record's parameters, so `freeVarsToApply`
///   would re-apply fewer arguments than `abstract` quantified over.  Each of
///   the four rules checks `size Γ == length (freeVarsToApply name)` and
///   refuses when it does not.
/// * **Refining a module parameter by matching** on the left-hand side; see
///   [`crate::rules::lhs::check_left_hand_side`].
/// * `checkSectionApplication` (`A.Apply`), which needs `applySection`'s
///   copying of a whole module's definitions.
///
/// An **unparameterised** section still goes through the whole path, because
/// `newSection` has no special case for it: it gets an empty section, which is
/// what makes `getSection` return `Just EmptyTel` rather than `Nothing` for
/// every top-level name.
pub fn check_section(
    tc: &mut Tc<'_>,
    _erased: &Erased,
    name: &a::name::ModuleName,
    gtel: &a::GeneralizeTelescope,
    ds: &[a::Declaration],
    cached: bool,
) -> TCM<()> {
    let m = tc.st.side.intern_module(name.clone());
    // `tr = applyUnless (null tel) $ applyWhenJust mm $ \ m ->
    //    traceCallCPS $ CheckModuleParameters m tel`: the telescope is checked
    // under the call, at the telescope's range; the continuation gets the
    // call and range the section was entered with back.
    // `checkSection`'s `mapM_ checkDeclCached ds`; `checkWhere`'s
    // `newSection e m tel $ checkDecls ds` (`cached == false`).
    let body = |tc: &mut Tc<'_>| if cached { check_decls_cached(tc, ds) } else { check_decls(tc, ds) };
    if gtel.telescope.is_empty() {
        return check_section_(tc, m, gtel, &body);
    }
    let r = agda_syntax::position::fuse_ranges(
        gtel.telescope.iter().map(agda_syntax::position::HasRange::range),
    );
    let outer = tc.env.call.clone();
    crate::error_pretty::opaque_call_ranged(
        tc,
        "CheckModuleParameters",
        crate::monad::base::CallRange::of(r),
        |tc| {
            check_section_(tc, m, gtel, &|tc: &mut Tc<'_>| {
                let inner = std::mem::replace(&mut tc.env.call, outer.clone());
                let res = body(tc);
                tc.env.call = inner;
                res
            })
        },
    )
}

fn check_section_(
    tc: &mut Tc<'_>,
    m: crate::monad::base::ModuleId,
    gtel: &a::GeneralizeTelescope,
    ds: &dyn Fn(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    // `checkGeneralizeTelescope ModTelNotData (Just m) gtel $ \ _ tel' -> do
    //    addSection m; withCurrentModule m cont` with generalisable variables:
    // `generalizeTelescope` checks the telescope with the variables as metas,
    // and the section is added in `Γ Δ Θρ`, so the module's parameters are
    // the generalised ones followed by the written ones.  A `let` in the
    // telescope (#3470), a module macro included, is carried across there.
    if !gtel.vars.is_empty() {
        return crate::generalize::generalize_telescope(tc, gtel, true, |tc, _gen_vars, _ptel| {
            add_section(tc, m)?;
            with_current_module(tc, m, ds)
        });
    }
    // `checkGeneralizeTelescope ModTelNotData (Just m) gtel $ \ _ tel' -> do
    //    addSection m; withCurrentModule m cont`.
    //
    // With no generalisable variables `checkGeneralizeTelescope` degenerates
    // to `checkTelescope`, which is [`check_telescope`].
    check_section_telescope(tc, &gtel.telescope, |tc| {
        add_section(tc, m)?;
        // `withCurrentModule m cont`.
        with_current_module(tc, m, ds)
    })
}

/* -------------------------------------------------------------------------- */
/* checkWhere                                                                 */
/* -------------------------------------------------------------------------- */

/// `checkWhere wh ret` (`Rules/Def.hs:1272`): type check a `where` clause.
///
/// ```haskell
/// checkWhere wh@(A.WhereDecls whmod whNamed mds) ret = do
///   when (not whNamed) $ ensureNoNamedWhereInRefinedContext whmod
///   case mds of
///     Nothing -> ret
///     Just (A.Section _ e m tel ds) -> do
///       …
///       localTC whereEnv $ newSection e m tel $ checkDecls ds
///       withCurrentModule m ret
///     _ -> __IMPOSSIBLE__
/// ```
///
/// It lives here rather than in [`crate::rules::def`] because a `where` block
/// **is a module**, and everything it needs — [`check_telescope`],
/// [`add_section`], [`with_current_module`], [`check_decls`] — is this file's.
/// [`check_section`] *is* upstream's `newSection` (see its own note), so the
/// body is two lines.
///
/// # The de Bruijn point, which is the whole soundness content
///
/// [`add_section`] records `getContextTelescope` — the context *as it stands
/// at the call* — as the where-module's cumulative parameter telescope.  The
/// caller ([`crate::rules::def`]'s `check_clause`) invokes this from inside
/// `checkLeftHandSide`'s continuation and inside `bindAsPatterns`, so the
/// context at that point is the enclosing module's parameters followed by the
/// clause's pattern variables, in exactly the order a body written in the
/// `where` block will index them.  Nothing in this function adjusts an index,
/// and that is deliberate: every past defect of this shape in this port came
/// from code that *did* adjust one.
///
/// A definition inside the block is therefore a definition in a module whose
/// parameters are the pattern variables, and `freeVarsToApply` on a use of it
/// supplies them — which is why a `where`-bound name used from the clause body
/// resolves to the clause's own variables and not to whatever sits at the same
/// index somewhere else.
///
/// # `eCheckingWhere`
///
/// Upstream wraps the section in `localTC (set' eCheckingWhere …)`.  In the
/// type checker that field has exactly two readers, `Rules/Decl.hs:234` and
/// `:741`, and both spell
///
/// ```haskell
/// solveSizeConstraints $ if checkingWhere /= NoWhere_ then DontDefaultToInfty else DefaultToInfty
/// ```
///
/// which [`check_solved`] and [`check_axiom`] port; the section below runs
/// with `checking_where` set.  (The *scope* checker's `eCheckingWhere` is a
/// different thing entirely — `concrete::definitions`' nicifier reads its own
/// copy, and that already runs, before the type checker sees anything.)
///
/// # The erasure arm is not ported, in the over-rejecting direction
///
/// Upstream promotes a `NotErased` where-section to `Erased` when the ambient
/// quantity is `Quantity0`, and `newSection` then enters hard compile-time
/// mode.  [`check_section`] ignores its `Erased` argument for *every* module,
/// not just this one, so the where path inherits the existing gap rather than
/// creating a new one.  Hard compile-time mode only ever *permits* more (it
/// lets erased definitions be used), so not entering it can only reject.
pub fn check_where<R>(
    tc: &mut Tc<'_>,
    wh: &a::WhereDeclarations,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    // `when (not whNamed) $ ensureNoNamedWhereInRefinedContext whmod`.
    //
    // `whereAnywhere` is the port's `anywhere`; upstream's guard fires for a
    // *named* where-module, which is the one that can be `open`ed from
    // outside and therefore the one whose parameters have to be recoverable.
    if !wh.anywhere {
        if let Some(m) = wh.module.as_deref() {
            ensure_no_named_where_in_refined_context(tc, m)?;
        }
    }

    match wh.decls.as_deref() {
        // `Nothing -> ret`.
        None => k(tc),
        // `Just (A.Section _ e m tel ds)`.
        Some(a::Declaration::Section(s)) => {
            // `localTC whereEnv $ newSection e m tel $ checkDecls ds`, with
            // `whereEnv` setting `eCheckingWhere` (read by the two
            // `solveSizeConstraints` calls, `Rules/Decl.hs:235`, `:742`).
            tc.scoped(
                |e| e.flags.set_checking_where(true),
                |tc| check_section(tc, &s.erased, &s.name, &s.telescope, &s.decls, false),
            )?;
            // "We need to check the body in its original erasure status."
            // `withCurrentModule m ret`.
            let m = tc.st.side.intern_module(s.name.clone());
            with_current_module(tc, m, k)
        }
        // `_ -> __IMPOSSIBLE__`; `A.WhereDeclarations::invariant` states it.
        Some(_) => crate::monad::base::impossible(),
    }
}

/// `ensureNoNamedWhereInRefinedContext` (Agda issue #2897).
///
/// ```haskell
/// ensureNoNamedWhereInRefinedContext (Just m) = traceCall (CheckNamedWhere m) $ do
///   args <- map' unArg <$> (moduleParamsToApply =<< currentModule)
///   unless (isWeakening args) $ do
///     names <- map' (argNameToString . fst . unDom) . telToList <$> (lookupSection =<< currentModule)
///     typeError $ NamedWhereModuleInRefinedContext args names
///   where
///     isWeakening [] = True
///     isWeakening (Var i [] : args) = isWk (i - 1) args
///       where isWk i []                = True
///             isWk i (Var j [] : args) = i == j && isWk (i - 1) args
///             isWk _ _ = False
///     isWeakening _ = False
/// ```
///
/// A *named* `where` module can be `open`ed from outside the clause, so its
/// parameters have to be expressible as the enclosing module's.  If the
/// clause's patterns **refined** the context — matched a constructor, so that
/// a module parameter is no longer a plain variable — there is no such
/// expression and upstream refuses.  Letting it through would hand out a
/// module whose parameter substitution does not reconstruct, which is the
/// dangling-reference shape [`module_params_to_apply`] exists to prevent.
///
/// # `NamedWhereModuleInRefinedContext` is spelled as a `GenericError`
///
/// `agda_cli::typecheck::NAMES` vets which `TypeError` constructors are
/// printed with their upstream spelling, and it is another module's table; a
/// constructor it has not vetted rejects at exit 86 instead of exit 42 with
/// the golden's tag.  Since a new constructor would buy nothing until that
/// table gains a line, the message carries upstream's own prose and the
/// constructor request is left in the report.
fn ensure_no_named_where_in_refined_context(
    tc: &mut Tc<'_>,
    m: &a::name::ModuleName,
) -> TCM<()> {
    // `traceCall (CheckNamedWhere m)`: `getRange m`.
    let r = agda_syntax::position::HasRange::range(m);
    crate::error_pretty::opaque_call_ranged(
        tc,
        "CheckNamedWhere",
        crate::monad::base::CallRange::of(r),
        ensure_no_named_where_in_refined_context_,
    )
}

fn ensure_no_named_where_in_refined_context_(tc: &mut Tc<'_>) -> TCM<()> {
    let Some(cur) = tc.env.cold.current_module else {
        return Ok(());
    };
    let args = module_params_to_apply(tc, cur)?;
    // `isWeakening`: the arguments are `var (k-1), var (k-2), …` for some `k`,
    // i.e. consecutive and descending by one, with empty spines.  Summarise
    // each argument as the de Bruijn index of the bare variable it is, or
    // `None` for anything that is not one, and hand the decision to the pure
    // [`is_weakening`] — which is the half that has a test.
    //
    // `Term::Var`'s second field is an opaque `Elims` handle, not a slice, so
    // the emptiness of the spine has to be asked of the arena separately; the
    // `_` in the pattern is not a claim that the spine was checked.
    let idx: Vec<Option<u32>> = args
        .iter()
        .map(|e| match e {
            Elim::Apply(_, v) => match tc.st.terms.view(*v) {
                Term::Var(i, _) if tc.st.terms.spine(*v).is_empty() => Some(i),
                _ => None,
            },
            _ => None,
        })
        .collect();
    if !is_weakening(&idx) {
        return refuse_refined_named_where(tc);
    }
    Ok(())
}

/// The decision half of upstream's `isWeakening`, over a summary of the
/// arguments: `args[k]` is `Some(i)` when the k-th argument is a bare `Var i`
/// with an empty spine, and `None` for anything else.
///
/// ```haskell
/// isWeakening [] = True
/// isWeakening (Var i [] : args) = isWk (i - 1) args
///   where isWk i []                = True
///         isWk i (Var j [] : args) = i == j && isWk (i - 1) args
///         isWk _ _ = False
/// isWeakening _ = False
/// ```
///
/// Split out from [`ensure_no_named_where_in_refined_context`] so that the
/// unit test below can hold it to upstream's.  The guard is reachable from
/// source now that a module parameter can be refined (`rules::def`'s
/// flattened re-check): `scripts/param-refine-oracle`'s `RejRefineNamedWhere`
/// and `test/Fail/Issue2897{,b}` raise it, and `where-record-oracle`'s
/// `AccWhereRefinedParam` passes through it.
///
/// Upstream's `i` is an `Int` and goes to `-1`, where `i == j` is false for
/// every natural `j`; `checked_sub` says the same thing without relying on a
/// `u32` wrap to land somewhere no real index reaches.
fn is_weakening(args: &[Option<u32>]) -> bool {
    // `None` before the first argument — `isWeakening (Var i [] : args)` takes
    // whatever `i` is.  `Some(Some(j))` afterwards: `j` is the only index the
    // next argument may carry.  `Some(None)` is upstream's `isWk (-1)`, a
    // state from which the list may end but no argument is acceptable.
    let mut expect: Option<Option<u32>> = None;
    for a in args {
        let Some(i) = *a else { return false };
        match expect {
            None => {}
            Some(Some(j)) if i == j => {}
            Some(_) => return false,
        }
        expect = Some(i.checked_sub(1));
    }
    true
}

fn refuse_refined_named_where<R>(tc: &mut Tc<'_>) -> TCM<R> {
    crate::rules::type_error(tc, crate::monad::base::TypeError::NamedWhereModuleInRefinedContext)
}

/* -------------------------------------------------------------------------- */
/* checkSectionApplication                                                    */
/* -------------------------------------------------------------------------- */

/// `checkModuleArity`: match the arguments of a module application against the
/// module's parameters, and return the parameters that are left.
///
/// ```haskell
/// check1 (ExtendTel dom btel) arg0@(Arg info' arg) args =
///   case (argInfoHiding info, argInfoHiding info', bareNameOf arg) of
///     (Instance{}, NotHidden, _)        -> check1 tel arg0 args
///     (Instance{}, Hidden, _)           -> check1 tel arg0 args
///     (Instance{}, Instance{}, Nothing) -> check  tel args
///     (Instance{}, Instance{}, Just x)  -> if Just x == my then check tel args
///                                                          else check1 tel arg0 args
///     (Hidden, NotHidden, _)            -> check1 tel arg0 args
///     (Hidden, Instance{}, _)           -> check1 tel arg0 args
///     (Hidden, Hidden, Nothing)         -> check  tel args
///     (Hidden, Hidden, Just x)          -> if Just x == my then check tel args
///                                                          else check1 tel arg0 args
///     (NotHidden, NotHidden, _)         -> check  tel args
///     (NotHidden, Hidden, _)            -> bad
///     (NotHidden, Instance{}, _)        -> bad
/// ```
///
/// > Warning: the returned telescope is *not* the final result, an actual
/// > instantiation of the parameters does not occur.
///
/// It is only a *count*: [`check_section_application`] uses `size tel - size
/// etaTel` to split the section telescope into the part the arguments fill and
/// the part that becomes the new module's own parameters, and asserts that the
/// spine checker agreed with it.  So the whole value of this function is that
/// it raises [`TypeError::ModuleArityMismatch`] where upstream does — the
/// three goldens are `ModuleArityMismatch`, `ModuleArityMismatchEmptyTel` and
/// `InstanceArgumentsModNotParameterised`.
fn check_module_arity(
    tc: &mut Tc<'_>,
    m: crate::monad::base::ModuleId,
    tel: &crate::syntax_internal::Telescope,
    args: &[common::NamedArg<a::Expr>],
) -> TCM<usize> {
    use agda_syntax::common::Hiding;

    let mut i = 0usize; // index into `tel`
    let mut j = 0usize; // index into `args`
    while j < args.len() {
        // `check1 EmptyTel _ _ = bad`.
        let Some(e) = tel.entries.get(i) else {
            return type_error(tc, TypeError::ModuleArityMismatch(m));
        };
        let dom = *tc.st.terms.dom(e.dom);
        let want = tc.st.terms.arg_info(dom.info).hiding;
        let got = args[j].info.hiding;
        let name = common::bare_name_of(&args[j]);
        // `my = bareNameOf dom`.  Upstream's `domName` is the label written in
        // `{lbl = x : A}`, else (`forceName`) the binder's own name; that is
        // [`super::application::dom_label`] over the entry's name, now that
        // [`check_telescope_binders`] stores a written label on the `Dom`
        // (`module Named {B = X : Set}` then `open Named {B = …}`,
        // Succeed/Issue952; the bare binder, `open M {A = Set}`,
        // Succeed/Issue420).
        let my = Some(super::application::dom_label(tc, e.dom, e.name));
        // `Just x == my`: both are the *bare* name of the binder.
        let named_match = match (&name, &my) {
            (Some(x), Some(y)) => *x == *y,
            _ => false,
        };
        let (consume_tel, consume_arg) = match (want, got) {
            (Hiding::Instance(_), Hiding::NotHidden) => (true, false),
            (Hiding::Instance(_), Hiding::Hidden) => (true, false),
            (Hiding::Instance(_), Hiding::Instance(_)) => {
                if name.is_none() || named_match {
                    (true, true)
                } else {
                    (true, false)
                }
            }
            (Hiding::Hidden, Hiding::NotHidden) => (true, false),
            (Hiding::Hidden, Hiding::Instance(_)) => (true, false),
            (Hiding::Hidden, Hiding::Hidden) => {
                if name.is_none() || named_match {
                    (true, true)
                } else {
                    (true, false)
                }
            }
            (Hiding::NotHidden, Hiding::NotHidden) => (true, true),
            (Hiding::NotHidden, Hiding::Hidden)
            | (Hiding::NotHidden, Hiding::Instance(_)) => {
                return type_error(tc, TypeError::ModuleArityMismatch(m));
            }
        };
        if consume_tel {
            i += 1;
        }
        if consume_arg {
            j += 1;
        }
    }
    Ok(tel.len() - i)
}

/// Refuse to apply a **record module** whose section is shorter than the
/// record's own projections need, instead of reporting a rejection that is not
/// the user's fault.
///
/// `Rules/Record.hs`'s `checkRecDef` records the record module's section as
///
/// ```haskell
/// modifyContextInfo (hideOrKeepInstance . maybeErase) $ addRecordVar $ do
///   addSection m
/// ```
///
/// — the *whole* of `Γ ++ recPars ++ (r : R Γ recPars)`, the parameters
/// hidden, because that is what a projection takes.
///
/// # This no longer fires, and that is the point
///
/// It used to, on every `module M' = R …`: [`crate::rules::record`] called
/// `add_section_for` before the record's own parameters were bound and without
/// `addRecordVar`, so the section it stored was `Γ` alone.  That is invisible
/// everywhere else — [`get_module_free_vars`] only ever reads a *prefix* of a
/// section, and the prefix was right — but a module application reads the
/// **whole** telescope, so `open R r` met a telescope with the record value
/// missing from it and [`check_module_arity`] called it a
/// `ModuleArityMismatch`.  A wrong rejection carrying a real error name is
/// worse than an honest exit 86: the scorecard cannot tell it from a correct
/// one, and neither can a reader.
///
/// `rules::record::record_module_telescope` now builds the section upstream's
/// length, so `have >= want` for every record this build defines and the
/// refusal is unreachable.  It stays as the **assertion** that says so: the
/// failure it guards against is silent — `copyDef` applies a projection's type
/// to `argsToUse` arguments, and a section one entry short leaves a `Pi`
/// behind while one entry long consumes a *field's* binder, both of them
/// well-typed definitions of something else — so the cheap check that the two
/// numbers agree is worth keeping at the one place that can still be wrong: a
/// record module reached through `copySec`, whose telescope is computed rather
/// than built here.
///
/// # How a record module is recognised
///
/// Two ways, because neither covers the other:
///
/// 1. `qnameToMName R` — the module the scope checker gives a record it has
///    just checked.  This is the direct case, and it is only reliable because
///    `concrete_to_abstract`'s `check_data_or_rec_sig` now uses `to_mname()`;
///    with the `fresh_qmodule` it used to use, the two would print alike and
///    compare unequal.
/// 2. the module a record's **fields** live in.  A record module produced by
///    *copying* one (`copySec`) has a name unrelated to the copied record's,
///    because `copyScope` renames names and modules independently, so (1)
///    misses it — `test/Succeed/Issue1954b` and `Issue8242` are exactly that.
///    `recFields` survives the copy (`copyDef`'s `Record` arm renames them),
///    so the fields point back at the module they are in.
///
/// The scan in (2) is over the whole signature, and that is affordable because
/// it runs once per module application of a module that (1) did not already
/// settle — a handful of times per file — and never on a hot path.
fn refuse_short_record_section(tc: &mut Tc<'_>, m: &a::name::ModuleName) -> TCM<()> {
    if m.to_list().is_empty() {
        return Ok(());
    }
    let mid = tc.st.side.intern_module(m.clone());
    let have = tc.st.section_size(mid);

    // (1) `qnameToMName R`.
    let qid = tc.st.terms.intern_qname(m.to_qname());
    let direct = tc
        .st
        .def_id(qid)
        .and_then(|d| tc.st.definition(d))
        .and_then(|def| match &def.the_def {
            // `recTel = Γ ++ recPars ++ fields`, so `Γ ++ recPars` is the
            // difference; upstream's section is that plus one for the record
            // value that `addRecordVar` binds.
            Defn::Record(r) => Some(r.tel.len().saturating_sub(r.fields.len()) + 1),
            _ => None,
        });

    // (2) the module a record's fields live in.
    let want = match direct {
        Some(n) => Some(n),
        None => {
            let cands: Vec<(crate::syntax_internal::QNameId, usize)> = tc
                .st
                .record_definitions()
                .filter_map(|def| match &def.the_def {
                    // The cheap test first, the one the loop below decides
                    // on: a record whose first field is not in `m` is never
                    // the answer.  Every record of the run is visited, so
                    // printing each one's name here was a cost that grew
                    // with the run (TypeTopology: ~7% of late modules).
                    Defn::Record(r)
                        if r
                            .fields
                            .first()
                            .is_none_or(|f| tc.st.terms.qname(*f.un_arg()).module_name != *m) =>
                    {
                        None
                    }
                    // Not the record `createGenRecordType` makes for a
                    // generalised telescope (`Generalize.hs:936-943`): it is
                    // added to the *current* module, so its fields live in a
                    // module that is no record module at all (stdlib's
                    // `module TraversableA {F} (App : RawApplicative F)` with
                    // generalised levels), and its `recPars + 1` says nothing
                    // about that module's section.
                    Defn::Record(_)
                        if tc
                            .st
                            .terms
                            .qname(def.name)
                            .name
                            .to_string()
                            .starts_with(crate::generalize::GENERALIZE_RECORD_NAME) =>
                    {
                        None
                    }
                    Defn::Record(r) => r
                        .fields
                        .first()
                        .map(|f| (*f.un_arg(), r.tel.len().saturating_sub(r.fields.len()) + 1)),
                    _ => None,
                })
                .collect();
            // The number the field itself carries, when it is a proper
            // projection: its `projIndex`, whose `projLams` are by
            // construction the section of the module it was added in, record
            // value included.  The record's own `recPars + 1` is the same
            // number for a record and its record module, but *not* once
            // `closeConstructors` has copied a record because one of its
            // projections was copied (#8037): `Succeed/Issue8242b` copies a
            // projection that `copyDef`'s `isVar0` disjunct keeps proper, and
            // the record copy that comes with it is abstracted over a context
            // that has the copied module's record value in it, so its
            // `recPars + 1` overshoots the section of the module its field
            // lives in by one.
            let mut found = None;
            for (f, n) in cands {
                let fm = tc.st.terms.qname(f).module_name.clone();
                if tc.st.side.intern_module(fm) == mid {
                    // `None`: no visible definition; `Some(None)`: a function
                    // that is not a proper projection.
                    let proj_index = tc
                        .st
                        .def_id(f)
                        .and_then(|d| tc.st.definition(d))
                        .and_then(|d| match &d.the_def {
                            Defn::Function(fd) => Some(
                                fd.projection
                                    .as_deref()
                                    .filter(|p| p.orig.is_some())
                                    .map(|p| p.index as usize),
                            ),
                            _ => None,
                        });
                    if std::env::var_os("RAGDA_SECTION_DEBUG").is_some() { eprintln!("SECTIONDEBUG field {} n={n} proj_index={proj_index:?}", tc.st.terms.qname(f)); }
                    // A field that is a plain function here is a copy whose
                    // record value was *applied*: `copyDef` keeps a
                    // projection proper only while the record argument is
                    // still a variable (`isVar0`), so `module Equiv {A B} =
                    // IsEquivalence (equiv {A} {B})` (agda-categories'
                    // `Category.Equiv`) turns `refl` into an ordinary
                    // function.  Such a module is no record module: its
                    // section is the application's own telescope, built by
                    // `checkSectionApplication`, and the copied record's
                    // `recPars + 1` says nothing about it.
                    found = match proj_index {
                        Some(None) => None,
                        Some(Some(i)) => Some(i),
                        None => Some(n),
                    };
                    break;
                }
            }
            found
        }
    };

    if want.is_some_and(|n| have < n) {
        if std::env::var_os("RAGDA_SECTION_DEBUG").is_some() {
            eprintln!("SECTIONDEBUG short record section: {m} have={have} want={want:?} direct={direct:?}");
        }
        return Err(TCErr::NotImplemented(
            "module application at a record module (Rules/Record.hs's checkRecDef \
             records the record module's section inside `addRecordVar`, and this \
             port records only the enclosing module's parameters)",
        ));
    }
    Ok(())
}

/// `checkSectionApplication`: `module M' = M args`, and `open import M args`.
///
/// ```haskell
/// checkSectionApplication' i er m1 (A.SectionApp ptel m2 args) copyInfo = do
///   checkTelescope ModTelNotData ptel $ \ ptel -> do
///     tel <- lookupSection m2
///     vs  <- moduleParamsToApply m2
///     let tel' = apply tel vs
///     etaTel <- checkModuleArity m2 tel' args
///     let tel'' = telFromList $ take (size tel' - size etaTel) $ telToList tel'
///     ts <- checkArguments_ CmpEq DontExpandLast hd args tel' >>= \case
///             (ts', etaTel') | size etaTel == size etaTel', Just ts <- allApplyElims ts' -> return ts
///             _ -> __IMPOSSIBLE__
///     let aTel = tel' `apply` ts
///     ctxTel <- getContextTelescope
///     addSection' m1 $ ctxTel `abstract` aTel
///     args <- instantiateFull $ vs ++ ts
///     let n = size aTel
///     etaArgs <- inTopContext $ addContext aTel getContextArgs
///     addContext (KeepNames aTel) $
///       applySection m1 (ptel `abstract` aTel) m2 (raise n args ++ etaArgs) copyInfo
/// ```
///
/// # Why the module is *eta-expanded*, and why that is not optional
///
/// `module M' = M a` need not saturate `M`.  What is copied is not "the
/// definitions of `M` with `a` substituted" but "the definitions of `M` with
/// `a` substituted **and the remaining parameters re-abstracted**": `aTel` is
/// what is left of `M`'s telescope after `args`, the new section is `ctxTel ++
/// aTel`, and every copied definition is applied to `aTel`'s own variables
/// (`etaArgs`) on top of the arguments. Without the `etaArgs`, `M'.f` would be
/// a definition of `M.f a` with `aTel` quantified but never passed, i.e. a
/// term with `|aTel|` dangling de Bruijn indices — the same wrong accept
/// [`check_section`] describes, reached from the other side.
///
/// # What this refuses, and why each refusal is a refusal
///
/// * ~~`A.RecordModuleInstance` (`module M = R {{...}}`) — it needs the
///   `instFinal` rewrite of the record's telescope *and* instance search to
///   find the record value, and instance search is not ported.~~  Both halves
///   of that are now false: instance search *is* ported
///   ([`crate::instance_arguments`]), and upstream's rule does not call it in
///   any case — see [`check_record_module_instance`], which is where this arm
///   now goes.  It is reachable from source because
///   `concrete_to_abstract::check_module_macro_` builds
///   `A.RecordModuleInstance m1` as `checkModuleApplication` does
///   (`ConcreteToAbstract.hs:260`) rather than collapsing the concrete form
///   into an unsaturated `SectionApp`.
/// * ~~A **record module** whose section this port stores short.~~  It stores
///   it at upstream's length now (`rules::record::record_module_telescope`),
///   so a record module applies like any other; [`refuse_short_record_section`]
///   stays as the assertion that the length is right rather than as a refusal
///   that fires.
/// * A copied name this build never defined ([`crate::monad::signature`]'s
///   `copy_def`): the original's declaration was refused by some other rule,
///   and a copy of nothing is a name with no definition.
/// * `checkImportDirective`'s `open public in hard compile-time mode` check:
///   this build has no hard compile-time mode, so the guard has nothing to
///   test; `Erased` on the application is accepted and recorded, not acted on.
///
/// # Not reached at all: `open import M args`
///
/// Upstream's `ConcreteToAbstract` desugars `open import M es` into `import M
/// as fresh` followed by `checkModuleMacro … (C.SectionApp … fresh es)`
/// (`ConcreteToAbstract.hs:2096`);
/// `concrete_to_abstract::scope_check_import` drops `es` on the floor instead,
/// so no `A.Apply` is ever produced for it.  That is a *scope-checker* gap.
///
/// **This paragraph used to end "…and it is left open: of the 306
/// `test/{Succeed,Fail}` files whose `open import` is followed by something,
/// every one is a `using`/`hiding`/`renaming`/`public`/`as` directive rather
/// than a module argument."  That is false.**  Bucketing the token that
/// follows the module name, over every `.agda`/`.lagda*` in both corpora and
/// discarding the directive keywords, a `--` comment and a second statement
/// on the same line, leaves **22 module arguments in 20 files**: `Set` most
/// of them, plus `A`, `something`, `tt`, `T`, `Set1`, `(Set → Set)`, `Param`,
/// `{b = true}` and `_<=_`.  `Succeed/Issue481` has three on its own;
/// `Succeed/Issue1530`, `Succeed/Issue5583`, `Fail/Issue481a` and
/// `Fail/AmbiguousNameFromImportParameterized` are four more.
///
/// The gap is nonetheless closed, just not here and not in the scope checker:
/// `agda-cli`'s `pipeline::certifiable` `D::Import` row refuses
/// `ImportAs::RawOpenArgs(args)` whenever `args` is non-empty, so a module
/// containing one cannot be certified and the run cannot reach exit 0.
/// Measured over all 20: none exits 0; `Fail/Issue481NonExistentModule` is
/// exit 42 with `[FileNotFound]`, which is its golden, because the import
/// fails to resolve before the arguments are ever looked at.  What is missing
/// is upstream's *desugaring*, not a guard.
pub(crate) fn check_section_application(
    tc: &mut Tc<'_>,
    erased: &Erased,
    m1: &a::name::ModuleName,
    app: &a::ModuleApplication,
    copy_info: &a::ScopeCopyInfo,
) -> TCM<()> {
    let sa = match app {
        a::ModuleApplication::SectionApp(sa) => sa,
        a::ModuleApplication::RecordModuleInstance(x) => {
            return check_record_module_instance(tc, erased, m1, x, copy_info);
        }
    };
    let m2 = tc.st.side.intern_module(sa.module.clone());
    // Upstream's `lookupSection` answers `EmptyTel` for an unknown module, but
    // every module upstream applies has a section: `checkSection` adds one for
    // the top-level module and for each nested one.  Here an applied module
    // with no section at all is one whose checking this port gave up on (an
    // imported module refused part-way: `test/Succeed/Issue964` imports
    // `Common.Issue964.UnsolvedMetas`, which is refused on its own).  Reading
    // that hole as `EmptyTel` made the application a ModuleArityMismatch,
    // which is not the program's fault.
    //
    // This holds with or without arguments.  A parameterless imported module
    // used to have no section either (`agda_cli::typecheck::seed_decls`
    // descended into it without `addSection`), which is why
    // `module Helpers = HCompU.Helpers` in `Agda.Builtin.Cubical.Equiv` read
    // EmptyTel; that walk now records the section.  So an absent section
    // means a refused module only, and reading it as EmptyTel would give the
    // copy a wrong (empty) telescope even with no arguments.
    if !tc.st.has_section(m2) {
        return Err(TCErr::NotImplemented(
            "a module application whose module has no section in this port's \
             signature (its checking was refused)",
        ));
    }
    let ptel_is_empty = sa.telescope.is_empty();
    refuse_short_record_section(tc, &sa.module)?;

    check_telescope(tc, &sa.telescope, |tc| {
        // `tel' = lookupSection m2 `apply` moduleParamsToApply m2`.
        let tel = tc.st.lookup_section(m2);
        let vs = module_params_to_apply(tc, m2)?;
        let mut vterms = Vec::with_capacity(vs.len());
        for e in &vs {
            let Some(v) = e.is_apply() else {
                return crate::monad::base::impossible();
            };
            vterms.push(v);
        }
        if vterms.len() > tel.len() {
            return crate::monad::base::impossible();
        }
        let tel1 = crate::telescope::tele_apply_tele(
            &mut tc.st.terms,
            Tier::Scratch,
            &tel,
            &vterms,
        );

        let args: Vec<common::NamedArg<a::Expr>> = sa.args.to_vec();
        let eta_len = check_module_arity(tc, m2, &tel1, &args)?;

        // `checkArguments_ CmpEq DontExpandLast hd args tel'`, transcribed:
        // upstream builds `telePi tel' __DUMMY_TYPE__`, runs the ordinary
        // spine checker and reads the remaining telescope back off the result
        // type.  `Set₀` stands in for the dummy — it is certainly not a `Pi`,
        // so `telView'` stops exactly where the telescope ends.
        let dummy = {
            use crate::syntax_internal::Univ;
            let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
            let s0 = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
            let l1 = tc.st.terms.closed_level(Tier::Scratch, 1);
            let s1 = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l1);
            let term = tc.st.terms.sort_term(Tier::Scratch, s0);
            Type { sort: s1, term }
        };
        let fun_ty =
            crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel1, dummy);
        // The head is faked, exactly as upstream's "we fake a head A.Expr for
        // the application" (2024-12-06): it is only used in diagnostics.
        let hd = a::Expr::def(sa.module.to_qname());
        let arefs: Vec<&common::NamedArg<a::Expr>> = args.iter().collect();
        // `k = locallyTCState stInstanceHack (const True) . noConstraints`
        // (`Rules/Decl.hs:1073`, issue #7799): section applications are
        // checked with the instance hack on, as declaration right-hand sides
        // end.
        //
        // The `noConstraints` half was missing (it had been read as
        // `noHeadConstraints`, which is [`refuse_head_constraints`] below):
        // a module argument that leaves a blocking constraint behind is an
        // error here, not something the end of the declaration may still
        // solve.  So was `checkArguments_`'s `postponeInstanceConstraints`
        // (`Rules/Application.hs:938`).
        let checked = crate::instance_arguments::with_instance_hack(tc, |tc| {
            crate::constraints::no_constraints(tc, |tc| {
                crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
                    crate::rules::application::check_arguments_e(
                        tc,
                        crate::rules::ExpandHidden::DontExpandLast,
                        &hd,
                        &arefs,
                        fun_ty,
                        None,
                    )
                })
            })
        });
        let st = match checked? {
            Ok(st) => st,
            // Upstream's `Left _ -> __IMPOSSIBLE__`: "type cannot be blocked
            // as it is generated by telePi".
            Err(_) => return crate::monad::base::impossible(),
        };
        crate::rules::application::refuse_head_constraints(&st)?;
        let (rem, _) = crate::telescope::tele_view(&mut tc.st.terms, st.fun_type);
        // `size etaTel == size etaTel'`, upstream's own assertion that the
        // arity check and the spine checker agree.  They can only disagree if
        // one of them is wrong, and a disagreement here means the copy below
        // would be built with the wrong number of arguments.
        if rem.len() != eta_len {
            return crate::monad::base::impossible();
        }
        let mut ts: Vec<TermId> = Vec::with_capacity(st.elims.len());
        let mut targs: crate::monad::signature::Args =
            Vec::with_capacity(vterms.len() + st.elims.len());
        for (i, v) in vs.iter().filter_map(|e| match e {
            Elim::Apply(i, v) => Some((*i, *v)),
            _ => None,
        }) {
            targs.push((i, v));
        }
        for e in &st.elims {
            let Elim::Apply(i, v) = *e else {
                // `allApplyElims` failing is upstream's `__IMPOSSIBLE__`.
                return crate::monad::base::impossible();
            };
            ts.push(v);
            targs.push((i, v));
        }
        if targs.len() != vterms.len() + ts.len() {
            return crate::monad::base::impossible();
        }

        // `aTel = tel' `apply` ts`.
        if ts.len() > tel1.len() {
            return crate::monad::base::impossible();
        }
        let a_tel =
            crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel1, &ts);

        // `addSection' m1 $ ctxTel `abstract` aTel`, *before* `aTel` is
        // entered: the checkpoint a section records must be the one the
        // telescope's own context has, and `ctxTel ++ aTel` is expressed in
        // `ctxTel`.
        let ctx_tel = tc.context_telescope();
        let mut sec = ctx_tel;
        sec.entries.extend(a_tel.entries.iter().copied());
        crate::monad::signature::add_section(tc, m1, sec)?;

        // `args <- instantiateFull $ vs ++ ts` (`Rules/Decl.hs:1100`), with
        // the `etaOnce` every `instantiateFull'` on a term ends in
        // (`Reduce.hs:1629`).  The eta half is not cosmetic.  An argument
        // checked against a type of hidden Pis is elaborated eta-expanded
        // (`UF.TruncatedTypes fe`, `fe : {𝓤 𝓥 : Universe} → funext 𝓤 𝓥`,
        // becomes `λ {𝓤} {𝓥} {X} {A} → fe {_} {_} {_} {_}`), and that term is
        // what every copied definition is applied to.  Stored clauses are
        // contracted (`Rules/Def.hs:355`), so a copy's unfolding and a fresh
        // elaboration of the same expression then differed at each such
        // argument: syntactic equality failed all the way down, and
        // conversion compared the two trees in full (TypeTopology
        // `UF.Truncations`: 2 M scratch nodes became over a billion).
        for (_, v) in targs.iter_mut() {
            *v = crate::meta_vars::instantiate_full::instantiate_full_eta(tc, *v)?;
        }

        // `raise n args ++ etaArgs`, with `n = size aTel`.
        let n = a_tel.len() as u32;
        let mut full: crate::monad::signature::Args = Vec::with_capacity(targs.len() + n as usize);
        for (i, v) in &targs {
            let v = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, *v);
            full.push((*i, v));
        }
        for e in crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &a_tel) {
            let Elim::Apply(i, v) = e else {
                return crate::monad::base::impossible();
            };
            full.push((i, v));
        }

        // `addContext (KeepNames aTel) $ applySection …`.
        tc.add_context_tele(&a_tel, |tc| {
            crate::monad::signature::apply_section(
                tc,
                m1,
                ptel_is_empty,
                &sa.module,
                &full,
                copy_info,
            )
        })
    })
}

/// `checkSectionApplication'` at `A.RecordModuleInstance`: `module M = R {{…}}`,
/// and the `open R {{…}}` the parser desugars into one.
///
/// ```haskell
/// checkSectionApplication' _ Erased{} _ A.RecordModuleInstance{} _ = __IMPOSSIBLE__
/// checkSectionApplication' i NotErased{} m1 (A.RecordModuleInstance x) copyInfo = do
///   tel' <- lookupSection x
///   vs   <- moduleParamsToApply x
///   let tel  = tel' `apply` vs
///       args = teleArgs tel
///       telInst = instFinal tel
///   when (tel == EmptyTel) $ typeError $ ModuleArityMismatch x EmptyTel (Right vs)
///   addContext telInst $ do
///     vs <- moduleParamsToApply x
///     addSection m1
///     applySection m1 telInst x (vs ++! args) copyInfo
/// ```
///
/// # This is not instance search, and that is the whole point
///
/// The refusal this replaces said "needs `TypeChecking/InstanceArguments.hs`".
/// That was true when it was written and is not true of *this* rule: upstream
/// runs no instance search here at all.  What it does is entirely a telescope
/// manipulation — take the record module's section, turn its **last** entry
/// (the record value `r : R Γ`, which `rules::record::record_module_telescope`
/// puts there) from hidden into an *instance* binder, make the new module's
/// section that telescope, and copy every definition applied to the telescope's
/// own variables.  The search happens later and elsewhere: `M.f` is then a
/// definition with an instance parameter, so each *use* of it creates an
/// instance metavariable that [`crate::instance_arguments::find_instance`]
/// solves against whatever `instance` is in scope.  That machinery *is* ported
/// (`crates/agda-tc/src/instance_arguments.rs`), which is what makes this arm
/// implementable now.
///
/// # `instFinal` renames the last parameter, and the rename is load-bearing
///
/// Upstream (#3463) also writes `Just (WithOrigin Inserted (unranged "r"))`
/// into the domain's `domName`, so the instance argument can be supplied *by
/// name*: `f {{r = x}}`.  Dropping the rename would be an over-rejection
/// rather than a wrong accept — a named argument that upstream accepts would
/// stop resolving — but it is still a dropped directive of exactly the kind
/// this file has twice been wrong about, so it is carried.
///
/// # What is still refused
///
/// [`refuse_short_record_section`] runs here as it does on the `SectionApp`
/// path: the whole rule reads `lookupSection x` as if it were
/// `Γ ++ recPars ++ (r : R …)`, and applying a *short* section would make the
/// last entry something other than the record value and quietly turn the wrong
/// binder into the instance one.
fn check_record_module_instance(
    tc: &mut Tc<'_>,
    erased: &Erased,
    m1: &a::name::ModuleName,
    x: &a::name::ModuleName,
    copy_info: &a::ScopeCopyInfo,
) -> TCM<()> {
    // `checkSectionApplication' _ Erased{} _ A.RecordModuleInstance{} _ =
    // __IMPOSSIBLE__`: the concrete syntax has no way to write `@0 module M =
    // R {{…}}`, so an `Erased` here is this port's bug, not the program's.
    if erased.is_erased() {
        return crate::monad::base::impossible();
    }
    let x_id = tc.st.side.intern_module(x.clone());

    // `tel = lookupSection x `apply` moduleParamsToApply x`.
    let tel0 = tc.st.lookup_section(x_id);
    let vs = module_params_to_apply(tc, x_id)?;
    let mut vterms = Vec::with_capacity(vs.len());
    for e in &vs {
        let Some(v) = e.is_apply() else {
            return crate::monad::base::impossible();
        };
        vterms.push(v);
    }
    if vterms.len() > tel0.len() {
        return crate::monad::base::impossible();
    }
    let tel =
        crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel0, &vterms);

    // `when (tel == EmptyTel) $ typeError $ ModuleArityMismatch x EmptyTel
    // (Right vs)` — `module M = R {{…}}` where `R` is not a record module at
    // all, or one with no parameters.  Golden:
    // `InstanceArgumentsModNotParameterised`.
    if tel.is_empty() {
        return type_error(tc, TypeError::ModuleArityMismatch(x_id));
    }
    // [`refuse_short_record_section`] runs *after* the emptiness test, not
    // before it, and the ordering was measured rather than guessed.  A
    // saturated copy of a record module — `module C = B b; open C {{…}}`,
    // which is `test/Fail/InstanceArgumentsModNotParameterised` — has an empty
    // section and a record's fields inside it, so the assertion sees
    // `have = 0 < want = 1` and fires.  Upstream's answer there is
    // `[ModuleArityMismatch]`, and it is the golden; putting the assertion
    // first replaced a correct rejection with an exit 86 that no scorecard can
    // tell from a real gap.  On a *non*-empty section the assertion still has
    // something to say, which is where the copy it guards is actually built.
    refuse_short_record_section(tc, x)?;

    // `args = teleArgs tel`: read *outside* the `addContext` below in upstream
    // too.  These are de Bruijn indices `|tel|-1 … 0`, which name exactly the
    // binders `addContext telInst` is about to push, so they are correct
    // inside it and meaningless outside — which is why nothing raises them.
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let tel_inst = inst_final(tc, &tel)?;

    tc.add_context_tele(&tel_inst, |tc| {
        // `vs <- moduleParamsToApply x` a second time: the context is one
        // telescope longer than it was above, so the earlier `vs` has the
        // wrong indices.  Reusing it is the dangling-index wrong accept
        // `check_section` warns about.
        let vs = module_params_to_apply(tc, x_id)?;
        let mut full: crate::monad::signature::Args = Vec::with_capacity(vs.len() + args.len());
        for e in vs.iter().chain(args.iter()) {
            let Elim::Apply(i, v) = *e else {
                return crate::monad::base::impossible();
            };
            full.push((i, v));
        }
        let m1_id = tc.st.side.intern_module(m1.clone());
        add_section(tc, m1_id)?;
        // `applySection m1 telInst x (vs ++! args) copyInfo`.  `ptel` is
        // `telInst`, which the `is_empty` check above has already ruled out as
        // empty, so `addDisplayForms` would not run upstream either.
        crate::monad::signature::apply_section(tc, m1, false, x, &full, copy_info)
    })
}

/// `instFinal`: turn a telescope's **last** entry into an instance binder named
/// `r`.
///
/// ```haskell
/// instFinal (ExtendTel dom (Abs n EmptyTel)) = ExtendTel do' (Abs n EmptyTel)
///   where do' = makeInstance (dom & dName .~ Just (WithOrigin Inserted $ unranged "r"))
/// instFinal (ExtendTel arg (Abs n tel)) = ExtendTel arg (Abs n (instFinal tel))
/// instFinal EmptyTel = __IMPOSSIBLE__
/// ```
///
/// Upstream's recursion walks to the end of a cons list; here the telescope is
/// a `Vec`, so it is one index.
fn inst_final(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
) -> TCM<crate::syntax_internal::Telescope> {
    use agda_syntax::common::{Hiding, Overlappable};
    let mut out = tel.clone();
    let Some(last) = out.entries.last_mut() else {
        // `instFinal EmptyTel = __IMPOSSIBLE__`; the caller has checked.
        return crate::monad::base::impossible();
    };
    let old = last.dom;
    let dom = *tc.st.terms.dom(old);
    // `makeInstance = setHiding (Instance NoOverlap)`.
    let mut info = tc.st.terms.arg_info(dom.info).clone();
    info.hiding = Hiding::Instance(Overlappable::NoOverlap);
    let info = tc.st.terms.intern_arg_info(info);
    // `dName .~ Just (WithOrigin Inserted $ unranged "r")`.
    let name = tc.st.terms.intern_named_name(Some(common::WithOrigin::new(
        common::Origin::Inserted,
        common::Ranged::new(agda_syntax::position::Range::None, agda_utils::intern("r")),
    )));
    let new = tc.st.terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info,
            name,
            ..dom
        },
    );
    // `Dom`'s `@rewrite` annotation lives in a side table keyed by `DomId`
    // (`Terms::dom_rew`), so rebuilding the `Dom` would drop it.  Upstream
    // changes only the hiding and the name, so it is carried across verbatim
    // — no substitution has happened, so the equation's terms are still
    // correct and the directed rule is still valid.
    if let Some(rew) = tc.st.terms.dom_rew(old) {
        let rew = rew.clone();
        tc.st.terms.set_dom_rew(new, rew);
    }
    if let Some(e) = out.entries.last_mut() {
        e.dom = new;
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* sigSections: addSection, moduleParamsToApply, freeVarsToApply              */
/* -------------------------------------------------------------------------- */

/// `checkTelescope`: bring a module telescope's binders into the context and
/// run `k` under them.
///
/// ```haskell
/// checkTelescope' lamOrPi []        ret = ret EmptyTel
/// checkTelescope' lamOrPi (b : tel) ret =
///     checkTypedBindings lamOrPi b  $ \tel1 ->
///     checkTelescope'    lamOrPi tel $ \tel2 ->
///     ret $ abstract tel1 tel2
/// ```
///
/// The telescope itself is not returned: every caller here reads it back off
/// the context with `getContextTelescope`, which is what `addSection` does.
///
/// The recursion mirrors [`crate::rules::term::check_pi_telescope`]'s, on the
/// same data and to the same depth — the number of *binders in one module
/// header*, which is bounded by the source line and not by anything a term can
/// grow to.  Making it iterative would mean reimplementing
/// [`crate::rules::add_context_var`]'s scoping by hand.
pub(crate) fn check_telescope<R>(
    tc: &mut Tc<'_>,
    tel: &[a::TypedBinding],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    check_telescope_(tc, tel, false, k)
}

/// [`check_telescope`] for a `module M tel where` section's own telescope.
///
/// The scope checker's `splitModuleTelescope`/`checkWrappedModules`
/// (`ConcreteToAbstract.hs:1324-1366`, ported in
/// `agda_syntax::translation::concrete_to_abstract::scope_check_nice_module`)
/// starts a new wrapper module before every `let` holding a module macro or
/// an `open`, so in a *nested* module such a `let` is always the first
/// binding of a section telescope: the module it creates is a child of the
/// module the telescope is checked in, whose parameters are exactly the
/// context.
///
/// The **top-level** module gets no wrappers: `topLevel` calls
/// `scopeCheckModule` directly (`ConcreteToAbstract.hs:1567`), so there the
/// `let` sits in the middle of the telescope, with the binders before it in
/// the context and no section for them yet.  `checkLetBinding'`'s `A.LetApply`
/// arm (`Rules/Term.hs:2086`) is written for exactly that: the binders the
/// current module's section does not account for (`new = n - fv`) "go with
/// the new module", i.e. the copies are abstracted over them, and
/// `withAnonymousModule x new` re-applies them for the rest of the telescope
/// and the module body.  It is the code path of a `let open M t` in a term.
/// So a module macro is checked wherever it stands in a section telescope
/// (stdlib `Relation.Binary.Reflection`'s
/// `(Sem : Setoid a s) (open Setoid Sem using (Carrier; _≈_))`).  The
/// telescope of a parameterised module application ([`check_telescope`],
/// `module M tel = N args`) is not a section telescope and stays refused.
pub(crate) fn check_section_telescope<R>(
    tc: &mut Tc<'_>,
    tel: &[a::TypedBinding],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    check_telescope_(tc, tel, true, k)
}

/// The workhorse of [`check_telescope`]: `let_apply_ok` says whether a
/// `let` holding a module application may stand in `tel`.
fn check_telescope_<R>(
    tc: &mut Tc<'_>,
    tel: &[a::TypedBinding],
    let_apply_ok: bool,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some((b, rest)) = tel.split_first() else {
        return k(tc);
    };
    match b {
        // `checkTypedBindings` on a `TLet` is `checkLetBindings`.
        a::TypedBinding::TLet(l) => {
            // A `let module M = …` (or `let open M args`) in a *module*
            // telescope.  Upstream's scope checker wraps the module in one
            // anonymous module per such `let` (`ConcreteToAbstract.hs`'s
            // `splitModuleTelescope`/`checkWrappedModules`, issues #1299 and
            // #7440), so that the created module lives in a wrapper whose
            // parameters are exactly the binders before it.  The scope
            // checker here does not build the wrappers, so the created module
            // sits under the module being declared, and a later application
            // of that module copies its names with `argsToUse` read off the
            // wrong common parent: measured, `Succeed/Issue7440`'s
            // `module B = A γ δ` gave `B.s₁` one parameter too many.  A copy
            // with the wrong parameter count is a well-formed definition of
            // something else, so this is refused rather than checked.
            //
            // The scope checker now builds those wrappers, so a module macro
            // in a section telescope ([`check_section_telescope`]) is the
            // upstream shape and is checked: at the head of a nested module's
            // telescope, and anywhere in the top-level module's, which gets
            // no wrappers.  In any other telescope it is refused.
            if !let_apply_ok
                && l
                    .bindings
                    .iter()
                    .any(|b| matches!(b, a::LetBinding::LetApply(_)))
            {
                return Err(TCErr::NotImplemented(
                    "a module macro in a module telescope (the scope checker's \
                     wrapper modules, ConcreteToAbstract.hs splitModuleTelescope, \
                     issue #7440)",
                ));
            }
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            crate::rules::term::check_let_bindings(tc, &bs, |tc| {
                check_telescope_(tc, rest, let_apply_ok, k)
            })
        }
        a::TypedBinding::TBind(tb) => {
            // `tac <- traverse (checkTacticAttribute lamOrPi) $
            // theTacticAttribute $ tbTacticAttr tac` (`Rules/Term.hs:391`),
            // before the domain, in the context outside the binding.  A
            // module telescope is `LamNotPi ModTelNotData`
            // (`checkTelescope`), where the tactic is checked and kept: the
            // section's parameter carries `domTactic`, and so does the `Pi`
            // every definition of the module is abstracted over.
            let tac = match tb.info.tactic.the_tactic_attribute() {
                None => None,
                Some(r) => Some(crate::rules::term::check_tactic_attribute(tc, &r.thing)?),
            };
            let names: Vec<common::NamedArg<a::Binder>> = tb.names.clone().into_vec();
            // `(rew, t) <- checkDomain lamOrPi (Just x) xps e`: the domain is
            // checked once for the whole binding, and every name gets that
            // one type (as [`crate::rules::term`]'s `check_pi_binders`).
            // Checking it per name gave `(X Y : _)` two type metas, and showed
            // as a second `IsType_` call at the `Interactive` highlighting
            // level (`test/interaction/Issue734a`).
            let Some(x) = names.first() else {
                return check_telescope_binders(tc, &names, &names, None, tac, rest, let_apply_ok, k);
            };
            for y in &names[1..] {
                crate::rules::modality::check_arg_irrelevance_allowed(tc, &y.info)?;
            }
            let a = crate::rules::term::check_domain_lam(tc, &x.info, &tb.ty)?;
            check_telescope_binders(tc, &names, &names, Some(a), tac, rest, let_apply_ok, k)
        }
    }
}

/// The per-name half of [`check_telescope`]'s `TBind` arm.
///
/// `group` is the whole binding (`xps`).  Once every name of it is in the
/// context, its pattern binders are bound as `let`s of their variables
/// before the rest of the telescope is checked:
///
/// ```haskell
/// addContext (xs', t) $ addTypedPatterns xps (ret tel)
/// ```
///
/// (`Rules/Term.hs`, `checkTypedBindings`, which `checkTelescope` runs for a
/// module header exactly as for a Pi; see
/// [`crate::rules::term::check_pi_telescope`]).  So
/// `module _ ((G , str) : AbGroup ℓ) where` has one parameter, `x : AbGroup ℓ`,
/// and `G`, `str` are `let`s of it for the rest of the header and the
/// module body (ccl `Cubical.Algebra.AbGroup.Base`).
fn check_telescope_binders<R>(
    tc: &mut Tc<'_>,
    group: &[common::NamedArg<a::Binder>],
    names: &[common::NamedArg<a::Binder>],
    a: Option<Type>,
    tac: Option<crate::syntax_internal::TermId>,
    rest: &[a::TypedBinding],
    let_apply_ok: bool,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let (Some((x, more)), Some(a)) = (names.split_first(), a) else {
        let xps: Vec<&common::NamedArg<a::Binder>> = group.iter().collect();
        return crate::rules::term::add_typed_patterns(tc, &xps, |tc| {
            check_telescope_(tc, rest, let_apply_ok, k)
        });
    };
    // `a` is the group's one domain, checked by the caller and raised past
    // the names already bound (the raising `namedBindsToTel1` performs).
    // `checkTelescope o = checkTelescope' (LamNotPi o)` (`Rules/Term.hs:282`),
    // and `checkDomain`'s `modEnv (LamNotPi _) = workOnTypes` (`:375`): the
    // binder types of a module, data or record telescope are checked as
    // types.  That is what keeps `unfoldInlined` off them ("Don't inline in
    // types", `Rules/Application.hs`): a copy made by a module application is
    // `funInline`, so without it `ty A` in `module _ (φ : F (ty A))` was
    // elaborated to the original `P.ty pars A`, while the same `ty` in a type
    // signature stayed the copy; `--lossy-unification`'s first-order shortcut
    // (`(Def f es, Def f' es') | f == f'`) then no longer saw one head, and
    // `ty ?X = ty A` was solved by reduction, leaving the second component
    // of `?X` open (grammars `Theory.Instances.Monoid.Combinator.Core`).
    // `namedBindsToTel1` builds each entry with `domFromNamedArgName`, so a
    // label written in a module header, `module M {B = X : Set}`, reaches the
    // `Dom` and a named argument `M.f {B = …}` finds it (Succeed/Issue952),
    // exactly as in [`crate::rules::term`]'s Pi telescopes.
    let d = crate::rules::term::mk_dom_named(tc, &x.info, Some(&crate::rules::term::forced_dom_name(x)), a);
    // The section's telescope is read back off the *context*
    // (`addSection`'s `getContextTelescope`), and the context entries are
    //
    // ```haskell
    // xs' = setTacRew tac rew . domNameFromNamedArgName . modMod lamOrPi experimental <$> xs
    // addContext (xs', t) $ addTypedPatterns xps (ret tel)
    // ```
    //
    // (`Rules/Term.hs:420-428`): every name of the group gets the tactic as
    // checked *outside* the group.  Only the returned `tel` has it raised
    // (`setTacRewTel (raise 1 tac)`), which a `Pi` uses and a module header
    // does not.  So in `module G (m : Nat) {@(tactic t m) a b : Nat}` the
    // tactic of `b` reads `a` where it says `m`, and agda 2.9.0 computes
    // with that (`tactic-oracle`'s `AccTacticModuleGroupUnraised`).
    let d = match tac {
        None => d,
        Some(t) => {
            let dm = crate::syntax_internal::Dom { tactic: Some(t), ..*tc.st.terms.dom(d) };
            tc.st.terms.alloc_dom(crate::syntax_internal::Tier::Scratch, dm)
        }
    };
    let n = x.thing.thing.name.un_bind();
    let s = agda_utils::intern(&n.to_arg_name());
    crate::rules::add_context_var(
        tc,
        Some(n.id),
        crate::monad::context::CxEntry { name: s, dom: d },
        |tc| {
            // The domain is raised past the name just bound; the tactic is not
            // (see above).
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            let a1 = crate::substitute::apply_subst_type(
                &mut tc.st.terms,
                crate::syntax_internal::Tier::Scratch,
                rho,
                a,
            );
            check_telescope_binders(tc, group, more, Some(a1), tac, rest, let_apply_ok, k)
        },
    )
}

/// `withCurrentModule`.
pub fn with_current_module<R>(
    tc: &mut Tc<'_>,
    m: crate::monad::base::ModuleId,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            cold.current_module = Some(m);
        },
        k,
    )
}

/// `addSection m`: record the *current context* as `m`'s cumulative parameter
/// telescope.
///
/// ```haskell
/// addSection m = do tel <- getContextTelescope; addSection' m tel
/// ```
///
/// The telescope is promoted to the persistent tier first: a section is read
/// at every use of every name in the module, long after the declaration that
/// created it.
///
/// Upstream's "overwriting existing section" case is `__IMPOSSIBLE__`;
/// [`crate::monad::state::TCState::add_section`] hands it back as an error and
/// it becomes [`crate::monad::base::impossible`] here, which is the same
/// verdict with a stack trace instead of a panic.
pub fn add_section_for(tc: &mut Tc<'_>, m: a::name::ModuleName) -> TCM<()> {
    let m = tc.st.side.intern_module(m);
    add_section(tc, m)
}

/// `addSection m` for an interned module (see [`add_section_for`]).
pub(crate) fn add_section_id(tc: &mut Tc<'_>, m: crate::monad::base::ModuleId) -> TCM<()> {
    add_section(tc, m)
}

fn add_section(tc: &mut Tc<'_>, m: crate::monad::base::ModuleId) -> TCM<()> {
    let tel = tc.context_telescope();
    let tel = persist_telescope(tc, tel)?;
    let cp = tc.env.current_checkpoint;
    match tc.st.add_section(m, tel, cp) {
        Ok(_) => Ok(()),
        Err(()) => crate::monad::base::impossible(),
    }
}

/// Move a telescope to [`Tier::Persistent`].
///
/// There is no `promote_tele`, and `Terms::promote_dom` is private, so this
/// goes the way [`crate::rules::def`]'s `build_clause` does: quantify over a
/// closed body, promote the one resulting `Type` — which shares a memo table
/// across the whole telescope, so a domain mentioned three times becomes one
/// persistent node rather than three — and take the view back off.
fn persist_telescope(
    tc: &mut Tc<'_>,
    tel: crate::syntax_internal::Telescope,
) -> TCM<crate::syntax_internal::Telescope> {
    let n = tel.len();
    if n == 0 {
        return Ok(tel);
    }
    // Any closed type will do as the body — it is thrown away below — and
    // `Set₀ : Set₁` is the cheapest one to build.  Being a `Sort`, it is
    // certainly not itself a `Pi`, so the view stops exactly at `n`.
    let body = {
        use crate::syntax_internal::Univ;
        let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
        let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
        let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
        let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
        let term = tc.st.terms.sort_term(Tier::Persistent, s0);
        Type { sort: s1, term }
    };
    let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, body);
    let t = tc.st.terms.promote_ty(t).get();
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, t);
    if tel.len() != n {
        // `telePi` and `telViewUpTo` are inverse on a telescope the context
        // built; a mismatch is a bug here, not a user error.
        return crate::monad::base::impossible();
    }
    Ok(tel)
}

/// `getAnonymousVariables`.
///
/// ```haskell
/// getAnonymousVariables m = do
///   ms <- viewTC eAnonymousModules
///   return $ sum [ n | (m', n) <- ms, mnameToList m' `isPrefixOf` mnameToList m ]
/// ```
///
/// `envAnonymousModules` has two writers upstream, `Generalize.hs`'s
/// `generalizeTelescope` ([`crate::generalize::generalize_telescope`]) and
/// `Rules/Term.hs`'s `checkLetBinding' (A.LetApply …)`, which is
/// [`crate::rules::term`]'s `with_anonymous_module`.  So this is non-zero
/// exactly for the copies a `let open M args in …` made: they are abstracted
/// over the whole context, of which only `getCurrentModuleFreeVars` belong to
/// the current module, and the rest have to be re-applied at every use.
fn get_anonymous_variables(tc: &Tc<'_>, m: crate::monad::base::ModuleId) -> usize {
    if tc.env.cold.anonymous_modules.0 == 0 {
        return 0;
    }
    let ms = tc.st.side.module(m).to_list();
    tc.st
        .side
        .anon_list(tc.env.cold.anonymous_modules)
        .iter()
        .filter(|(m2, _)| {
            let ps = tc.st.side.module(*m2).to_list();
            ps.len() <= ms.len() && ps.iter().zip(ms.iter()).all(|(a, b)| a == b)
        })
        .map(|(_, n)| *n)
        .sum()
}

/// `getModuleFreeVars`.
///
/// ```haskell
/// getModuleFreeVars m = do
///   m0 <- commonParentModule m <$> currentModule
///   (+) <$> getAnonymousVariables m <*> (size <$> lookupSection m0)
/// ```
pub fn get_module_free_vars(tc: &mut Tc<'_>, m: crate::monad::base::ModuleId) -> usize {
    let Some(cur) = tc.env.cold.current_module else {
        // No current module: nothing of `m`'s telescope is in scope here.
        // Upstream cannot be in this state (`envCurrentModule` starts at
        // `noModuleName`, whose section is empty), and the answer is the same.
        return get_anonymous_variables(tc, m);
    };
    let m0 = {
        let a = tc.st.side.module(m).clone();
        let b = tc.st.side.module(cur).clone();
        a.common_parent(&b)
    };
    let m0 = tc.st.side.intern_module(m0);
    get_anonymous_variables(tc, m) + tc.st.section_size(m0)
}

/// `moduleParamsToApply`: the context variables a definition of module `m` has
/// to be applied to *here*.
///
/// ```haskell
/// moduleParamsToApply m = do
///   caseMaybeM (getModuleParameterSub m) (return []) $ \sub -> do
///   n   <- getModuleFreeVars m
///   tel <- take n . telToList <$> lookupSection m
///   unless (size tel == n) __IMPOSSIBLE__
///   let args = applySubst sub $ zipWith (\ i a -> var i <$ argFromDom a) (downFrom n) tel
///   getSection m >>= \case
///     Nothing            -> return args
///     Just (Section stel) -> do
///       when (size stel < size args) __IMPOSSIBLE__
///       return $ zipWith (\ dom (Arg _ v) -> v <$ argFromDom dom) (telToList stel) args
/// ```
///
/// # Why the substitution is not optional
///
/// `var i` for `i` in `downFrom n` names the *section's* variables in the
/// section's own context, where the module telescope is the whole context.
/// At the use site the context is longer — the module's parameters, then
/// whatever binders the declaration being checked introduced — so those
/// indices are wrong by exactly the checkpoint substitution from the section's
/// checkpoint to here.  Getting this wrong is the failure mode
/// [`check_section`]'s old refusal warned about: a definition applied to a
/// dangling de Bruijn index, which typechecks and means something else.
pub fn module_params_to_apply(
    tc: &mut Tc<'_>,
    m: crate::monad::base::ModuleId,
) -> TCM<Vec<Elim>> {
    // `caseMaybeM (getModuleParameterSub m) (return [])`: no section, no
    // parameters.  Upstream's issue #4383 — the module parameter substitution
    // is missing inside `inTopContext` — takes the same branch.
    let Some(cp) = tc.st.get_section(m).map(|s| s.checkpoint) else {
        return Ok(Vec::new());
    };
    // Fast path, and the one every name in an unparameterised development
    // takes: a module with an empty section has no parameters to apply.
    //
    // It is not just an optimisation of the common case, it is *the* common
    // case — `getSection` is consulted on every `getConstInfo` — and the
    // general path below clones two `ModuleName`s and hashes one.  Sound
    // because a section telescope is cumulative, so the section of any prefix
    // of `m` is a prefix of `m`'s: if `m`'s is empty, so is every ancestor's,
    // and `getModuleFreeVars` is 0.
    if tc.st.section_size(m) == 0 {
        return Ok(Vec::new());
    }
    // `getModuleCheckpoint m`, including the unwinding `checkpoint` performs
    // when a checkpoint leaves scope: `m`'s own checkpoint is not live once
    // its telescope has been left, and the checkpoint it was unwound *onto* is
    // the common ancestor with where we now stand.  See
    // [`Checkpoints::common_ancestor`](crate::monad::context::Checkpoints::common_ancestor)
    // — getting this wrong silently drops the parameters of a *sibling*
    // module, which is how `module M (A : Set) where module N (B : Set) where
    // …; q = N.p A` went wrong before it was there.
    let cp = tc
        .st
        .checkpoints
        .common_ancestor(cp, tc.env.current_checkpoint);
    let Some(sub) = tc.checkpoint_substitution_opt(cp) else {
        return Ok(Vec::new());
    };
    let n = get_module_free_vars(tc, m);
    if n == 0 {
        return Ok(Vec::new());
    }
    // Upstream's issue #4383, reached differently.  There, `inTopContext`
    // clears `stModuleCheckpoints`, `getModuleParameterSub` misses and the
    // answer is `[]`.  Here the checkpoint tree is persistent and nothing
    // clears it, so the tell is that the *context* is shorter than the
    // section: `var (n-1)` would be an index past the end of the context, i.e.
    // exactly the dangling reference this whole function exists to prevent.
    //
    // `Tc::in_top_context` — `Rules/Def.hs`'s `compileClauses` and
    // `Coverage.hs`'s `coverageCheck` both run under it — is the one caller
    // that reaches this, and `[]` is the right answer for it.
    //
    // The tell is only meaningful when the path to here does not go through
    // the section's own checkpoint chain.  A face-refined system clause
    // (`ColdEnv::flattened_lhs`) is entered under a checkpoint whose
    // substitution *removes* the constrained variables, so its context is
    // legitimately shorter than the section while the substitution is
    // exactly upstream's `paramSub`.
    if (tc.env.context.len() as usize) < n && cp == crate::monad::base::CheckpointId::ROOT {
        return Ok(Vec::new());
    }
    // # A with-function's clauses: the checkpoint is stale, so refuse
    //
    // `rules::def`'s `check_with_function` checks the with-function in the
    // top context, and no module checkpoint maps the enclosing section's
    // parameters to the with-function's leading variables (see
    // `no_escaping_variables` there).  The substitution reached here is then
    // a bare weakening from the root, and the parameters come out as indices
    // into whatever context happens to be current.  `no_escaping_variables`
    // catches the case where those indices point past the with-function's
    // telescope; a `where` block under a with-clause adds binders, so the
    // indices land *inside* the context and name the wrong variables.
    // Measured: `module _ (a b : Nat) where X = a; test with suc b; … | _ = 0
    // where chk : X ≡ b; chk = refl` was accepted (agda: 42), because `X`
    // was applied to `(b, w)`.  Refused until the module checkpoint for the
    // with-function's telescope is ported.
    if tc.env.cold.in_with_function && cp == crate::monad::base::CheckpointId::ROOT {
        return Err(crate::monad::base::TCErr::NotImplemented(
            "a name from a parameterised module used in a with-function clause \
             (Rules/Def.hs checkWithFunction: no module checkpoint maps the \
             section's parameters to the with-function's variables)",
        ));
    }
    // #4383 in general: under `inTopContext` upstream's `stModuleCheckpoints`
    // is empty, so a module whose checkpoint was made outside it (its common
    // ancestor with where we stand is the root) has no parameter
    // substitution and the answer is `[]`, whatever the context length.
    // The identity from the root here gave indices past the context
    // (`Succeed/Issue4383`'s critical pair, `Issue8519`'s IApply boundary,
    // `Issue4158`'s double check).
    if tc.env.cold.in_top_context && cp == crate::monad::base::CheckpointId::ROOT {
        return Ok(Vec::new());
    }
    let stel = tc.st.lookup_section(m);
    // `unless (size tel == n)` and `when (size stel < size args)`, fused: the
    // one telescope has to be at least `n` long for either to hold.
    if stel.len() < n {
        return crate::monad::base::impossible();
    }
    let mut out = Vec::with_capacity(n);
    // `zipWith … (downFrom n) tel`: the *outermost* entry of the section
    // telescope pairs with `var (n-1)`, the innermost with `var 0`.
    for (j, e) in stel.entries.iter().take(n).enumerate() {
        let i = (n - 1 - j) as u32;
        let v = tc.st.terms.var(Tier::Scratch, i, &[]);
        let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, v);
        // "Apply the original `ArgInfo`, as the hiding information in the
        // current context might be different from the hiding information
        // expected by `m`" — i.e. the section's, not the context's.
        let info = tc.st.terms.dom(e.dom).info;
        out.push(Elim::Apply(info, v));
    }
    Ok(out)
}

/// `freeVarsToApply`.
///
/// ```haskell
/// freeVarsToApply q = do
///   vs <- moduleParamsToApply $ qnameModule q
///   if null vs then return [] else do
///   t <- defType <$> getConstInfo q
///   let TelV tel _ = telView'UpTo (size vs) t
///   unless (size tel == size vs) __IMPOSSIBLE__
///   return $ zipWith (\ arg dom -> unArg arg <$ argFromDom dom) vs $ telToList tel
/// ```
///
/// The re-tagging pass at the end takes the `ArgInfo` from the *definition's*
/// leading `Pi`s rather than from the section telescope.  The two agree by
/// construction — [`add_constant`] builds the definition's type as `telePi
/// sectionTelescope t` — and the `unless` is the assertion that says so.
pub fn free_vars_to_apply(tc: &mut Tc<'_>, q: &a::name::QName) -> TCM<Vec<Elim>> {
    // An extended lambda's fresh section (`inFreshModuleIfFreeParams`): its
    // parameters are the outermost `n` variables of the context.
    {
        let qid = tc.st.terms.intern_qname(q.clone());
        if let Some(&n) = tc.st.ext_lam_free_vars.get(&qid) {
            let cxt = tc.context_telescope();
            let len = cxt.len();
            let n = n as usize;
            if n > len {
                return crate::monad::base::impossible();
            }
            let mut out = Vec::with_capacity(n);
            for (j, e) in cxt.entries[..n].iter().enumerate() {
                let info = tc.st.terms.dom(e.dom).info;
                let v = tc.st.terms.var(Tier::Scratch, (len - 1 - j) as u32, &[]);
                out.push(Elim::Apply(info, v));
            }
            return Ok(out);
        }
    }
    let m = tc.st.side.intern_module(q.module_name.clone());
    let vs = module_params_to_apply(tc, m)?;
    if vs.is_empty() {
        return Ok(vs);
    }
    let qid = tc.st.terms.intern_qname(q.clone());
    let Some(t) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        // Upstream's issue #5470 short-cut takes the `null vs` branch above
        // when the name is not in scope; getting here means it *is* in scope
        // and has module parameters, so the signature entry must exist.
        return crate::monad::base::impossible();
    };
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, vs.len(), t);
    if tel.len() != vs.len() {
        return crate::monad::base::impossible();
    }
    let mut out = Vec::with_capacity(vs.len());
    for (e, entry) in vs.into_iter().zip(tel.entries.iter()) {
        let Elim::Apply(_, v) = e else {
            return crate::monad::base::impossible();
        };
        let info = tc.st.terms.dom(entry.dom).info;
        out.push(Elim::Apply(info, v));
    }
    Ok(out)
}

/// `instantiateDef`: relativise a signature entry to the current context.
///
/// ```haskell
/// instantiateDef d = do
///   vs <- freeVarsToApply $ defName d
///   return $ d `apply` vs
/// ```
///
/// # What of `Apply Defn` is ported, and why the rest is not needed
///
/// `Apply Defn` adjusts three things: the *type* (`piApply`), the *parameter
/// counts* (`dataPars`, `recPars`, `conPars`, `DataOrRecSig`'s), and the
/// *clause-shaped payloads* (`funClauses`, `funCompiled`, `funInv`,
/// `dataClause`, `recClause`, `recTel`).  The first two are here, and so are
/// `recTel`, `dataClause` and `recClause` ([`apply_copy_clause`]).  The
/// function payloads (`funClauses`, `funCompiled`, `funInv`) are not, and
/// the reason it is safe to omit is an invariant on the *callers*, stated
/// here so that adding a caller is a decision rather than an accident:
///
/// > Every reader of an instantiated `Defn` reads its variant, its parameter
/// > count, or its constructor head — never its clauses, its case tree or a
/// > record's field telescope.
///
/// The two callers are [`crate::rules::term::const_info`]'s (i.e.
/// `Rules/Application.hs`'s `inferHead` and `inferDef`), which need exactly
/// the type, the variant, `conPars` and `funProjection`'s `is_some`.  Anything
/// that wants to *reduce* a definition reads it out of the signature
/// unmodified, where it is correct: the signature stores the fully abstracted
/// definition and a term naming it carries the module parameters as leading
/// arguments, so the two line up without an `apply` anywhere.
///
/// A payload that would have needed applying and is not merely unread is an
/// error rather than a silent wrong answer — see the `Record` arm.
fn instantiate_defn(
    tc: &mut Tc<'_>,
    defn: Defn,
    args: &[TermId],
) -> TCM<Defn> {
    let k = args.len();
    if k == 0 {
        return Ok(defn);
    }
    let k32 = k as u32;
    Ok(match defn {
        // `Axiom{} -> d`, `PrimitiveSort{} -> d`.
        Defn::Axiom { .. } => defn,
        // `GeneralizableVar gv -> GeneralizableVar $ apply gv args`, i.e.
        // `SomeGeneralizableArgs (n - length args)` (`Substitute.hs:307`).
        Defn::GeneralizableVar { n_gen } => match n_gen.checked_sub(k32) {
            Some(n_gen) => Defn::GeneralizableVar { n_gen },
            None => return crate::monad::base::impossible(),
        },
        // `DataOrRecSig n eta -> DataOrRecSig (n - length args) eta`.
        Defn::DataOrRecSig { n_pars } => Defn::DataOrRecSig {
            n_pars: n_pars.saturating_sub(k32),
        },
        // `Datatype{ dataPars = np } -> d { dataPars = np - size args }`.
        //
        //
        // `dataClause = apply cl args` (`Substitute.hs:378`).  The clause is
        // only ever `Just` for a copy made by `applySection`
        // (`Monad/Signature.hs` `copyDef'`), and is applied by
        // [`apply_copy_clause`].
        Defn::Datatype(mut d) => {
            if let Some(cl) = d.clause.take() {
                d.clause = Some(apply_copy_clause(tc, cl, args)?);
            }
            d.n_pars = d.n_pars.saturating_sub(k32);
            Defn::Datatype(d)
        }
        // `Constructor{ conPars = np } -> d { conPars = np - size args }`.
        Defn::Constructor(mut d) => {
            d.n_pars = d.n_pars.saturating_sub(k32);
            Defn::Constructor(d)
        }
        // `Record{ recPars = np, recClause = cl, recTel = tel } ->
        //    d { recPars = np - size args, recTel = apply tel args }`.
        //
        // `recTel` is the one payload that genuinely has to be applied, and is
        // the reason this function takes the arguments rather than just their
        // number.  `recClause = apply cl args` (`Substitute.hs:385`) is the
        // other: `Just` only on a copy made by `applySection`, applied by
        // [`apply_copy_clause`].
        Defn::Record(mut d) => {
            if let Some(cl) = d.clause.take() {
                d.clause = Some(apply_copy_clause(tc, cl, args)?);
            }
            // There is no `recPars` field to decrement: this port recovers the
            // count from `recTel.len() - recFields.len()`
            // (`positivity/check.rs` does, and says so), so applying `recTel`
            // *is* decrementing it.
            if k > d.tel.len() {
                return crate::monad::base::impossible();
            }
            d.tel = crate::telescope::tele_apply_tele(
                &mut tc.st.terms,
                Tier::Scratch,
                &d.tel,
                args,
            );
            Defn::Record(d)
        }
        // `Function{ funClauses = cs, … } -> d { funClauses = apply cs args, … }`.
        //
        // See the invariant above: the clauses are not applied because no
        // reader of an instantiated `Defn` looks at them.  The *type* is, and
        // that is what `inferDef` uses.
        Defn::Function(_) | Defn::Primitive(_) | Defn::AbstractDefn(_) => defn,
    })
}

/// `apply cl args` (`instance Apply Clause`, `Substitute.hs:403`) for the one
/// clause shape a `dataClause`/`recClause` can have.
///
/// That clause is `copyDef'`'s `y = x ts'`, built with no patterns and an
/// empty telescope and then `abstract`ed over the context
/// ([`crate::monad::signature`]'s `abstract_clause`), possibly several times.
/// Its patterns are therefore exactly one variable per telescope entry, in
/// order: `VarP (n-1) … VarP 0` against `clauseTel = Δ` with `|Δ| = n`.
///
/// On that shape upstream's `mkSub`/`newTel` walk reduces to: the first
/// `k = |args|` patterns are `VarP (n-1-j)`, each step instantiates the
/// outermost remaining telescope entry, so
///
/// * `tel' = apply Δ args` (`newTel`, entry by entry);
/// * `ps'  = drop k ps`, whose indices `n-k-1 … 0` already count from the end
///   of `tel'` (they are variables, so `applySubst rhoP` leaves them alone);
/// * `b' = applySubst ρ b`, `t' = applySubst ρ t`, with
///   `ρ = liftS (n-k) (parallelS (reverse args))`: the body lives under all of
///   `Δ`, the last `n-k` entries stay, and the first `k` become `args`
///   raised past them — upstream's `v' = raise (n-1) v`, step by step.
///
/// Any other shape (a `DotP` or a record `ConP` from issue #2550, a
/// non-canonical index) is outside what a copy can produce, and is refused
/// rather than approximated.
fn apply_copy_clause(
    tc: &mut Tc<'_>,
    mut cl: crate::syntax_internal::Clause,
    args: &[TermId],
) -> TCM<crate::syntax_internal::Clause> {
    use crate::syntax_internal::Pattern;
    let k = args.len();
    let n = cl.tel.len();
    // `length args > length ps = __IMPOSSIBLE__`.
    if k > cl.named_pats.len() || k > n {
        return crate::monad::base::impossible();
    }
    let canonical = cl.named_pats.len() == n
        && cl.named_pats.iter().enumerate().all(|(j, p)| {
            matches!(&p.un_arg().thing, Pattern::VarP(_, x) if x.index as usize == n - 1 - j)
        });
    if !canonical {
        return Err(TCErr::NotImplemented(
            "instantiateDef on a dataClause/recClause whose patterns are not the \
             variables of its telescope (Substitute.hs Apply Clause with dot or \
             record patterns)",
        ));
    }
    let tel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &cl.tel, args);
    let rho = {
        let mut vs: Vec<TermId> = args.to_vec();
        vs.reverse();
        let par = crate::substitute::parallel_s(&mut tc.st.terms, &vs);
        crate::substitute::lift_s(&mut tc.st.terms, (n - k) as u32, par)
    };
    cl.body = cl
        .body
        .map(|b| crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, b));
    if let Some(t) = cl.ty.as_mut() {
        let t0 = *t.un_arg();
        *t = common::Arg::new(
            t.info.clone(),
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t0),
        );
    }
    cl.named_pats = cl.named_pats[k..].to_vec().into_boxed_slice();
    cl.tel = tel;
    Ok(cl)
}

/// `d \`apply\` vs` for the two fields `getConstInfo`'s callers read.
pub fn instantiate_def(
    tc: &mut Tc<'_>,
    ty: Type,
    defn: Defn,
    vs: &[Elim],
) -> TCM<(Type, Defn)> {
    if vs.is_empty() {
        return Ok((ty, defn));
    }
    let mut args = Vec::with_capacity(vs.len());
    for e in vs {
        let Some(v) = e.is_apply() else {
            return crate::monad::base::impossible();
        };
        args.push(v);
    }
    let Some(ty) =
        crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ty, &args)
    else {
        return crate::monad::base::impossible();
    };
    let defn = instantiate_defn(tc, defn, &args)?;
    // A copy's clause is `y = x ts'` with `clauseType = Just t` and
    // `defType = abstract Γ t` (`copyDef'`, `Monad/Signature.hs`), so after
    // both are applied to the same `args` the clause's telescope and type
    // must rebuild the instantiated `defType`.  No reader of an instantiated
    // `Defn` looks at the clause yet (see `instantiate_defn`), so this is
    // what makes a wrong [`apply_copy_clause`] observable: it refuses rather
    // than hand a later reader a clause that disagrees with the type.
    let copy_clause = match &defn {
        Defn::Datatype(d) => d.clause.as_ref(),
        Defn::Record(r) => r.clause.as_ref(),
        _ => None,
    };
    if let Some(cl) = copy_clause {
        let consistent = match &cl.ty {
            Some(t) => {
                let t = *t.un_arg();
                let tel = cl.tel.clone();
                let rebuilt = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, t);
                crate::conversion::syn_eq::syntactic_equal(tc, rebuilt.term, ty.term)?
            }
            None => false,
        };
        if !consistent {
            return Err(TCErr::NotImplemented(
                "instantiateDef on a data/record copy whose applied dataClause/recClause \
                 does not rebuild the applied type (Substitute.hs Apply Clause)",
            ));
        }
    }
    Ok((ty, defn))
}

/// `abstract tel` on the two `Definition` fields this module writes.
///
/// ```haskell
/// instance Abstract Definition where
///   abstract tel d = d { defType = abstract tel (defType d), …, theDef = abstract tel (theDef d) }
///
/// instance Abstract Defn where
///   DataOrRecSig n eta -> DataOrRecSig (size tel + n) eta
///   …
/// ```
///
/// `defPolarity` and `defArgOccurrences` are `abstract tel [] = []` — upstream
/// leaves an *empty* list empty — and both are empty here, so there is nothing
/// to prepend.  `defGeneralizedParams` upstream gets `size tel` `Nothing`s
/// unconditionally; it is empty here because the only writer of it would be
/// `checkGeneralizeTelescope`, which is the half of
/// `TypeChecking/Generalize.hs` this port still refuses — a `variable` in a
/// `data`/`record` signature's parameters never reaches here.  The *count* a
/// generalisable variable needs is on `Defn::GeneralizableVar`'s `n_gen`, not
/// in this field.
fn abstract_definition(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
    ty: Type,
    the_def: Defn,
) -> TCM<(Type, Defn)> {
    if tel.is_empty() {
        return Ok((ty, the_def));
    }
    let n = tel.len() as u32;
    let ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, tel, ty);
    let the_def = match the_def {
        Defn::DataOrRecSig { n_pars } => Defn::DataOrRecSig { n_pars: n_pars + n },
        // The only other shape [`add_constant`] builds is a `Function` with no
        // clauses (`abstract tel [] = []`) or an `Axiom` (`abstract tel d = d`).
        d @ (Defn::Function(_) | Defn::Axiom { .. }) => d,
        _ => {
            return Err(TCErr::NotImplemented(
                "abstract over a module telescope for a definition kind \
                 Rules/Decl.hs's addConstant does not build",
            ))
        }
    };
    Ok((ty, the_def))
}

/* -------------------------------------------------------------------------- */
/* checkSolved                                                                */
/* -------------------------------------------------------------------------- */

/// The post-typing check at the end of `checkDecl`, and **the check that makes
/// a postponement an accept only when it was resumed**.
///
/// ```haskell
/// whenNothingM (viewTC eMutualBlock) $ do
///   whenJust finalChecks \_ -> do
///     wakeupConstraints_
///     solveSizeConstraints ...
///     wakeupConstraints_
///     void $ freezeMetas $ MapS.keys $ openMetas metas
/// ```
///
/// Three differences, all deliberate, all documented in the module header:
///
/// 1. Upstream *freezes*; there is no freezing pass here, so the port reports.
/// 2. Upstream reports unsolved metas as a `Warning` at end of module; here it
///    is a `TypeError` at end of declaration — over-rejection, matching
///    `--safe`.
/// 3. The scan is over `mvInstantiation`, not over `open_metas()`, because
///    the port's `is_open` omits `PostponedTypeCheckingProblem`.
///
/// # What "metas created by this declaration" means
///
/// `meta_lo` is `TCState::meta_count()` from before the declaration ran.  Ids
/// are dense and monotone, so every meta this declaration made has an id at
/// least that large.  Under rollback the count goes back down, which is
/// correct: a rolled-back meta was never created.
pub fn check_solved(
    tc: &mut Tc<'_>,
    meta_lo: usize,
    pid: agda_syntax::common::ProblemId,
) -> TCM<()> {
    // `wakeupConstraints_`: give everything one last chance.  `force` is
    // upstream's `solveSomeAwakeConstraints _ True` — we are at the end of a
    // declaration, so re-entrancy is not a concern.
    //
    // The *waking* half was missing: `wakeupConstraints_` wakes every
    // sleeping constraint not blocked on a problem, even one still blocked
    // on an unsolved meta, so that it is retried with what the rest of the
    // declaration solved.  Without it `Cubical.Data.Nat.Properties`'
    // `inj-m+ {suc m} p = inj-m+ (injSuc p)` stayed `UnsolvedConstraints`:
    // `_m + n = m + n` is blocked on `_m`, and only the retry reaches
    // `useInjectivity`, which `agda` solves by `_m := m`.
    //
    // `locallyTCState stInstanceHack (const True) $ wakeupConstraints_`: an
    // instance goal the discrimination tree left waiting on a meta
    // (`shouldBlockOverlap`) is tried against every candidate now.
    crate::instance_arguments::with_instance_hack(tc, |tc| {
        tc.st.wake_constraints_not_blocked_on_problems();
        crate::constraints::solve_awake_constraints(tc, true)
    })?;
    // `solveSizeConstraints $ if checkingWhere /= NoWhere_ then
    // DontDefaultToInfty else DefaultToInfty` (`Rules/Decl.hs:235`).
    {
        use crate::sized_types::solve::{solve_size_constraints, DefaultToInfty};
        let flag = if tc.env.flags.checking_where() {
            DefaultToInfty::DontDefaultToInfty
        } else {
            DefaultToInfty::DefaultToInfty
        };
        solve_size_constraints(tc, flag)?;
    }
    // The second `wakeupConstraints_` (`Rules/Decl.hs:236`, after
    // `solveSizeConstraints`).  It is not only
    // for sizes: the first round can solve or *prune* a meta that a
    // constraint retried earlier in the same round depended on, and that
    // constraint is parked on its own meta, which nothing instantiates.
    // TypeTopology `Categories.Displayed.Pre`: `_y₀ Γ (lemma f) = g` is tried
    // before `_Y Γ (lemma f) = …` prunes `_Y`'s `-`, so `_y₀`'s `-` cannot be
    // killed yet (its type mentions `_Y Γ -`); the second round kills it.
    //
    // Only the first round runs under `stInstanceHack` (`Rules/Decl.hs:231`).
    tc.st.wake_constraints_not_blocked_on_problems();
    crate::constraints::solve_awake_constraints(tc, true)?;

    // The metas this declaration created and did not solve.
    //
    // # The two kinds are *not* the same, and only one of them is an error
    //
    // A plain `OpenMeta` is "I could not work out what goes here".  `agda`
    // 2.9.0 *does* ultimately reject a module that has one (exit 42,
    // `[UnsolvedMetaVariables]`), so in an ideal port this would be an error
    // too — but only after `defaultOpenLevelsToZero` and the level solver have
    // run, and neither exists here.  Without them the port leaks level metas
    // from perfectly ordinary declarations: with this branch raising, the
    // fixture behind `a_let_binding_checks` — which `agda` accepts — reports
    // `[Ok, Ok, Ok, TypeError("UnsolvedMetas")]`.  That is a *port* gap
    // showing through, not a property of the program, so it is a warning and
    // is recorded as a known under-rejection rather than turned into a wrong
    // reject.  It is not the soundness item: the expression *was* elaborated.
    //
    // A `PostponedTypeCheckingProblem` is a different animal: an *expression
    // that was never elaborated*, standing behind a meta that `check_expr`
    // already returned `Ok` for.  If nothing resumes it, the accept was never
    // backed by a check.  Upstream this shows up as the still-live `UnBlock`
    // constraint (`UnsolvedConstraints`), which `--safe` promotes to an error;
    // under the standing rule — a wrong accept is strictly worse than a
    // crash — it is an error here unconditionally.
    let mut postponed: Vec<agda_syntax::common::MetaId> = Vec::new();
    let mut open: Vec<agda_syntax::common::MetaId> = Vec::new();
    for i in meta_lo..tc.st.meta_count() {
        let m = agda_syntax::common::MetaId::new(
            i as u64,
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        );
        match &tc.st.meta(m).instantiation {
            MetaInstantiation::PostponedTypeCheckingProblem(_) => postponed.push(m),
            MetaInstantiation::OpenMeta(_) | MetaInstantiation::BlockedConst(_) => open.push(m),
            MetaInstantiation::InstV(_) => {}
        }
    }

    // An interaction load the driver can render the leftovers for keeps a
    // postponed problem as upstream does: there is no `checkSolved`, the
    // problem's `UnBlock` constraint stays asleep (a later declaration may
    // still solve its blocker), and at the end the alias meta
    // `postponeTypeCheckingProblem` returned (`MetaVars.hs:655`) is a hidden
    // goal and the `UnBlock` an uninteresting `[UnsolvedConstraints]`
    // (`interestingConstraint`, `Pretty/Constraint.hs:44`).  The deferral
    // below marks the load, so it can only end in goals or a refusal.
    let interaction_defers = !tc.st.defer_unsolved_batch
        && !tc.st.pragma_options().allow_unsolved
        && tc.st.display.as_deref().is_some_and(|d| d.defer_unsolved_constraints);
    if !postponed.is_empty() {
        if std::env::var_os("RAGDA_META_DEBUG").is_some() {
            for m in &postponed {
                let mv = tc.st.meta(*m);
                eprintln!(
                    "postponed problem {m:?} at {}: blocked on {:?}",
                    tc.st.side.range(mv.info.range),
                    match &mv.instantiation {
                        MetaInstantiation::PostponedTypeCheckingProblem(p) => { let v = format!("{:?}", tc.st.problem_closure(*p).value); v.chars().take(300).collect::<String>() }
                        _ => String::new(),
                    }
                );
            }
        }
        if !interaction_defers {
            return type_error(tc, TypeError::UnsolvedMetas(postponed.into_boxed_slice()));
        }
    }

    // A constraint left over from this declaration is a rejection, whatever it
    // is blocked on.
    //
    // # Why every leftover constraint and not just the `UnBlock`s
    //
    // This used to report only an unresumed `UnBlock` and downgrade everything
    // else to a warning.  That let the occurs check through.  Upstream's
    // occurs check does *not* raise an error — `MetaVars/Occurs.hs` 243—245:
    //
    // ```haskell
    // --   abort ctx $ MetaOccursInItself m'
    // -- Andreas, 2024-09-28: removed error MetaOccursInItself from code base.
    // when (m == m0) $ patternViolation' neverUnblock 50 $ …
    // ```
    //
    // — it throws `PatternErr`, so the *assignment* fails and the enclosing
    // `compareTerm` re-parks its `ValueCmp`.  That constraint is then never
    // solved, and what rejects the program is the end-of-module
    // `[UnsolvedConstraints]`.  `~/agda/test/Fail/OccursCheck1.err` and
    // `StronglyRigidOccurrence.err` are both exactly
    //
    // ```text
    // error: [UnsolvedConstraints]
    // Failed to solve the following constraints:
    //   _11 = suc _11 : Nat (blocked on _11)
    // ```
    //
    // Note "blocked on `_11`": the leftover constraint is blocked on an
    // ordinary meta, not on `neverUnblock` — `instance Occurs Term`'s
    // `flexIfBlocked` wraps the failure in `addOrUnblocker block`, and
    // `occurs.rs`'s `Occ::pending` mirrors that.  So there is no narrower
    // syntactic test that catches these two files; the rule has to be
    // upstream's own, which is that a module with an unsolved constraint is
    // rejected.  Both files checked *clean* before this line.
    //
    // `[UnsolvedConstraints]` is a `Warning` upstream, but it is in
    // `unsolvedWarnings`, so `agda` 2.9.0 exits 42 on it under default flags —
    // see this module's header.  That is the behaviour being matched, and it
    // is the over-rejecting direction besides.  Cost, measured over
    // `~/agda/test/Succeed` with the `rules::tests` driver: 21 units of 8098
    // (0.2%) and two files move from checked to rejected; six `test/Fail`
    // cases move from wrong-accept to rejected.
    //
    // The *open metas* above stay a warning for the reason given there: that
    // branch is about metas the unported level solver would have closed, which
    // is a port gap rather than a property of the program.
    let left = tc.st.constraints_for_problem(pid);
    if !left.is_empty() && (std::env::var_os("RAGDA_META_DEBUG").is_some() || std::env::var_os("RAGDA_DEFER_DEBUG").is_some()) {
        // The leftover constraints themselves, instantiated (so that a
        // solved blocker shows), with what each is asleep on.
        for &c in &left {
            let pc = tc.st.constraint(c).clone();
            let body = match &pc.constraint.value {
                crate::monad::state::Constraint::ValueCmp { cmp, lhs, rhs, .. } => {
                    let mut t = |x: crate::syntax_internal::TermId| {
                        let x = crate::meta_vars::instantiate_full::instantiate_full(tc, x).unwrap_or(x);
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, x))
                    };
                    let (l, r) = (t(lhs.get()), t(rhs.get()));
                    format!("ValueCmp {cmp:?} {l} =?= {r}")
                }
                crate::monad::state::Constraint::LevelCmp { cmp, lhs, rhs } => {
                    let mut t = |x: crate::syntax_internal::TermId| {
                        let x = crate::meta_vars::instantiate_full::instantiate_full(tc, x).unwrap_or(x);
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, x))
                    };
                    let (l, r) = (t(lhs.get()), t(rhs.get()));
                    format!("LevelCmp {cmp:?} {l} =?= {r}")
                }
                other => format!("{other:?}").chars().take(600).collect(),
            };
            let at = tc.env.cold.range;
            let mut ms = Vec::new();
            pc.unblocker.blocking_metas(&mut ms);
            let mranges: Vec<String> = ms
                .iter()
                .map(|m| {
                    let ty = match crate::meta_vars::meta_type(tc, *m) {
                        Ok(t) => agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t.term)),
                        Err(_) => "?".into(),
                    };
                    format!("{m:?}@{} frozen={:?} : {ty} kind {:?}", tc.st.side.range(tc.st.meta(*m).info.range), tc.st.meta(*m).frozen, tc.st.meta(*m).kind)
                })
                .collect();
            eprintln!(
                "left {c:?} (meta_lo {meta_lo}) at {} blocked {:?} {mranges:?} problems {:?}: {body}",
                tc.st.side.range(at),
                pc.unblocker, pc.problems
            );
        }
        for m in &open {
            let mv = tc.st.meta(*m).clone();
            let r = |tc: &Tc<'_>, t| {
                agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
            };
            let body = match &mv.instantiation {
                MetaInstantiation::BlockedConst(t) => r(tc, t.get()),
                _ => String::new(),
            };
            let ty = match crate::meta_vars::meta_type(tc, *m) {
                Ok(t) => r(tc, t.term),
                Err(_) => "?".into(),
            };
            eprintln!("   : {ty}\n   = {body}");
            eprintln!(
                "open meta {m:?} at {}: {:?} twin {:?} kind {:?}",
                tc.st.side.range(mv.info.range),
                mv.instantiation,
                mv.twin,
                mv.kind
            );
        }
    }
    // An interaction load the driver can render the leftovers for keeps
    // going, as upstream does (no `checkSolved`): the constraints stay
    // asleep, a later declaration may still solve them, and what is left at
    // the end is printed as `[UnsolvedConstraints]` in the goal buffer
    // (`getAllUnsolvedWarnings`, `Pretty/Warning.hs:983`).  Never under
    // `--allow-unsolved-metas`.  They are still handed to the enclosing
    // problems, so an enclosing declaration defers them in turn and an
    // enclosing `no_constraints` still fails (which the driver refuses).
    //
    // A batch run of the module itself does the same
    // (`TCState::defer_unsolved_batch`): upstream's `checkDecl` leaves the
    // constraints in the state and `raiseNonFatalErrors` reports whatever is
    // left at the end of the file, together with what later declarations
    // left (`Fail/DisallowedOverlaps`' three ambiguous instances, one per
    // declaration), or a later declaration's hard error first.
    //
    // The batch run carries them on under `--allow-unsolved-metas` too: there
    // upstream's `checkDecl` does exactly the same, and only the end of the
    // file differs (the unsolved warnings are not errors, so a later hard
    // error such as `Fail/Issue921`'s `[TerminationIssue]` is the verdict).
    // `agda-cli` never accepts a run that kept leftovers: its audit's
    // `checkSolvedMetas` row fails while they are live, and a run whose
    // leftovers a later declaration solved is refused outright.
    //
    // Before all of that, in every mode: leftovers that are level comparisons
    // on metas an *enclosing* declaration made and has not frozen
    // ([`thawed_outside_level_constraint`]) go to that declaration, exactly
    // as a declaration inside a mutual block hands its leftovers to the
    // block.  Upstream freezes only `metasCreatedBy` the declaration, so a
    // later declaration of the same section may solve them
    // (TypeTopology `Games.alpha-beta`); if none does, the enclosing
    // declaration's own `check_solved` meets them, with its metas then its
    // own, and treats them as above.
    if postponed.is_empty()
        && !left.is_empty()
        && tc.st.decl_depth > 1
        && left.iter().all(|&c| thawed_outside_level_constraint(tc, c, meta_lo))
    {
        crate::constraints::steal_constraints(tc, pid);
    } else if (!left.is_empty() || (interaction_defers && !postponed.is_empty()))
        && (tc.st.defer_unsolved_batch
            || (!tc.st.pragma_options().allow_unsolved
                && tc.st.display.as_deref().is_some_and(|d| d.defer_unsolved_constraints)))
    {
        // An interaction load's mark; a batch run's table
        // (`DisplaySites::batch`) has its own, below.
        if let Some(d) = tc.st.display.as_deref_mut().filter(|d| !d.batch) {
            d.deferred_constraints = true;
        }
        if tc.st.defer_unsolved_batch {
            tc.st.batch_deferred_constraints = true;
            if !postponed.is_empty()
                || !left.iter().all(|&c| crate::constraints::inert_boundary_constraint(tc, c))
            {
                tc.st.batch_deferred_not_inert = true;
            }
        }
        crate::constraints::steal_constraints(tc, pid);
    } else if !left.is_empty() {
        // Hand them to the enclosing problem as well, so a caller that is
        // itself inside `no_constraints` still sees them.
        let stuck = left.into_boxed_slice();
        crate::constraints::steal_constraints(tc, pid);
        return type_error(tc, TypeError::UnsolvedConstraints(stuck));
    }

    if !open.is_empty() {
        warn(
            tc,
            "UnsolvedMetaVariables",
            format!("Unsolved metavariables ({})", open.len()),
        );
    }
    Ok(())
}

/// Is the leftover constraint `c` of a declaration whose metas start at
/// `meta_lo` one that upstream leaves exactly as this build does, so that a
/// later declaration solving it is upstream's behaviour too?
///
/// Upstream's `checkDecl` (`Rules/Decl.hs:216-246`) runs no `checkSolved`: a
/// declaration's leftover constraints stay in the state, and only the metas
/// the declaration itself created (`metasCreatedBy`, `openMetas metas`) are
/// frozen at its end.  A meta created *before* the declaration, by an
/// enclosing section's telescope say, is frozen by the enclosing `checkDecl`
/// when *that* ends (`A.Section … -> meta $ checkSection …`), so a later
/// declaration of the same section may still solve it.  TypeTopology's
/// `Games.alpha-beta` is that: `Xt : 𝑻` in `module minimax⋆`'s telescope
/// leaves `𝑻`'s level `_𝓤_454` open (not generalised: it is no `variable`,
/// and a module telescope's metas are `NoGeneralize`, only
/// `checkTypeSignature` sets `YesGeneralizeMeta`, `Rules/Decl.hs:576`),
/// `R⋆` leaves `_𝓤_454 =< 𝓤`, and `G⋆`, later in the module, solves
/// `_𝓤_454 := 𝓤` (`agda -v tc.meta.assign:10`).  [`in_declaration_`]
/// freezes on the same schedule.
///
/// Only a `LevelCmp` all of whose metas are open and older than the
/// declaration qualifies: then nothing the declaration froze can be what a
/// later declaration solves, and a level comparison carries no type whose
/// metas would be solved on the side.  Anything else is a leftover of this
/// declaration as before.
fn thawed_outside_level_constraint(
    tc: &mut Tc<'_>,
    c: crate::monad::state::ConstraintId,
    meta_lo: usize,
) -> bool {
    let pc = tc.st.constraint(c).clone();
    if !matches!(&pc.constraint.value, crate::monad::state::Constraint::LevelCmp { .. }) {
        return false;
    }
    let mut ms: Vec<agda_syntax::common::MetaId> = Vec::new();
    pc.unblocker.blocking_metas(&mut ms);
    let mut set = rustc_hash::FxHashSet::default();
    if crate::generalize::constraint_metas(tc, &pc.constraint.value, &mut set).is_err() {
        return false;
    }
    ms.extend(set);
    !ms.is_empty()
        && ms.iter().all(|&m| {
            m.module == agda_syntax::top_level_module_name::ModuleNameHash::NONE
                && (m.id as usize) < meta_lo
                && tc.st.meta(m).instantiation.is_open()
                && tc.st.meta(m).frozen == crate::monad::base::Frozen::Instantiable
        })
}

/// `warning $ UnsolvedMetaVariables …` / `UnsolvedConstraints …`.
///
/// # Why this never reaches stdout on a run that exits 0
///
/// Both names are in `errorWarnings`, and upstream does not compute them here
/// at all: `getAllUnsolvedWarnings` (`Pretty/Warning.hs:983`) builds them from
/// live state at *report* time, and `--allow-unsolved-metas` is what decides
/// whether the run survives them.  This port raises one per mutual block
/// instead, which is a strictly more local claim about a *different* set of
/// metas, and `crate::warnings::on_success` in `agda-cli` prints benign
/// warnings only — so an `errorWarnings` member recorded here cannot appear in
/// the stdout of a successful run.  That matters: of the 2002 `test/Succeed`
/// cases, dozens pass `--allow-unsolved-metas` and **none** of them has a
/// `.warn` golden mentioning `UnsolvedMetaVariables`, so printing it would
/// turn passes into failures and would be wrong besides.  The exit code is
/// gated by `agda_cli::audit::solved_metas`, not by this.
fn warn(tc: &mut Tc<'_>, name: &'static str, message: String) {
    let range = tc.env.cold.range;
    tc.st.warn(crate::monad::state::TCWarning {
        deferred: false,
        terms: crate::monad::state::PrintedTerms::No,
        context: None,
        name,
        range,
        message: message.into_boxed_str(),
    });
}

/// Is this constraint an unresumed postponed type-checking problem?
///
/// Kept beside [`check_solved`] because it is the thing the whole check exists
/// for; `constraints.rs` is not in this change's blast radius, so the test is
/// here rather than as a method there.
///
/// [`check_solved`] no longer *calls* it: every leftover constraint is now an
/// `UnsolvedConstraints` error, so there is nothing left to single out.  It
/// stays because "is this an unresumed postponement" is the question a caller
/// wanting to report the constraint *well* has to ask, and because the
/// distinction it draws is the one the module header is about.
#[must_use]
pub fn is_unresumed_postponement(tc: &Tc<'_>, c: crate::monad::state::ConstraintId) -> bool {
    matches!(tc.st.constraint(c).constraint.value, Constraint::UnBlock(_))
}



/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;

    /// [`is_weakening`], the predicate behind Agda issue #2897's guard, against
    /// upstream's `isWeakening` equation by equation.
    ///
    /// This test is not optional decoration: it is the *only* thing holding
    /// that guard to upstream, because no Agda source in this build can reach
    /// it (see [`is_weakening`]'s own note on `rules::lhs` refusing every
    /// refinement of a module parameter). A guard that nothing exercises and
    /// nothing tests is a guard that is wrong the day someone edits it.
    ///
    /// The rows that matter are the *accepting* ones: `is_weakening` returning
    /// `true` is what lets a named where-module through, so a bug that makes it
    /// too permissive is a wrong accept, and the descending-run rows below are
    /// the ones that pin how permissive it is allowed to be.
    #[test]
    fn is_weakening_matches_upstreams_equations() {
        // `isWeakening [] = True` — the unparameterised module.
        assert!(is_weakening(&[]));

        // `isWeakening (Var i [] : args) = isWk (i - 1) args`: the FIRST index
        // is free, and the rest must count down from it by one.  Both of these
        // are weakenings of a three-parameter module; neither starts at 2.
        assert!(is_weakening(&[Some(2), Some(1), Some(0)]));
        assert!(is_weakening(&[Some(7), Some(6), Some(5)]));
        assert!(is_weakening(&[Some(0)]));
        assert!(is_weakening(&[Some(9)]));

        // A gap in the run is a refinement, not a weakening.
        assert!(!is_weakening(&[Some(2), Some(0)]));
        // Ascending is not a weakening either — upstream counts DOWN.
        assert!(!is_weakening(&[Some(0), Some(1)]));
        // A repeat: the same variable handed over twice is not a weakening.
        assert!(!is_weakening(&[Some(1), Some(1)]));

        // `isWk i [] = True`: a run may stop anywhere, including at 0 …
        assert!(is_weakening(&[Some(1), Some(0)]));
        // … but NOTHING may follow a 0.  This is the row that the previous
        // `wrapping_sub` spelling got right only by accident: it left `expect`
        // at `u32::MAX`, which no real de Bruijn index equals.  `checked_sub`
        // makes the refusal the stated behaviour rather than a consequence of
        // where a wrap happens to land.
        assert!(!is_weakening(&[Some(1), Some(0), Some(0)]));
        assert!(!is_weakening(&[Some(0), Some(u32::MAX)]));

        // `isWeakening _ = False` / `isWk _ _ = False`: anything that is not a
        // bare variable — a constructor application, a projection, a variable
        // with a non-empty spine — refines the context.  This is the arm that
        // `test/Fail/Issue2897` needs, where the clause's `refl` has left a
        // module parameter equal to `0`.
        assert!(!is_weakening(&[None]));
        assert!(!is_weakening(&[Some(2), None, Some(0)]));
        assert!(!is_weakening(&[Some(1), Some(0), None]));
    }

    /// Parse, scope-check and run the *real* [`check_decls`] over a source
    /// text.
    ///
    /// Deliberately not `rules/tests.rs`'s measuring `Driver` nor
    /// `rules/data/tests.rs`'s: both are instruments that call the entry points
    /// directly and neither goes through this module, so neither can tell
    /// whether the wiring exists.  This one does nothing but what
    /// `Imports.createInterface` does — `checkDecls` over the scope checker's
    /// output — and stops at the first error, as `mapM_ checkDecl` does.
    fn run(src: &str) -> (TCState, Vec<a::Declaration>, Option<TCErr>) {
        run_k(src, false)
    }

    /// [`run`] with `--without-K` set as given.  The harness does not read a
    /// fixture's own `OPTIONS` pragma.
    fn run_k(src: &str, without_k: bool) -> (TCState, Vec<a::Declaration>, Option<TCErr>) {
        let decls = crate::rules::tests::front_end(src).expect("parses and scope-checks");
        let mut st = TCState::new();
        let mut opts = st.pragma_options();
        opts.without_k = without_k;
        st.set_pragma_options(opts);
        let e = {
            let mut tc = Tc::new(&mut st);
            check_decls(&mut tc, &decls).err()
        };
        (st, decls, e)
    }

    #[track_caller]
    fn accepts(src: &str) -> (TCState, Vec<a::Declaration>) {
        let (st, ds, e) = run(src);
        assert!(e.is_none(), "expected acceptance, got {e:?}");
        (st, ds)
    }

    #[track_caller]
    fn rejects(src: &str) -> TCErr {
        let (_st, _ds, e) = run(src);
        e.unwrap_or_else(|| panic!("WRONG ACCEPT"))
    }

    /// The error warnings a run recorded and went on from
    /// (`NON_FATAL_ERROR_WARNINGS`): upstream's `warning`, which the driver
    /// turns into the rejection.  The run itself must not raise.
    #[track_caller]
    fn records(src: &str) -> Vec<&'static str> {
        let (st, _ds, e) = run(src);
        assert!(e.is_none(), "an error warning is recorded, not raised: {e:?}");
        recorded_in(&st)
    }

    fn recorded_in(st: &TCState) -> Vec<&'static str> {
        st.warnings()
            .iter()
            .map(|w| w.name)
            .filter(|n| crate::monad::state::NON_FATAL_ERROR_WARNINGS.contains(n))
            .collect()
    }

    /// [`rejects`] under `--without-K`, which the `test/Fail` fixtures that
    /// use it carry in their own pragma.
    #[track_caller]
    fn rejects_without_k(src: &str) -> TCErr {
        let (_st, _ds, e) = run_k(src, true);
        e.unwrap_or_else(|| panic!("WRONG ACCEPT"))
    }

    /// Which `Defn` constructor `s` ended up with, or `None` if the name never
    /// reached the signature.
    fn defn_kind(st: &mut TCState, ds: &[a::Declaration], s: &str) -> Option<&'static str> {
        let q = find_name(ds, s)?;
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid)?;
        Some(match &st.definition(did)?.the_def {
            Defn::Axiom { .. } => "Axiom",
            Defn::DataOrRecSig { .. } => "DataOrRecSig",
            Defn::GeneralizableVar { .. } => "GeneralizableVar",
            Defn::AbstractDefn(_) => "AbstractDefn",
            Defn::Function(_) => "Function",
            Defn::Datatype(_) => "Datatype",
            Defn::Record(_) => "Record",
            Defn::Constructor(_) => "Constructor",
            Defn::Primitive(_) => "Primitive",
        })
    }

    /// The `QName` a source-level identifier was scope-checked to.
    fn find_name(ds: &[a::Declaration], s: &str) -> Option<a::name::QName> {
        for d in ds {
            let hit = match d {
                a::Declaration::ScopedDecl(sd) => find_name(&sd.decls.clone().into_vec(), s),
                a::Declaration::Mutual(m) => find_name(&m.decls.clone().into_vec(), s),
                a::Declaration::Section(sec) => find_name(&sec.decls, s),
                a::Declaration::DataDef(dd) => {
                    if dd.name.name.to_arg_name() == s {
                        Some(dd.name.clone())
                    } else {
                        find_name(&dd.constructors, s)
                    }
                }
                a::Declaration::RecDef(r) => {
                    if r.name.name.to_arg_name() == s {
                        Some(r.name.clone())
                    } else {
                        find_name(&r.decls, s)
                    }
                }
                a::Declaration::DataSig(x) if x.name.name.to_arg_name() == s => {
                    Some(x.name.clone())
                }
                a::Declaration::RecSig(x) if x.name.name.to_arg_name() == s => Some(x.name.clone()),
                a::Declaration::Field(f) if f.name.name.to_arg_name() == s => Some(f.name.clone()),
                a::Declaration::Axiom(x) if x.name.name.to_arg_name() == s => Some(x.name.clone()),
                _ => None,
            };
            if hit.is_some() {
                return hit;
            }
        }
        None
    }

    /* ---- the wiring itself -------------------------------------------- */

    #[test]
    fn an_unparameterised_data_definition_reaches_check_data_def() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
            \u{20}\u{20}suc  : Nat → Nat\n",
        );
        assert_eq!(defn_kind(&mut st, &ds, "Nat"), Some("Datatype"));
        assert_eq!(defn_kind(&mut st, &ds, "zero"), Some("Constructor"));
        assert_eq!(defn_kind(&mut st, &ds, "suc"), Some("Constructor"));
    }

    /// The `npars` half of the interface contract.  With `DataOrRecSig`'s
    /// `n_pars` left at 0 — which is what `check_sig` used to register —
    /// `bind_parameters` binds nothing, the parameter `A` is taken for an
    /// index, and `List A` in the constructor does not check.
    #[test]
    fn a_parameterised_data_definition_gets_its_npars_from_the_signature() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data List (A : Set) : Set where\n\
            \u{20}\u{20}nil  : List A\n\
            \u{20}\u{20}cons : A → List A → List A\n",
        );
        assert_eq!(defn_kind(&mut st, &ds, "List"), Some("Datatype"));
        assert_eq!(defn_kind(&mut st, &ds, "cons"), Some("Constructor"));
    }

    /* ---------------------------------------------------------------- */
    /* checkSection                                                      */
    /* ---------------------------------------------------------------- */

    /// The number of leading `Pi`s on `s`'s *recorded* type.
    fn sig_pi_count(st: &mut TCState, ds: &[a::Declaration], s: &str) -> Option<usize> {
        let q = find_name(ds, s)?;
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid)?;
        let t = st.definition(did)?.ty.get();
        let (tel, _) = crate::telescope::tele_view(&mut st.terms, t);
        Some(tel.len())
    }

    /// `addSection` records the module telescope, and `addConstant` abstracts
    /// every definition in the module over it.
    ///
    /// This is the test that looks at the *signature* rather than at a
    /// verdict.  `f : A` inside `module P (A : Set)` must be stored as
    /// `(A : Set) → A`; if it were stored as `A`, the `A` would be a de Bruijn
    /// index pointing at whatever happened to be in the context of the next
    /// reader, which typechecks and means something else — the exact failure
    /// the previous `check_section` refused rather than risk.
    #[test]
    fn a_section_is_recorded_and_its_definitions_are_abstracted_over_it() {
        let (mut st, ds) = accepts(
            "module M where\n\
             postulate Ty : Set\n\
             module P (A : Set) where\n\
            \u{20}\u{20}postulate f : A\n",
        );
        // Two sections.  The scope checker wraps the whole file in an
        // `A.Section` for `M` with an empty telescope, and `newSection`
        // `addSection`s unconditionally — an unparameterised module has a
        // section, it is just the empty one, and `getSection` returning
        // `Just EmptyTel` rather than `Nothing` is what stops
        // `moduleParamsToApply` from taking the "no checkpoint" branch for
        // every top-level name.
        assert_eq!(st.section_count(), 2, "the top-level `M` and `P`");
        // `Ty : Set` is outside the section: no `Pi`.
        assert_eq!(sig_pi_count(&mut st, &ds, "Ty"), Some(0));
        // `f : A` is inside it: stored as `(A : Set) → A`.
        assert_eq!(
            sig_pi_count(&mut st, &ds, "f"),
            Some(1),
            "`f` must be abstracted over `P`'s telescope"
        );
    }

    /// A *nested* section's telescope is cumulative — `addSection` stores
    /// `getContextTelescope`, not the binders of the header — so a definition
    /// two modules deep is abstracted over both.
    #[test]
    fn a_nested_section_abstracts_over_both_telescopes() {
        let (mut st, ds) = accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}module Q (B : Set) where\n\
            \u{20}\u{20}\u{20}\u{20}postulate p : A → B\n",
        );
        assert_eq!(st.section_count(), 3, "the top-level `M`, `P` and `P.Q`");
        assert_eq!(
            sig_pi_count(&mut st, &ds, "p"),
            Some(3),
            "`(A : Set) (B : Set) → A → B`"
        );
    }

    /// A function *definition* inside a parameterised module keeps its module
    /// parameters in its clause telescope, which is what makes it reduce
    /// correctly from outside.
    #[test]
    fn a_function_in_a_section_gets_the_parameters_in_its_clause_telescope() {
        let (mut st, ds) = accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}id' : A → A\n\
            \u{20}\u{20}id' x = x\n",
        );
        assert_eq!(sig_pi_count(&mut st, &ds, "id'"), Some(2), "`(A : Set) → A → A`");
        let q = find_name(&ds, "id'").expect("in the fixture");
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).expect("reached the signature");
        let Defn::Function(f) = &st.definition(did).unwrap().the_def else {
            panic!("id' is a function");
        };
        let [c] = &*f.clauses else {
            panic!("one clause")
        };
        assert_eq!(c.tel.len(), 2, "clauseTel = (A : Set) (x : A)");
        assert_eq!(
            c.named_pats.len(),
            2,
            "the module parameter is a leading variable pattern"
        );
    }

    /// A `data` definition under module parameters records the module's
    /// parameters in `dataPars` and in every constructor's `conPars`.
    ///
    /// The counts are the whole game.  `dataPars` is what
    /// `Rules/LHS.hs` splits the target's spine at, and `conPars` is what
    /// `inferHead`'s `applyE u . drop n` drops; a count that missed `Γ` would
    /// leave the module parameters in the constructor's spine and mistake the
    /// first *real* argument for a parameter.
    #[test]
    fn a_data_definition_under_module_parameters_counts_them_as_parameters() {
        let (mut st, ds) = accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}data Box : Set where\n\
            \u{20}\u{20}\u{20}\u{20}box : A → Box\n",
        );
        assert_eq!(defn_kind(&mut st, &ds, "Box"), Some("Datatype"));
        assert_eq!(defn_kind(&mut st, &ds, "box"), Some("Constructor"));

        let pars = |st: &mut TCState, s: &str| -> Option<u32> {
            let q = find_name(&ds, s)?;
            let qid = st.terms.intern_qname(q);
            let did = st.def_id(qid)?;
            match &st.definition(did)?.the_def {
                Defn::Datatype(d) => Some(d.n_pars),
                Defn::Constructor(c) => Some(c.n_pars),
                _ => None,
            }
        };
        // `Box` has no parameters of its own, so its only one is `A`.
        assert_eq!(pars(&mut st, "Box"), Some(1));
        assert_eq!(pars(&mut st, "box"), Some(1));
        // `Box : (A : Set) → Set` and `box : {A : Set} → A → Box A`.
        assert_eq!(sig_pi_count(&mut st, &ds, "Box"), Some(1));
        assert_eq!(sig_pi_count(&mut st, &ds, "box"), Some(2));
    }

    /// Positivity still runs, and still rejects, under module parameters.
    ///
    /// The positivity checker reads `dataPars` and the constructors out of the
    /// signature, where they are now *absolute*.  If the `+ size Γ` on
    /// `dataPars` were missing, the graph would be built over the wrong
    /// arguments and a negative occurrence could go unseen — a wrong accept of
    /// an inconsistent data type.  `agda` 2.9.0 reports `[NotStrictlyPositive]`
    /// for this fixture and so does the binary.
    #[test]
    fn positivity_still_rejects_a_negative_occurrence_under_module_parameters() {
        let ws = records(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}data Bad : Set where\n\
            \u{20}\u{20}\u{20}\u{20}mk : (Bad → A) → Bad\n",
        );
        assert_eq!(ws, ["NotStrictlyPositive"]);
    }

    /// A constructor's module parameters are applied at a *use* site, and the
    /// named implicit that proves it.
    ///
    /// `test/Succeed/Issue2018.agda` in one fixture.  `c`'s absolute type is
    /// `{A : Set} {E : Set} → D A E` — the module's parameter first, hidden by
    /// `addConstant`'s `Constructor{}` arm — and `instantiateDef` has to strip
    /// the first one *here*, inside the module, or `{E = B}` matches nothing
    /// and `{A = B}` matches the wrong binder.
    ///
    /// # This is the test that caught the `fresh_qmodule` deviation
    ///
    /// A constructor's `qnameModule` is the **datatype module**, so
    /// `freeVarsToApply` looks for a section under that name and not under the
    /// enclosing module's.  `Rules/Data.hs` registers it with `addSection
    /// (qnameToMName name)` — but this port's scope checker builds the
    /// datatype module with a *fresh* `Name` (`ScopeM::fresh_qmodule`) where
    /// upstream reuses the data type's own (`qnameToMName x'`), so the two
    /// compare unequal and the lookup missed.  The symptom was not a crash: `c`
    /// simply kept its module parameter in the spine, which is invisible
    /// whenever that parameter is inferable.  Only a *named* implicit makes it
    /// observable, which is why this fixture is written with one.
    #[test]
    fn a_constructor_in_a_parameterised_module_is_instantiated_at_its_use_site() {
        // `agda` 2.9.0 accepts this.
        accepts(
            "module M where\n\
             module P {A : Set} where\n\
            \u{20}\u{20}data D {E : Set} : Set where\n\
            \u{20}\u{20}\u{20}\u{20}c : D\n\
            \u{20}\u{20}test-c : (B : Set) → D {E = B}\n\
            \u{20}\u{20}test-c B = c {E = B}\n",
        );
        // …and rejects this: `A` is the *module's* binder, and after
        // `instantiateDef` it is not a name `c` accepts.  `agda` reports
        // `[WrongNamedArgument]`.  Before the fix this was accepted, and `c`
        // came out applied to the wrong parameter.
        let e = rejects(
            "module M where\n\
             module P {A : Set} where\n\
            \u{20}\u{20}data D {E : Set} : Set where\n\
            \u{20}\u{20}\u{20}\u{20}c : D\n\
            \u{20}\u{20}test-c : (B : Set) → D {E = B}\n\
            \u{20}\u{20}test-c B = c {A = B}\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A `record` under module parameters: `recTel`, `conPars` and
    /// `projIndex` all account for them.
    ///
    /// `RecordData` has no `recPars` field — `positivity/check.rs` recovers
    /// the count as `recTel.len() - recFields.len()` — so prepending Γ to
    /// `recTel` *is* `Abstract Record`'s `recPars = np + size tel`, and the
    /// assertion on `tel.len()` below is the assertion on `recPars`.
    ///
    /// `projIndex` is asserted here because nothing else can: `A.Proj`
    /// elaboration is `NotImplemented`, so no source-level projection
    /// application reaches it and the corpus cannot exercise it.
    #[test]
    fn a_record_under_module_parameters_counts_them_everywhere() {
        let (mut st, ds) = accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}record Pair (B : Set) : Set where\n\
            \u{20}\u{20}\u{20}\u{20}constructor mk\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : B\n",
        );
        let q = find_name(&ds, "Pair").expect("in the fixture");
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).expect("reached the signature");
        // The constructor and the fields are reached through the `Defn`
        // itself: `find_name` walks the *abstract syntax*, and a record's
        // constructor is not an `A.Declaration` there.
        let (con_head, fields, n_tel, n_fields) = {
            let Defn::Record(r) = &st.definition(did).unwrap().the_def else {
                panic!("Pair is a record");
            };
            (
                r.con_head,
                r.fields.clone(),
                r.tel.len(),
                r.fields.len(),
            )
        };
        // `recTel = (A : Set) (B : Set) (fst : A) (snd : B)`, i.e. `recPars = 2`
        // by this port's `recTel.len() - recFields.len()` recovery.
        assert_eq!(n_fields, 2);
        assert_eq!(n_tel, 4, "Γ ++ params ++ fields");

        // `mk : {A : Set} {B : Set} → A → B → Pair A B`, `conPars = 2`.
        let cqid = st.terms.con_head(con_head).name;
        let cdid = st.def_id(cqid).expect("mk reached the signature");
        let Defn::Constructor(c) = &st.definition(cdid).unwrap().the_def else {
            panic!("mk is a constructor");
        };
        assert_eq!(c.n_pars, 2, "`A` and `B`");
        assert_eq!(c.arity, 2, "two fields");

        // `fst : {A : Set} {B : Set} (r : Pair A B) → A`, `projIndex = 3`.
        let pqid = fields[0].thing;
        let pdid = st.def_id(pqid).expect("fst reached the signature");
        let Defn::Function(f) = &st.definition(pdid).unwrap().the_def else {
            panic!("fst is a projection");
        };
        let proj = f.projection.as_ref().expect("fst has a Projection");
        assert_eq!(
            proj.index, 3,
            "size Γ + size params + 1, i.e. the arguments before the record value"
        );
        let pty = st.definition(pdid).unwrap().ty.get();
        let (ptel, _) = crate::telescope::tele_view(&mut st.terms, pty);
        assert_eq!(ptel.len(), 3, "two hidden parameters and the record value");
    }

    /// Mutually recursive data types inside a parameterised module, and a data
    /// type in a nested module referring to one from its parent.
    ///
    /// The first checks that `addSection (qnameToMName name)` and the
    /// `instantiateDef` at the head of `checkDataDef` compose with a mutual
    /// block — each type's section is added once, and `check_mutual`'s
    /// rollback must not leave one behind.  The second checks that a
    /// constructor's argument may be a data type from a *different* section,
    /// whose parameters `freeVarsToApply` supplies from the common parent.
    /// `agda` 2.9.0 accepts both.
    #[test]
    fn mutual_and_nested_data_types_under_module_parameters_check() {
        accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}mutual\n\
            \u{20}\u{20}\u{20}\u{20}data Tree : Set where\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}node : A → Forest → Tree\n\
            \u{20}\u{20}\u{20}\u{20}data Forest : Set where\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}nil  : Forest\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}cons : Tree → Forest → Forest\n",
        );
        accepts(
            "module M where\n\
             module P (A : Set) where\n\
            \u{20}\u{20}data Box : Set where\n\
            \u{20}\u{20}\u{20}\u{20}box : A → Box\n\
            \u{20}\u{20}module Q (B : Set) where\n\
            \u{20}\u{20}\u{20}\u{20}data Pair : Set where\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}pr : Box → B → Pair\n",
        );
    }

    /// An *indexed* data type inside a parameterised module.  The index
    /// telescope has to be separated from the parameters at `npars`, and
    /// `npars` is now `size Γ + size params`; getting it wrong turns `A` into
    /// an index or `n` into a parameter, either of which changes what
    /// `Rules/LHS.hs` may unify.
    #[test]
    fn an_indexed_data_type_under_module_parameters_keeps_its_indices() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
            \u{20}\u{20}suc  : Nat → Nat\n\
             module P (A : Set) where\n\
            \u{20}\u{20}data Fin : Nat → Set where\n\
            \u{20}\u{20}\u{20}\u{20}fz : (n : Nat) → A → Fin (suc n)\n",
        );
        let q = find_name(&ds, "Fin").expect("in the fixture");
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).expect("reached the signature");
        let Defn::Datatype(d) = &st.definition(did).unwrap().the_def else {
            panic!("Fin is a data type");
        };
        assert_eq!(d.n_pars, 1, "`A` is the only parameter");
        assert_eq!(d.n_ixs, 1, "`Nat` is the only index");
    }

    #[test]
    fn a_record_definition_reaches_check_rec_def() {
        let (mut st, ds) = accepts(
            "module M where\n\
             record Pair (A B : Set) : Set where\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}fst : A\n\
            \u{20}\u{20}\u{20}\u{20}snd : B\n",
        );
        assert_eq!(defn_kind(&mut st, &ds, "Pair"), Some("Record"));
        assert_eq!(defn_kind(&mut st, &ds, "fst"), Some("Function"));
    }

    /// A data type defined *after* another one can use it: the wiring has to
    /// leave the first definition in the signature, not roll it back.
    #[test]
    fn a_later_declaration_sees_an_earlier_data_definition() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
            \u{20}\u{20}suc  : Nat → Nat\n\
             data Vec (A : Set) : Nat → Set where\n\
            \u{20}\u{20}nil  : Vec A zero\n\
            \u{20}\u{20}cons : (n : Nat) → A → Vec A n → Vec A (suc n)\n",
        );
        assert_eq!(defn_kind(&mut st, &ds, "Vec"), Some("Datatype"));
    }

    /// `checkProjs`'s fall-through: a declaration after the last field is
    /// handed back to [`check_decl`], not skipped.  The measuring driver in
    /// `rules/data/tests.rs` passes `|_, _| Ok(())` there, which is exactly the
    /// silent accept this module forbids.
    #[test]
    fn a_declaration_after_the_last_field_is_handed_to_check_decl() {
        // A `data` inside a record body is a declaration `check_decl` can
        // reach; if the callback were a skip, `D` would never be defined.
        let src = "module M where\n\
                   record R : Set₁ where\n\
                  \u{20}\u{20}field\n\
                  \u{20}\u{20}\u{20}\u{20}f : Set\n\
                  \u{20}\u{20}postulate A : Set\n";
        let (mut st, ds, e) = run(src);
        // Whatever the verdict, it is not "the RecDef arm is unimplemented".
        assert!(
            !matches!(
                e,
                Some(TCErr::NotImplemented(
                    "record definition (Rules/Record.hs checkRecDef)"
                ))
            ),
            "the RecDef arm is still unwired"
        );
        // And it is not a silent skip either: either `A` is in the signature
        // or the whole declaration was rejected.
        assert!(
            e.is_some() || defn_kind(&mut st, &ds, "A").is_some(),
            "the trailing `postulate` was neither checked nor reported"
        );
    }

    /* ---- soundness ----------------------------------------------------- */

    #[test]
    fn a_constructor_that_does_not_target_its_data_type_is_rejected() {
        let e = rejects(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
             data D : Set where\n\
            \u{20}\u{20}c : Nat\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// The undo scope on [`check_data_def`].  `data::check_data_def` registers
    /// the type as a `Datatype` with **no constructors** before it checks any
    /// of them, because `constructs` has to find it in the signature.  Without
    /// the scope a failure leaves that behind — and a `Datatype` with no
    /// constructors is an empty type, i.e. a licence to prove anything.
    #[test]
    fn a_failed_data_definition_leaves_no_partial_datatype_behind() {
        let (mut st, ds, e) = run(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
             data D : Set where\n\
            \u{20}\u{20}c : Nat\n",
        );
        assert!(e.is_some(), "WRONG ACCEPT");
        assert_ne!(
            defn_kind(&mut st, &ds, "D"),
            Some("Datatype"),
            "a half-built Datatype survived the failure"
        );
    }

    /// The inverse of the test this replaces.
    ///
    /// `data.rs`/`record.rs` used to emit one warning per definition saying
    /// the termination checker had not run, and a test here asserted the
    /// wiring did not swallow it.  [`check_termination`] is now that check's
    /// caller, so the warning is gone and the assertion is reversed: nothing
    /// may claim termination went unchecked.
    ///
    /// Deleting the old test rather than reversing it would have left no
    /// evidence either way, which is the failure mode the old test existed to
    /// prevent.
    #[test]
    fn nothing_claims_the_termination_check_did_not_run() {
        let (st, _ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n",
        );
        let ws: Vec<&str> = st.warnings().iter().map(|w| &*w.message).collect();
        assert!(
            !ws.iter().any(|w| w.contains("termination")),
            "a warning still says the termination checker has not run: {ws:?}"
        );
    }

    /// Termination runs on real source, and a recursive function with no
    /// descent is rejected as a `TerminationIssue` — exit 42 with the tag the
    /// goldens carry, not exit 86.
    ///
    /// This is the end-to-end evidence that the pass is wired: parser, scope
    /// checker, `rules::def`, `mutual_checks`, `term_mutual`.
    #[test]
    fn a_looping_function_is_a_termination_error_end_to_end() {
        let ws = records(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
            \u{20}\u{20}suc : Nat -> Nat\n\
             loop : Nat -> Nat\n\
             loop x = loop x\n",
        );
        assert_eq!(ws, ["TerminationIssue"]);
    }

    /// An unwrapped `A.FunDef` — one the nicifier did not put in an
    /// `A.Mutual` — still reaches [`mutual_checks`].
    ///
    /// This is the arm in [`check_decl`] that wraps a bare `FunDef` in a block
    /// of its own.  Without it a top-level function would land with
    /// `funTerminates = None` and never be analysed, which is precisely the
    /// wrong accept `rules::def`'s old guard existed to prevent.  The evidence
    /// is that the verdict was *written*: `None` would mean nobody looked.
    #[test]
    fn a_bare_fun_def_still_gets_its_termination_verdict() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
             id2 : Nat -> Nat\n\
             id2 x = x\n",
        );
        let q = find_name(&ds, "id2").expect("id2 is declared");
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).expect("id2 is in the signature");
        let Defn::Function(f) = &st.definition(did).unwrap().the_def else {
            panic!("id2 is a function")
        };
        assert_eq!(
            f.terminates,
            Some(true),
            "a bare FunDef never reached mutual_checks: its termination was \
             neither checked nor claimed"
        );
    }

    /// The `mutual_block` half of the interface contract:
    /// `data::add_definition` reads `env.cold.mutual_block` and mints a fresh
    /// block when it is `None`, so `check_mutual` has to set it or every
    /// definition in a `mutual` block lands in a block of its own.
    #[test]
    fn check_mutual_puts_every_definition_in_one_block() {
        let (mut st, ds) = accepts(
            "module M where\n\
             mutual\n\
            \u{20}\u{20}data A : Set where\n\
            \u{20}\u{20}\u{20}\u{20}a : A\n\
            \u{20}\u{20}data B : Set where\n\
            \u{20}\u{20}\u{20}\u{20}b : B\n",
        );
        let ma = block_of(&mut st, &ds, "A");
        let mb = block_of(&mut st, &ds, "B");
        assert_eq!(ma, mb, "A and B landed in different mutual blocks");
    }

    fn block_of(
        st: &mut TCState,
        ds: &[a::Declaration],
        s: &str,
    ) -> crate::monad::state::MutualId {
        let q = find_name(ds, s).unwrap_or_else(|| panic!("{s} is declared"));
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).unwrap_or_else(|| panic!("{s} is in the signature"));
        st.definition(did).unwrap().mutual
    }

    /* ---- Fail/Issue5920a and Fail/Issue5920b -------------------------- */

    /* ---- mutualChecks: positivity ------------------------------------- */

    /// The check this whole wiring exists for.  Before `mutual_checks` ran,
    /// `check_decls` returned `Ok(())` for this module: a data type whose
    /// constructor takes `Bad → Bad` is not strictly positive, and a
    /// non-positive data type is a fixed point of `X → X`, i.e. a licence to
    /// build a looping term of any type.
    #[test]
    fn a_negative_occurrence_is_rejected() {
        let ws = records(
            "module M where\n\
             data Bad : Set where\n\
            \u{20}\u{20}c : (Bad → Bad) → Bad\n",
        );
        assert_eq!(ws, ["NotStrictlyPositive"]);
    }

    /// `test/Fail/NotStrictlyPositiveInMutual.agda`'s shape, and the reason
    /// [`check_positivity`] takes a *block* rather than a definition.  Neither
    /// `A` nor `B` mentions itself; the negative occurrence only exists round
    /// the cycle, so a per-definition call would accept both halves.
    #[test]
    fn a_negative_cycle_through_a_mutual_block_is_rejected() {
        let ws = records(
            "module M where\n\
             mutual\n\
            \u{20}\u{20}data A : Set where\n\
            \u{20}\u{20}\u{20}\u{20}a : (B → A) → A\n\
            \u{20}\u{20}data B : Set where\n\
            \u{20}\u{20}\u{20}\u{20}b : A → B\n",
        );
        // The loop goes on after the first, so both types of the cycle are
        // reported, as in `Fail/NotStrictlyPositiveInMutual.err`.
        assert_eq!(ws, ["NotStrictlyPositive", "NotStrictlyPositive"]);
    }

    /// The `setArgOccurrences` half.  `Rose` occurs in itself only through
    /// `List`'s *parameter*, so the verdict depends on `List`'s recorded
    /// argument occurrences.  With `defArgOccurrences` left empty every
    /// argument reads back `Mixed` and this is rejected — which is what
    /// `check_strictly_positive` alone would have done.
    #[test]
    fn a_data_type_nested_in_an_earlier_one_is_accepted() {
        let (_st, _ds, e) = run(
            "module M where\n\
             data List (A : Set) : Set where\n\
            \u{20}\u{20}nil : List A\n\
            \u{20}\u{20}cons : A → List A → List A\n\
             data Rose : Set where\n\
            \u{20}\u{20}node : List Rose → Rose\n",
        );
        assert!(e.is_none(), "expected acceptance, got {e:?}");
    }

    /// `checkInduction`: a recursive record must declare itself `inductive`
    /// or `coinductive`.  Upstream's `RecursiveRecordNeedsInductivity` is an
    /// `errorWarnings` member, so this is a rejection, not a warning.
    ///
    /// `no-eta-equality` is load-bearing: without it, Agda 2.9.0 raises
    /// `[UnguardedEtaRecord]` first (`unguardedRecord` runs before
    /// `checkInduction`), which the test below pins.  This input is the shape of
    /// `test/Succeed/Issue1760a`, whose golden is exactly this error.
    #[test]
    fn a_recursive_record_must_declare_its_inductivity() {
        let e = rejects(
            "module M where\n\
             record R : Set where\n\
            \u{20}\u{20}no-eta-equality\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}f : R\n",
        );
        assert!(
            matches!(
                &e,
                TCErr::TypeError(d)
                    if matches!(d.kind, TypeError::RecursiveRecordNeedsInductivity(_))
            ),
            "got {e:?}"
        );
    }

    /// `unguardedRecord` as of Agda 2.9.0 (PR #8533): a recursive record with an
    /// unguarded occurrence and eta left at its default is a hard error.
    ///
    /// Measured against the reference binary 2026-09-26: `agda` 2.9.0 prints
    /// `error: [UnguardedEtaRecord]` for this exact input.  The pre-2.9
    /// behaviour — silently switch eta off — made `test/Fail/UnguardedEtaRecord`
    /// exit 0.
    #[test]
    fn an_unguarded_eta_record_is_rejected() {
        let e = rejects(
            "module M where\n\
             record R : Set where\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}f : R\n",
        );
        assert!(
            matches!(
                &e,
                TCErr::TypeError(d) if matches!(d.kind, TypeError::UnguardedEtaRecord(_))
            ),
            "got {e:?}"
        );
    }

    /// A non-recursive record is not touched by the ladder.
    #[test]
    fn a_non_recursive_record_needs_no_inductivity() {
        let (_st, _ds, e) = run(
            "module M where\n\
             record R : Set₁ where\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}f : Set\n",
        );
        assert!(e.is_none(), "expected acceptance, got {e:?}");
    }

    /// `setMutual`.  `DatatypeData::mutual` used to stay `None` forever,
    /// which is what made a per-definition positivity call look plausible.
    #[test]
    fn check_mutual_records_the_block_on_each_definition() {
        let (mut st, ds) = accepts(
            "module M where\n\
             data Nat : Set where\n\
            \u{20}\u{20}zero : Nat\n\
            \u{20}\u{20}suc  : Nat → Nat\n",
        );
        let q = find_name(&ds, "Nat").expect("Nat is declared");
        let qid = st.terms.intern_qname(q);
        let did = st.def_id(qid).expect("Nat is in the signature");
        let Defn::Datatype(d) = &st.definition(did).expect("decoded").the_def else {
            panic!("Nat is not a Datatype")
        };
        // `Nat` is recursive, so its SCC is itself — not `None`, and not empty.
        assert_eq!(d.mutual.as_deref(), Some(&[qid][..]), "dataMutual was not set");
    }

    /// A definition the front end did *not* wrap in an `A.Mutual` still gets
    /// a block and still gets checked.  Upstream asserts this case away with
    /// `__IMPOSSIBLE__`; [`check_decl`] makes it true instead.
    #[test]
    fn an_unwrapped_data_definition_still_reaches_the_positivity_check() {
        // Hand the driver the `A.DataDef` with the enclosing `A.Mutual`
        // stripped off, which is exactly the shape the assertion assumes
        // cannot happen.
        let decls = crate::rules::tests::front_end(
            "module M where\n\
             data Bad : Set where\n\
            \u{20}\u{20}c : (Bad → Bad) → Bad\n",
        )
        .expect("parses and scope-checks");
        let flat = unwrap_mutuals(&decls);
        assert!(
            has_bare_data_def(&flat),
            "the test did not actually find a DataDef to unwrap"
        );
        let mut st = TCState::new();
        let e = {
            let mut tc = Tc::new(&mut st);
            check_decls(&mut tc, &flat).err()
        };
        assert!(e.is_none(), "an error warning is recorded, not raised: {e:?}");
        assert_eq!(
            recorded_in(&st),
            ["NotStrictlyPositive"],
            "an unwrapped data definition was accepted"
        );
    }

    /// Is there an `A.DataDef` with no `A.Mutual` between it and the root?
    fn has_bare_data_def(ds: &[a::Declaration]) -> bool {
        ds.iter().any(|d| match d {
            a::Declaration::DataDef(_) => true,
            a::Declaration::Section(sec) => has_bare_data_def(&sec.decls),
            _ => false,
        })
    }

    /// Strip every `A.Mutual` wrapper, keeping the declarations in order.
    fn unwrap_mutuals(ds: &[a::Declaration]) -> Vec<a::Declaration> {
        let mut out = Vec::new();
        for d in ds {
            match d {
                a::Declaration::Mutual(m) => {
                    out.extend(unwrap_mutuals(&m.decls.clone().into_vec()))
                }
                a::Declaration::ScopedDecl(sd) => {
                    out.extend(unwrap_mutuals(&sd.decls.clone().into_vec()))
                }
                a::Declaration::Section(sec) => {
                    let mut sec = sec.clone();
                    sec.decls = unwrap_mutuals(&sec.decls).into();
                    out.push(a::Declaration::Section(sec));
                }
                _ => out.push(d.clone()),
            }
        }
        out
    }

    /// `test/Fail/Issue5920b.agda`.  `agda` 2.9.0 rejects it with
    /// `[UnusableAtModality]`: `P c` is not usable at `@ω`, because `c` is an
    /// erased constructor and `d`'s type mentions it in a relevant position.
    ///
    /// This was a **wrong accept** the moment `check_decl` gained its
    /// `A.DataDef` arm, and it is what settled the open question of whether
    /// `check_constructor_go` threading the constructor's quantity through was
    /// enough on its own.  It was not: `usableMod`'s `Con` case read no
    /// modality at all.  See [`crate::rules::data::usable_at_modality`].
    #[test]
    fn an_erased_constructor_may_not_be_used_relevantly_in_a_data_index() {
        let e = rejects_without_k(
            "module M where\n\
             data D : Set where\n\
            \u{20}\u{20}@0 c : D\n\
             data P : D → Set where\n\
            \u{20}\u{20}d : P c\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `test/Fail/Issue5920a.agda`: the same datum through a record field.
    #[test]
    fn an_erased_constructor_may_not_be_used_relevantly_in_a_record_field() {
        let e = rejects_without_k(
            "module M where\n\
             data D : Set where\n\
            \u{20}\u{20}@0 c : D\n\
             data P (x : D) : Set where\n\
             record R : Set where\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}f : P c\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /* ------------------------------------------------------------------ */
    /* checkSectionApplication / applySection                             */
    /* ------------------------------------------------------------------ */
    //
    // # Why these are *pairs*
    //
    // A module copy made with the wrong argument still typechecks: it is a
    // well-formed definition of something else.  So every accept below is
    // paired with the same fixture pointed at the *other* postulate, and the
    // pair is what proves the copy carries the argument it should.  `P.K Ty
    // Ty2` has to unfold to `Ty` and not to `Ty2`.
    //
    // Every one of the 13 pairs was run against the `agda` 2.9.0 on `PATH`
    // before it was written down: each `accepts` exits 0 and each `rejects`
    // exits 42.  The reference's error names, in order, are
    //
    //   UnequalTypes ×10, ModuleArityMismatch, ShouldBeASort, NotInScope
    //
    // — this port agrees on all but `ShouldBeASort`, where it reports
    // `UnequalTypes` for the under-applied copy (a rejection for a related
    // reason; see `a_partially_applied_copy_still_needs_its_argument`).

    /// The prelude every pair shares: two distinguishable closed types.
    const TWO: &str = "module M where\npostulate Ty Ty2 : Set\n";

    /// **The `fresh_qmodule` deviation, closed.**
    ///
    /// A data type's constructors must live in `qnameToMName D` — the module
    /// whose last component *is* `D`'s own `Name`, `NameId` and all.  The scope
    /// checker used to build that module with `ScopeM::fresh_qmodule`, which
    /// mints a fresh `Name`; since `Name`'s `Eq` is `NameId` equality, the two
    /// modules printed identically and compared unequal, `freeVarsToApply` on
    /// a constructor looked up a section that was not there and answered `[]`,
    /// and the constructor silently kept its module parameters in the spine.
    ///
    /// `rules/data.rs` and `rules/record.rs` work around it by registering the
    /// section under *both* spellings.  This asserts there is only one
    /// spelling, so that the work-around can be deleted and so that a
    /// regression in `concrete_to_abstract::check_data_or_rec_sig` fails here
    /// rather than silently.
    #[test]
    fn a_constructors_module_is_qname_to_mname_of_its_data_type() {
        let (_st, ds) = accepts(
            "module M where\n\
             postulate Ty : Set\n\
             data D : Set where\n\
            \u{20}\u{20}c : D\n\
             record R : Set where\n\
            \u{20}\u{20}field un : Ty\n",
        );
        for (ty, con) in [("D", "c"), ("R", "un")] {
            let t = find_name(&ds, ty).expect("in the fixture");
            let c = find_name(&ds, con).expect("in the fixture");
            assert_eq!(
                c.module_name,
                t.to_mname(),
                "{con} must live in qnameToMName {ty}"
            );
        }
    }

    /// A copied function computes to the argument it was given, and to no
    /// other.  `P' = P Ty Ty2` makes `P'.K` unfold to `Ty`.
    #[test]
    fn a_copied_definition_carries_the_argument_it_was_given() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A B : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 module P\u{2032} = P Ty Ty2\n\
                 f : P\u{2032}.K \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A copied `data` type *and* its copied constructor.  This is the pair
    /// that needs three separate things to be right at once: `closeConstructors`
    /// has to copy `box` along with `Box`, `copyDef` has to decrement
    /// `conPars`, and the copy of `Box` has to *reduce* to `P.Box Ty` or the
    /// conversion checker sees two unrelated rigid heads.
    #[test]
    fn a_copied_data_type_and_its_constructor_agree_with_the_argument() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}data Box : Set where\n\
                \u{20}\u{20}\u{20}\u{20}box : A \u{2192} Box\n\
                 module P\u{2032} = P Ty\n\
                 f : {t} \u{2192} P\u{2032}.Box\n\
                 f a = P\u{2032}.box a\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A **partial** application: `Q = P Ty` leaves `B` open, so `Q.K` takes
    /// it as an argument and `Q.K Ty2` still unfolds to `Ty`.
    ///
    /// This is the eta-expansion — `aTel`, `etaArgs` and the new section all
    /// at once.  Without the `etaArgs` the copy would be a definition of `P.K
    /// Ty` with `B` quantified and never passed, i.e. a dangling de Bruijn
    /// index.
    #[test]
    fn a_partially_applied_copy_re_abstracts_the_remaining_parameter() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A B : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 module Q = P Ty\n\
                 f : Q.K Ty2 \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `checkModuleArity`: one argument too many.
    ///
    /// `agda` 2.9.0 reports `[ModuleArityMismatch]`; so does this, which is
    /// the whole reason [`check_module_arity`] exists as a separate pass —
    /// the spine checker would report `CannotApply` instead.
    #[test]
    fn too_many_arguments_to_a_module_application_is_an_arity_mismatch() {
        let e = rejects(
            "module M where\n\
             postulate Ty Ty2 : Set\n\
             module P (A B : Set) where\n\
            \u{20}\u{20}K : Set\n\
            \u{20}\u{20}K = A\n\
             module P\u{2032} = P Ty Ty2 Ty\n",
        );
        let TCErr::TypeError(d) = &e else {
            panic!("got {e:?}")
        };
        assert!(
            matches!(d.kind, TypeError::ModuleArityMismatch(_)),
            "got {:?}",
            d.kind
        );
    }

    /// The residual parameter of a partial application is *not* silently
    /// supplied: `Q.K` alone is a function, not a type.
    ///
    /// `agda` 2.9.0 says `[ShouldBeASort]`; this port says `[UnequalTypes]`,
    /// because its `isType_` compares against a sort meta rather than
    /// reporting the shape first.  Both reject, and rejecting is the property
    /// this pair exists for — an accept here would mean the copy had lost a
    /// parameter.
    #[test]
    fn a_partially_applied_copy_still_needs_its_argument() {
        accepts(
            "module M where\n\
             postulate Ty : Set\n\
             module P (A B : Set) where\n\
            \u{20}\u{20}K : Set\n\
            \u{20}\u{20}K = A\n\
             module Q = P Ty\n\
             f : Q.K Ty \u{2192} Ty\n\
             f x = x\n",
        );
        let e = rejects(
            "module M where\n\
             postulate Ty : Set\n\
             module P (A B : Set) where\n\
            \u{20}\u{20}K : Set\n\
            \u{20}\u{20}K = A\n\
             module Q = P Ty\n\
             f : Q.K \u{2192} Ty\n\
             f x = x\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `open P Ty` — the anonymous module application `module _ = P Ty`
    /// followed by an `open`.  The copies land in a module named `_`, so this
    /// also pins that `strip_no_names` and `qnameModule` still agree.
    #[test]
    fn an_anonymous_module_application_copies_into_scope() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 open P Ty\n\
                 f : K \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A copy of a copy.  `R = Q Ty2` reads the section `applySection` created
    /// for `Q`, so this is the test that the sections written by one
    /// application are correct input to the next.  `K = B`, so `R.K` must be
    /// `Ty2`.
    #[test]
    fn a_copy_of_a_copy_reads_the_first_applications_sections() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A B : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = B\n\
                 module Q = P Ty\n\
                 module R = Q Ty2\n\
                 f : R.K \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty2"));
        let e = rejects(&src("Ty"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `copySec`: a *nested* module is copied too, keeping its own parameter.
    ///
    /// `argsToUse` has to answer `1` for `P.N`'s module — the size of the
    /// section of the common parent `P` — so that `N`'s own `B` survives into
    /// `P'.N`'s telescope.  Answer `2` and `P'.N.K` would take no argument;
    /// answer `0` and it would take two.
    #[test]
    fn a_nested_module_is_copied_with_its_own_parameter() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}module N (B : Set) where\n\
                \u{20}\u{20}\u{20}\u{20}K : Set\n\
                \u{20}\u{20}\u{20}\u{20}K = A\n\
                 module P\u{2032} = P Ty\n\
                 f : P\u{2032}.N.K Ty2 \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A module application *inside* a parameterised module: the new section
    /// is `ctxTel ++ aTel`, so `Outer.P'.K` takes `Outer`'s parameter.
    #[test]
    fn a_module_application_under_module_parameters_keeps_them() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 module Outer (C : Set) where\n\
                \u{20}\u{20}module P\u{2032} = P C\n\
                 f : Outer.P\u{2032}.K Ty \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `using` restricts what the scope checker puts in `renNames`, so `L` is
    /// not copied and `P'.L` does not resolve.  The accept half proves the
    /// restriction did not also lose `K`.
    ///
    /// The reject half is a *scope* error — `agda` 2.9.0 also says
    /// `[NotInScope]` — so it is asserted against the front end rather than
    /// against `check_decls`, which never sees the file.
    #[test]
    fn a_using_directive_restricts_what_is_copied() {
        let src = |n: &str| {
            format!(
                "module M where\n\
                 postulate Ty : Set\n\
                 module P (A : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                \u{20}\u{20}L : Set\n\
                \u{20}\u{20}L = A\n\
                 module P\u{2032} = P Ty using (K)\n\
                 f : P\u{2032}.{n} \u{2192} Ty\n\
                 f x = x\n"
            )
        };
        accepts(&src("K"));
        let e = crate::rules::tests::front_end(&src("L"))
            .expect_err("P\u{2032}.L is not in scope");
        assert!(e.contains("NotInScope"), "got {e}");
    }

    /// A hidden module parameter, supplied with braces.  `copyDef`'s `zipWith
    /// setHiding hidings ts` (#3083) is what keeps the argument hidden in the
    /// copy's own type.
    #[test]
    fn a_hidden_module_parameter_is_copied_hidden() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P {{A : Set}} where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 module P\u{2032} = P {{Ty}}\n\
                 f : P\u{2032}.K \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// The macro's *own* telescope (`ptel`): `module Q (X : Set) = P X`.
    ///
    /// The scope checker used to drop this telescope, which left `X` in the
    /// argument `P X` bound by nothing; see
    /// `concrete_to_abstract::check_module_macro_`.
    #[test]
    fn the_module_macros_own_telescope_binds_its_arguments() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}K : Set\n\
                \u{20}\u{20}K = A\n\
                 module Q (X : Set) = P X\n\
                 f : Q.K Ty \u{2192} {t}\n\
                 f x = x\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A copied `record`: the copy of the type and the copy of its
    /// constructor follow the argument.
    ///
    /// The field is *not* exercised through a projection application, because
    /// `Rules/Application.hs`'s `checkProjApp` is not ported at all — see
    /// `application::infer_head`'s `A.Proj` arm — so `P'.R.un r` exits 86 for
    /// a reason that has nothing to do with copying.  What this does pin is
    /// `copyDef`'s `Record` arm: `recTel` applied to `ts'`, `recConHead`
    /// renamed, and `closeConstructors` pulling `mk` in.
    #[test]
    fn a_copied_record_type_and_constructor_agree_with_the_argument() {
        let src = |t: &str| {
            format!(
                "{TWO}\
                 module P (A : Set) where\n\
                \u{20}\u{20}record R : Set where\n\
                \u{20}\u{20}\u{20}\u{20}constructor mk\n\
                \u{20}\u{20}\u{20}\u{20}field\n\
                \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}un : A\n\
                 module P\u{2032} = P Ty\n\
                 f : {t} \u{2192} P\u{2032}.R\n\
                 f a = P\u{2032}.mk a\n"
            )
        };
        accepts(&src("Ty"));
        let e = rejects(&src("Ty2"));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A copied definition is marked `defCopy`, is a `Function` with one
    /// clause, and the copy of a `data` type stays a `Datatype`.
    ///
    /// The shape matters and is not implied by the pairs above: representing a
    /// copied data type as a function would make all of them pass while
    /// leaving `Defn::Constructor::data_name` pointing at something that is
    /// not a data type, which the coverage checker reads.
    #[test]
    fn a_copy_keeps_its_kind_and_is_marked_a_copy() {
        let (st, ds) = accepts(
            "module M where\n\
             postulate Ty : Set\n\
             module P (A : Set) where\n\
            \u{20}\u{20}K : Set\n\
            \u{20}\u{20}K = A\n\
            \u{20}\u{20}data Box : Set where\n\
            \u{20}\u{20}\u{20}\u{20}box : A \u{2192} Box\n\
             module P\u{2032} = P Ty\n",
        );
        // The copies are not in the abstract syntax, so they are found by
        // spelling in the signature rather than by `find_name`.
        let mut kinds: Vec<(String, &'static str, bool)> = Vec::new();
        let raw: Vec<(crate::syntax_internal::QNameId, &'static str, bool)> = st
            .definitions()
            .map(|d| {
                (
                    d.name,
                    match &d.the_def {
                        Defn::Function(_) => "Function",
                        Defn::Datatype(_) => "Datatype",
                        Defn::Constructor(_) => "Constructor",
                        Defn::Record(_) => "Record",
                        _ => "other",
                    },
                    d.copy,
                )
            })
            .collect();
        for (q, k, c) in raw {
            let name = st.terms.qname(q).to_string();
            if !name.starts_with("M.P\u{2032}.") {
                continue;
            }
            kinds.push((name, k, c));
        }
        kinds.sort();
        let names: Vec<&str> = kinds.iter().map(|(_, k, _)| *k).collect();
        assert!(
            kinds.iter().all(|(_, _, c)| *c),
            "every copy carries defCopy: {kinds:?}"
        );
        assert!(
            names.contains(&"Datatype") && names.contains(&"Constructor"),
            "the copies keep their kind: {kinds:?}"
        );
        let _ = ds;
    }
}

/// `checkMaybeAbstractly is` (`Rules/Decl.hs:264`) for an `unquoteDecl` /
/// `unquoteDef`, whose `is` is one `A.DefInfo` per declared name:
///
/// ```haskell
/// checkMaybeAbstractly abs cont = do
///   let k1 = localTC (set lensIsAbstract (anyIsAbstract abs))
///   k2 <- case jointOpacity abs of
///     UniqueOpaque i     -> pure $ localTC (set eCurrentOpaqueId (Just i))
///     NoOpaque           -> pure id
///     DifferentOpaque hs -> __IMPOSSIBLE__
///   k1 (k2 cont)
/// ```
///
/// `anyIsAbstract` is `foldMap` over the `IsAbstract` monoid (abstract if any
/// is), and `jointOpacity` `foldMap` over `JointOpacity` (`Syntax/Common.hs:
/// 3372`): `NoOpaque` is the unit, equal blocks merge, different ones are
/// `DifferentOpaque`, upstream's `__IMPOSSIBLE__` and refused here.  The
/// definitions the unquoted computation then makes read the mode back:
/// `tcDefineFun` builds its `DefInfo` from `lensIsAbstract` and
/// `lensIsOpaque` (`reflection::decls::tc_define_fun`).
fn check_unquote_abstractly<R>(
    tc: &mut Tc<'_>,
    is: &[a::DefInfo],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let abstr = if is.iter().any(|i| i.is_abstract == common::IsAbstract::AbstractDef) {
        crate::monad::state::IsAbstract::AbstractDef
    } else {
        crate::monad::state::IsAbstract::ConcreteDef
    };
    let mut joint: Option<common::OpaqueId> = None;
    for i in is {
        if let common::IsOpaque::OpaqueDef(o) = i.is_opaque {
            match joint {
                None => joint = Some(o),
                Some(j) if j == o => {}
                Some(_) => {
                    return Err(TCErr::NotImplemented(
                        "an unquoteDecl/unquoteDef whose names are in different opaque \
                         blocks (checkMaybeAbstractly's DifferentOpaque, __IMPOSSIBLE__ upstream)",
                    ))
                }
            }
        }
    }
    let run = |tc: &mut Tc<'_>| crate::opacity::with_is_abstract(tc, abstr, k);
    match joint {
        Some(o) => {
            let o = crate::opacity::opaque_index(tc, o)?;
            crate::opacity::with_opaque_id(tc, Some(o), run)
        }
        None => run(tc),
    }
}
