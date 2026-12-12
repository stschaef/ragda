//! The type-checker half of `Agda.Interaction.Highlighting.Generate` and the
//! whole of `Agda.Interaction.Highlighting.FromAbstract`.
//!
//! # What this produces, and for whom
//!
//! Upstream's `Cmd_load` at highlighting level `NonInteractive` prints, in
//! order (`Interaction/Imports.hs:1389-1517`, `TypeChecking/Rules/Decl.hs`):
//!
//! 1. the file's token highlighting;
//! 2. `generateAndPrintSyntaxInfo d Partial` for every top-level declaration,
//!    right after scope checking (`Imports.hs:1430`);
//! 3. `generateAndPrintSyntaxInfo d Full True` at every `highlight_` call
//!    during `checkDecl` (`Decl.hs:415`), with the signature's name kinds *at
//!    that moment* and the not-yet-consumed tokens inside the declaration's
//!    range;
//! 4. the left-over tokens (`Imports.hs:1484`);
//! 5. warning and unsolved-meta highlighting.
//!
//! Points 2 and 3 need the type checker's state, so they are computed here,
//! at upstream's own points, into a [`HighlightLog`] — an interaction-only
//! event log that `agda-cli` hands to the driver.  Each event carries the
//! declaration's range and the `HighlightingInfoBuilder` (the
//! `constructorInfo <> nameInfo` list of range/aspect pairs, in order); the
//! token bookkeeping (`stTokens`, `insideAndOutside`), the conversion to a
//! `RangeMap` and the printing are the driver's
//! (`agda_driver::interaction::highlighting`).
//!
//! # Refusal
//!
//! Anything this port cannot place faithfully sets [`HighlightLog::refused`],
//! and the driver then refuses the *whole* load: nothing partial is ever
//! printed.  The refusals are listed where they are raised: a pre-highlighted
//! expression (`A.Highlighted`, printing only), a dot pattern in a pattern
//! synonym, a field reaching `highlight_`.  An overloaded constructor or projection is highlighted
//! from `stDisambiguatedNames` ([`store_disambiguated_name`],
//! `Generate.hs:337`); only the occurrences upstream stores are recorded
//! (the overloaded ones: for an *unambiguous* name upstream's entry is
//! identical to the `nameInfo` one, so the merge is the same without it).
//!
//! # Deviation from the Haskell original
//!
//! `FromAbstract.hs` is one recursive `Reader` fold.  Abstract syntax nests as
//! deeply as the user's source, so the fold here is an explicit work stack
//! ([`Item`]), pushed in reverse so that the pairs come out in exactly the
//! order upstream's `<>` produces them — the order matters, because the
//! `RangeMap` merge that consumes them keeps the *left* definition site.
//!
//! `defSiteAnchor` is computed as in `hiliteCName`; only the HTML backend
//! reads it, and the Emacs and JSON encoders print neither it nor
//! `defSiteHere`.

use agda_syntax::abstract_syntax::name::{
    AmbiguousQName, IsProjP, KindOfName, ModuleName, Name, QName,
};
use agda_syntax::abstract_syntax::views::DeclaredNames;
use agda_syntax::abstract_syntax::{self as a, Declaration, Expr, Pattern};
use agda_syntax::common::aspect::{
    Aspect, Aspects, DefinitionSite, NameKind, OtherAspect, TokenBased,
};
use agda_syntax::common::NotationPart;
use agda_syntax::common::{ArgInfo, Induction};
use agda_syntax::position::{HasRange, Range, SrcFile};
use agda_syntax::scope::base::ResolvedName;
use agda_syntax::top_level_module_name::TopLevelModuleName;

use crate::monad::base::Tc;
use crate::monad::state::Defn;

/// `Level`: how much highlighting (`Generate.hs:93`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HlLevel {
    /// After type checking: the signature's name kinds are used.
    Full,
    /// After scope checking only.
    Partial,
}

/// One `generateAndPrintSyntaxInfo` call, or one `highlightWarning`.
#[derive(Clone, Debug)]
pub struct HlEvent {
    pub level: HlLevel,
    /// `getRange decl`.  Never empty: upstream returns early for that.
    /// `Range::None` for a warning.
    pub range: Range,
    /// `constructorInfo <> nameInfo`, as the `DelayedMerge` list; or
    /// `warningHighlighting' False w`.
    pub builder: Vec<(Range, Aspects)>,
    /// `Some(warningName w)` for a `highlightWarning` event
    /// ([`log_warning`]): printed as it stands, no tokens consumed, and
    /// only if the warning is enabled (or an exact-split one).
    pub warning: Option<&'static str>,
    /// A `highlightAsTypeChecked` print ([`highlight_as_type_checked`]):
    /// no builder, no range, no tokens consumed.
    pub typechecks: Option<Box<TypeChecks>>,
    /// A step of the loaded-file cache's log ([`CacheMark`]): prints
    /// nothing by itself.
    pub cache: Option<Box<CacheMark>>,
}

/// Where `checkDeclCached` and `createInterface` read and write the
/// loaded-file cache's log (`Agda.TypeChecking.Monad.Caching`,
/// `Rules/Decl.hs:85-138`, `Interaction/Imports.hs:1438-1458`), logged among
/// the events so that the driver can replay the cache against the previous
/// load's log ([`HighlightLog::events`]).
///
/// This port checks every declaration again; what the cache changes that
/// can be seen is the highlighting: a declaration the cache has is not
/// checked (no `highlight_`, no warning, no `highlightAsTypeChecked`), its
/// highlighting is the cached state's `stSyntaxInfo` restricted to its range
/// (`printSyntaxInfo`), and it consumes no tokens.  The driver decides, from
/// these marks, which declarations upstream would have taken from the cache.
#[derive(Clone, Debug)]
pub enum CacheMark {
    /// `cachingStarts`, then `readFromCachedLog` and `writeToCurrentLog
    /// (Pragmas opts)` (`Imports.hs:1438-1450`): the checked module and its
    /// pragma options (rendered for comparison: `opts == opts'`).
    /// `caching`: `enableCaching` (`optCaching`), which
    /// `activateLoadedFileCache` reads.
    /// `imports_checked`: a module this load imports was type-checked
    /// (`createInterfaceIsolated`'s `cleanCachedLog`, before any of this).
    ///
    /// `cache_reset`: the load's include directories differ from the last
    /// load's, so `setIncludeDirs` ran `resetAllState`, which empties
    /// `stLoadedFileCache` (before the imports were checked).
    Pragmas { module: TopLevelModuleName<()>, opts: String, caching: bool, imports_checked: bool, cache_reset: bool },
    /// `checkDeclCached d` begins: its `readFromCachedLog`.
    DeclStart(Box<Declaration>),
    /// `checkDeclCached d` ends, having checked `d`: its `writeToCurrentLog
    /// (Decl d)`.  Not logged for a declaration that failed.
    DeclEnd,
    /// `checkDeclCached` of a section: its `EnterSection` read and write.
    SectionEnter { erased: agda_syntax::common::Erased, name: ModuleName, tel: a::Telescope },
    /// ... and its `LeaveSection` read and write, after the section checked.
    SectionLeave(ModuleName),
}

/// One of the two prints of `highlightAsTypeChecked rPre r m`
/// (`TypeChecking/Monad/Trace.hs:255-285`), as logged: `rPre` (the
/// `envHighlightingRange` outside the call), `r` (the call's range), and
/// whether it is the print before `m` runs or the one after it succeeded.
/// Which of the two ranges and aspects are printed is the driver's
/// computation (`rToR`, `continuousPerLine` and `minus` are the printer's).
#[derive(Clone, Debug)]
pub struct TypeChecks {
    pub pre: Range,
    pub r: Range,
    pub after: bool,
}

/// The interaction-only highlighting event log.  See the module docs.
#[derive(Clone, Debug, Default)]
pub struct HighlightLog {
    /// The loaded module's own declarations are being checked (the cone is
    /// done): `ifTopLevelAndHighlightingLevelIs` holds.
    pub active: bool,
    /// `hleCurrentModuleName`.
    pub top: Option<TopLevelModuleName<()>>,
    /// `rangeFileName`: the module each source file of the load holds.  This
    /// port registers files before their module header is parsed and never
    /// names them afterwards, so the name is looked up here by path.
    pub file_modules: Vec<(agda_utils::AbsolutePath, TopLevelModuleName<()>)>,
    /// `highlightWarning` of the parser's and scope checker's warnings, in
    /// the order raised: printed before the token highlighting.
    pub scope_warnings: Vec<Vec<(Range, Aspects)>>,
    pub events: Vec<HlEvent>,
    /// [`interactive_trivial`] of the loaded module's declarations.
    pub interactive_trivial: bool,
    /// The highlighting level is `Interactive`: `traceCall`'s
    /// `highlightAsTypeChecked` prints are logged too
    /// ([`highlight_as_type_checked`]).
    pub interactive: bool,
    /// `envHighlightingRange` of each postponed type-checking problem's
    /// closure, by problem: `enterClosure` restores it when the problem is
    /// checked again ([`problem_highlighting_range`]).
    pub problem_ranges: Vec<(u32, Range)>,
    /// The postponed type-checking problems not yet checked again.  One
    /// still open when the load ends refuses the `Interactive` level: when
    /// upstream tries such a problem again relative to its declaration
    /// highlighting (`test/interaction/Issue2078`) is not matched here.
    pub pending_problems: Vec<u32>,
    /// Checking that this port does through calls upstream does not make
    /// ([`with_interactive_suppressed`]): no `highlightAsTypeChecked` there.
    pub suppressed: bool,
    /// Why this load's highlighting cannot be produced faithfully, if it
    /// cannot.  The first reason wins.
    pub refused: Option<String>,
    /// `stModuleToSource`, for every definition site an event mentions.
    pub module_paths: Vec<(TopLevelModuleName<()>, agda_utils::AbsolutePath)>,
    /// [`compute_unsolved_info`] in the state the loaded module's
    /// declarations left (at the error, for a rejected load: `handleErr`
    /// runs in the failing command's state).
    pub unsolved: Vec<(Range, Aspects)>,
    /// `getRange e` of the type error the loaded module's declarations
    /// stopped on, for `errorHighlighting`; `None` if they did not stop on
    /// one.
    pub error_range: Option<Range>,
    /// How many [`log_warning`] events were logged (enabled or not).
    pub warnings_logged: usize,
    /// Where in [`HighlightLog::events`] the current top-level declaration's
    /// final checks (`mutualChecks`) began, if they have: upstream's
    /// `checkDecl` runs `highlight_` *before* them, so the declaration's
    /// highlighting goes there ([`highlight_before_final_checks`]).
    pub final_checks_at: Option<usize>,
    /// The load stopped on a parse or scope error, before type checking:
    /// only [`HighlightLog::parse_warnings`] and
    /// [`HighlightLog::scope_warnings`] were logged.
    pub scope_stage: bool,
    /// `highlightWarning` of the parser's warnings, in the order raised:
    /// printed before the module is checked (`parseSource`).  Logged only by
    /// a load that stopped at [`HighlightLog::scope_stage`].
    pub parse_warnings: Vec<Vec<(Range, Aspects)>>,
    /// `extraErrorHighlighting` of the scope error a
    /// [`HighlightLog::scope_stage`] load stopped on.
    pub extra_error: Vec<(Range, Aspects)>,
    /// Where the log's events go while the load runs, to be printed as they
    /// happen ([`HighlightSink`]); `None` when nothing streams.
    pub sink: Option<HighlightSink>,
    /// Positions in [`HighlightLog::events`] from which the events are not
    /// final yet: an enclosing declaration's [`HighlightLog::final_checks_at`]
    /// (its `highlight_` goes there when it ends), or the start of a check
    /// that may be rolled back ([`interactive_mark`]).  `None` entries keep
    /// the stack paired.  See [`HighlightLog::final_prefix`].
    pub holds: Vec<Option<usize>>,
    /// Inside `withoutCache` (`solveConstraint_ (CheckFunDef ..)`,
    /// `Constraints.hs:331`): the cache is `Nothing` there, so nothing reads
    /// or writes its log and no [`CacheMark`] is logged.
    pub without_cache: u32,
    /// The loaded module's pragma options, rendered, and its `optCaching`:
    /// what `createInterface` logs as `Pragmas opts` ([`CacheMark::Pragmas`]).
    pub cache_pragmas: (String, bool),
    /// A module the load imports was type-checked from source
    /// ([`CacheMark::Pragmas`]).
    pub imports_checked: bool,
    /// The loaded-file cache was reset before this load's type checking
    /// ([`CacheMark::Pragmas`]).
    pub cache_reset: bool,
}

/// Called with the log after each event is logged, so a front end can print
/// the events whose place is final ([`HighlightLog::final_prefix`]) at once:
/// upstream prints each `highlightAsTypeChecked` chunk and declaration's
/// highlighting as it is computed (`printHighlightingInfo`).
#[derive(Clone)]
pub struct HighlightSink(pub std::rc::Rc<dyn Fn(&HighlightLog)>);

impl std::fmt::Debug for HighlightSink {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("HighlightSink")
    }
}

impl HighlightLog {
    /// How many of the events, from the first, are final: nothing will be
    /// put before or among them, nor taken out.  Not final: anything from a
    /// hold on ([`HighlightLog::holds`]) or from the current declaration's
    /// final checks on (its `highlight_` is spliced in there), and anything
    /// from the first type-checker warning on (whether it is printed is
    /// decided by the warning mode when the load ends).
    pub fn final_prefix(&self) -> usize {
        let mut n = self.events.len();
        for h in self.holds.iter().flatten().chain(self.final_checks_at.iter()) {
            n = n.min(*h);
        }
        if let Some(w) = self.events[..n].iter().position(|e| e.warning.is_some()) {
            n = w;
        }
        n
    }

    /// Hand the log to its [`HighlightSink`], if it has one.
    pub fn notify(&self) {
        if let Some(s) = &self.sink {
            (s.0)(self);
        }
    }
}

impl HighlightLog {
    pub fn refuse(&mut self, why: impl Into<String>) {
        if self.refused.is_none() {
            self.refused = Some(why.into());
        }
    }
}

/// The log, if this is an interaction load that wants highlighting and the
/// loaded module's own declarations are being checked.
fn log_mut<'a>(tc: &'a mut Tc<'_>) -> Option<&'a mut HighlightLog> {
    tc.st
        .display
        .as_deref_mut()
        .and_then(|d| d.highlight.as_deref_mut())
        .filter(|h| h.active)
}

/// Start a top-level declaration's [`HighlightLog::final_checks_at`]:
/// returns the enclosing declaration's mark, for
/// [`highlight_before_final_checks`] to restore.
pub fn begin_declaration(tc: &mut Tc<'_>) -> Option<usize> {
    let l = log_mut(tc)?;
    let saved = l.final_checks_at.take();
    // The enclosing declaration's mark still holds its events back.
    l.holds.push(saved);
    saved
}

/// `mutualChecks` begins: mark where, unless an earlier block of the same
/// top-level declaration already did.
pub fn mark_final_checks(tc: &mut Tc<'_>) {
    if let Some(l) = log_mut(tc) {
        if l.final_checks_at.is_none() {
            l.final_checks_at = Some(l.events.len());
        }
    }
}

/// End a top-level declaration begun with [`begin_declaration`]: when `d`
/// checked, its `highlight_`, placed before whatever its final checks
/// logged (`whenNothingM … highlight_ …; whenJust finalChecks …`,
/// `Rules/Decl.hs:222-244`); and the enclosing declaration's mark back.
///
/// `checked`: whether `d` checked.  One that failed was highlighted too when
/// it failed in its final checks (`mutualChecks`, after `highlight_` ran
/// upstream): [`mark_final_checks`] says whether they had begun.
pub fn highlight_before_final_checks(
    tc: &mut Tc<'_>,
    d: &Declaration,
    checked: bool,
    saved: Option<usize>,
) {
    let at = log_mut(tc).and_then(|l| l.final_checks_at.take());
    if checked || at.is_some() {
        let n = log_mut(tc).map_or(0, |l| l.events.len());
        highlight_(tc, HighlightModuleContents::DontHighlightModuleContents, d);
        if let (Some(l), Some(at)) = (log_mut(tc), at) {
            if at < n && n <= l.events.len() {
                let new: Vec<HlEvent> = l.events.drain(n..).collect();
                l.events.splice(at..at, new);
            }
        }
    }
    if let Some(l) = log_mut(tc) {
        l.final_checks_at = saved;
        l.holds.pop();
        l.notify();
    }
}

/// Is highlighting being logged?
/// Is this an `Interactive` load whose own declarations are being checked:
/// does `traceCall` wrap a highlighted call in `highlightAsTypeChecked`?
#[inline]
pub fn interactive(tc: &Tc<'_>) -> bool {
    tc.st
        .display
        .as_deref()
        .and_then(|d| d.highlight.as_deref())
        .is_some_and(|h| h.active && h.interactive && !h.suppressed)
}

/// Run `k` with the `Interactive` level's `highlightAsTypeChecked` off
/// (`on == false`) or back on: for checking this port routes through calls
/// upstream does not make there (an alias is checked as a clause here,
/// with only its body under a call upstream).
pub fn with_interactive_suppressed<R>(tc: &mut Tc<'_>, suppressed: bool, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    let saved = match log_mut(tc) {
        Some(l) if l.interactive => Some(std::mem::replace(&mut l.suppressed, suppressed)),
        _ => None,
    };
    let r = k(tc);
    if let (Some(s), Some(l)) = (saved, log_mut(tc)) {
        l.suppressed = s;
    }
    r
}

/// `traceClosureCall`'s interactive highlighting (`Monad/Trace.hs:175-181`)
/// for a call whose `highlightCall` holds and whose `getRange` is `r`:
///
/// ```haskell
/// ifNotM (pure highlightCall `and2M` (Interactive ==) <$> viewTC eHighlightingLevel)
///   (withCall m) $ do
///     oldRange <- viewTC eHighlightingRange
///     highlightAsTypeChecked oldRange callRange $ withCall m
/// ```
///
/// with `withCall`'s `set eHighlightingRange callRange | callHasRange &&
/// highlightCall || isNoHighlighting` (`no_highlighting` is `traceCall
/// NoHighlighting`, whose range is `noRange`).  `highlightAsTypeChecked`
/// prints before `m` and, only if `m` succeeds, after it; what it prints is
/// computed from the two ranges by the driver ([`TypeChecks`]).
///
/// The call's other effects (`envCall`, `envRange`) are the caller's.  A
/// no-op unless [`interactive`].
#[inline]
pub fn highlight_as_type_checked<R>(
    tc: &mut Tc<'_>,
    r: impl FnOnce() -> Range,
    no_highlighting: bool,
    k: impl FnOnce(&mut Tc<'_>) -> crate::monad::base::TCM<R>,
) -> crate::monad::base::TCM<R> {
    if !interactive(tc) {
        return k(tc);
    }
    highlight_as_type_checked_(tc, r(), no_highlighting, k)
}

fn highlight_as_type_checked_<R>(
    tc: &mut Tc<'_>,
    r: Range,
    no_highlighting: bool,
    k: impl FnOnce(&mut Tc<'_>) -> crate::monad::base::TCM<R>,
) -> crate::monad::base::TCM<R> {
    let pre = tc.env.cold.highlighting_range.clone();
    let push = |tc: &mut Tc<'_>, after: bool, pre: &Range, r: &Range| {
        if let Some(l) = log_mut(tc).filter(|l| l.interactive && !l.suppressed) {
            l.events.push(HlEvent {
                level: HlLevel::Full,
                range: Range::None,
                builder: Vec::new(),
                warning: None,
                typechecks: Some(Box::new(TypeChecks { pre: pre.clone(), r: r.clone(), after })),
                cache: None,
            });
            l.notify();
        }
    };
    push(tc, false, &pre, &r);
    let set = no_highlighting || !matches!(r, Range::None);
    let res = if set {
        let r2 = r.clone();
        tc.scoped(|e| std::rc::Rc::make_mut(&mut e.cold).highlighting_range = r2, k)
    } else {
        k(tc)
    };
    if res.is_ok() {
        push(tc, true, &pre, &r);
    }
    res
}

/// A [`highlight_as_type_checked`] taken apart, for a call whose `m` this
/// port runs in pieces: [`hl_pre`] prints before, [`hl_with_range`] runs a
/// piece under the call's `envHighlightingRange`, [`hl_post`] prints after.
#[derive(Clone, Debug)]
pub struct HlFrame {
    pre: Range,
    r: Range,
}

/// Where the `Interactive`-level prints stand, for [`interactive_rollback`]
/// or [`interactive_keep`] (one of which must follow): the events from here
/// on are held back from the sink until then ([`HighlightLog::holds`]).
pub fn interactive_mark(tc: &mut Tc<'_>) -> usize {
    match log_mut(tc) {
        Some(l) => {
            let n = l.events.len();
            l.holds.push(Some(n));
            n
        }
        None => 0,
    }
}

/// Drop the `Interactive`-level prints made since `mark`: a check this port
/// rolls back and redoes another way is one check upstream, and printed
/// once.  Ends the [`interactive_mark`].
pub fn interactive_rollback(tc: &mut Tc<'_>, mark: usize) {
    if let Some(l) = log_mut(tc) {
        if mark <= l.events.len() {
            let tail: Vec<HlEvent> = l.events.drain(mark..).filter(|e| e.typechecks.is_none()).collect();
            l.events.extend(tail);
        }
        l.holds.pop();
        l.notify();
    }
}

/// The check begun at an [`interactive_mark`] stands: end the mark.
pub fn interactive_keep(tc: &mut Tc<'_>) {
    if let Some(l) = log_mut(tc) {
        l.holds.pop();
        l.notify();
    }
}

/// [`HlFrame`]'s first print; `None` unless [`interactive`].
pub fn hl_pre(tc: &mut Tc<'_>, r: impl FnOnce() -> Range) -> Option<HlFrame> {
    if !interactive(tc) {
        return None;
    }
    let f = HlFrame { pre: tc.env.cold.highlighting_range.clone(), r: r() };
    push_type_checks(tc, &f, false);
    Some(f)
}

/// [`HlFrame`]'s second print, once the call's `m` has succeeded.
pub fn hl_post(tc: &mut Tc<'_>, f: &Option<HlFrame>) {
    if let Some(f) = f {
        push_type_checks(tc, f, true);
    }
}

/// Run a piece of the call's `m` with its `envHighlightingRange`.
pub fn hl_with_range<R>(tc: &mut Tc<'_>, f: &Option<HlFrame>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    match f {
        Some(f) if !matches!(f.r, Range::None) => {
            let r = f.r.clone();
            tc.scoped(|e| std::rc::Rc::make_mut(&mut e.cold).highlighting_range = r, k)
        }
        _ => k(tc),
    }
}

/// `envHighlightingRange` outside the call: `traceCallCPS` runs its
/// continuation with it restored.
pub fn hl_outer_range(f: &Option<HlFrame>) -> Option<Range> {
    f.as_ref().map(|f| f.pre.clone())
}

fn push_type_checks(tc: &mut Tc<'_>, f: &HlFrame, after: bool) {
    if let Some(l) = log_mut(tc).filter(|l| l.interactive && !l.suppressed) {
        l.events.push(HlEvent {
            level: HlLevel::Full,
            range: Range::None,
            builder: Vec::new(),
            warning: None,
            typechecks: Some(Box::new(TypeChecks { pre: f.pre.clone(), r: f.r.clone(), after })),
            cache: None,
        });
        l.notify();
    }
}

/// `envHighlightingRange` now, for a type-checking problem postponed here:
/// its closure keeps it ([`HighlightLog::problem_ranges`]).
pub fn remember_problem_range(tc: &mut Tc<'_>, problem: u32) {
    let r = tc.env.cold.highlighting_range.clone();
    if let Some(l) = log_mut(tc).filter(|l| l.interactive) {
        l.problem_ranges.push((problem, r));
        l.pending_problems.push(problem);
    }
}

/// `enterClosure`'s `envHighlightingRange` for checking the postponed
/// problem `problem` again: the one it was postponed under.  `Err` when this
/// load did not see it postponed (then the prints under it cannot be placed).
pub fn problem_highlighting_range(tc: &mut Tc<'_>, problem: u32) -> Result<Option<Range>, ()> {
    let Some(l) = log_mut(tc).filter(|l| l.interactive) else { return Ok(None) };
    l.pending_problems.retain(|p| *p != problem);
    match l.problem_ranges.iter().rev().find(|(p, _)| *p == problem) {
        Some((_, r)) => Ok(Some(r.clone())),
        None => {
            l.refuse("a type-checking problem postponed before this load was checked again");
            Err(())
        }
    }
}

/// Refuse this load's `Interactive` highlighting: `why` it cannot be
/// produced faithfully.
pub fn refuse_interactive(tc: &mut Tc<'_>, why: &str) {
    if let Some(l) = log_mut(tc).filter(|l| l.interactive) {
        l.refuse(why);
    }
}

/// Log a step of the loaded-file cache's log ([`CacheMark`]), unless inside
/// `withoutCache`.
pub fn cache_mark(tc: &mut Tc<'_>, mark: CacheMark) {
    if let Some(l) = log_mut(tc).filter(|l| l.without_cache == 0) {
        l.events.push(HlEvent {
            level: HlLevel::Partial,
            range: Range::None,
            builder: Vec::new(),
            warning: None,
            typechecks: None,
            cache: Some(Box::new(mark)),
        });
        l.notify();
    }
}

/// `writeToCurrentLog $ Pragmas opts` (`Imports.hs:1438-1450`), before the
/// loaded module's first declaration is checked.
pub fn cache_pragmas(tc: &mut Tc<'_>) {
    let Some(l) = log_mut(tc) else { return };
    let Some(module) = l.top.clone() else { return };
    let (opts, caching) = l.cache_pragmas.clone();
    let imports_checked = l.imports_checked;
    let cache_reset = l.cache_reset;
    cache_mark(tc, CacheMark::Pragmas { module, opts, caching, imports_checked, cache_reset });
}

/// `withoutCache m` (`Monad/Caching.hs`): run `k` with the cache's log out
/// of reach ([`HighlightLog::without_cache`]).
pub fn without_cache<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    if let Some(l) = log_mut(tc) {
        l.without_cache += 1;
    }
    let r = k(tc);
    if let Some(l) = log_mut(tc) {
        l.without_cache = l.without_cache.saturating_sub(1);
    }
    r
}

pub fn logging(tc: &Tc<'_>) -> bool {
    tc.st
        .display
        .as_deref()
        .and_then(|d| d.highlight.as_deref())
        .is_some_and(|h| h.active)
}

/// `storeDisambiguatedName k q` (`Interaction/Highlighting/Generate.hs:794`):
/// remember that the overloaded occurrence `q` was resolved to `q` at kind
/// `k`, keyed by `rStart' (getRange q)`, in `TCState::disambiguated_names`
/// (`stPostDisambiguatedNames`).  A later store at the same position replaces
/// the earlier (`IntMap.insert`).  Recorded always, as upstream; read by the
/// highlighting and by `warnUnusedImports`.
///
/// Called where upstream calls it: `decideOn` (`Rules/Application.hs:1140`),
/// `disambiguateConstructor` (`Rules/LHS.hs:1958`) and the projection
/// disambiguations (`Rules/Application.hs:1430`, `:1553`,
/// `Rules/LHS.hs:1808`).  Upstream's `raiseWarningsOnUsage q` is not part of
/// this: the callers raise usage warnings where they already did.
pub fn store_disambiguated_name(tc: &mut Tc<'_>, k: NameKind, q: &QName) {
    if let Some(p) = q.range().start() {
        tc.st.store_disambiguated_name(p.pos, (k, q.clone()));
    }
}

/// `disambiguateRecordFields cxs axs` (`Generate.hs:807`): for each field
/// name `cx` written in a record expression or pattern, the record
/// definition's field `ax` of the same concrete name, stored as a field with
/// `cx` as its concrete name (and so `cx`'s range in the key).  Called by
/// `checkRecordExpression` (`Rules/Term.hs:1156`) and the `A.RecP` arm of
/// the LHS checker (`Rules/LHS.hs:260`).
pub fn disambiguate_record_fields(
    tc: &mut Tc<'_>,
    cxs: &[&agda_syntax::concrete::name::Name],
    axs: &[crate::syntax_internal::QNameId],
) {
    for cx in cxs {
        let found = axs.iter().map(|ax| tc.st.terms.qname(*ax)).find(|q| q.name.concrete == **cx).cloned();
        if let Some(mut ax) = found {
            ax.name.concrete = (*cx).clone();
            store_disambiguated_projection(tc, &ax);
        }
    }
}

/// `storeDisambiguatedConstructor i` (`Generate.hs:789`).
pub fn store_disambiguated_constructor(tc: &mut Tc<'_>, i: Induction, q: &QName) {
    store_disambiguated_name(tc, NameKind::Constructor(i), q)
}

/// `storeDisambiguatedProjection` (`Generate.hs:786`), i.e.
/// `storeDisambiguatedField`.
pub fn store_disambiguated_projection(tc: &mut Tc<'_>, q: &QName) {
    store_disambiguated_name(tc, NameKind::Field, q)
}

/// `computeUnsolvedInfo` (`Interaction/Highlighting/Generate.hs:720-777`),
/// as a `HighlightingInfoBuilder`: `unsolvedmeta` on the
/// (`continuousPerLine`) range of every open meta of the loaded module that
/// is not an interaction meta, not a blocked term (`BlockedConst`, a
/// postponed problem) and has no twin (`computeUnsolvedMetaWarnings`), then
/// `unsolvedconstraint` on the closure range of every live `IsEmpty`,
/// `ValueCmp`, `ElimCmp`, `SortCmp` and `LevelCmp` constraint that does not
/// overlap any meta's range, interaction metas included
/// (`computeUnsolvedConstraints`).
///
/// `Err` when a range it needs is one this port does not track.
pub fn compute_unsolved_info(
    st: &crate::monad::state::TCState,
) -> Result<Vec<(Range, Aspects)>, String> {
    compute_unsolved_info_solving(st, None)
}

/// [`compute_unsolved_info`] after `removeInteractionPoint` of the point
/// whose meta is `solved`: that point is no longer one of
/// `getInteractionMetas` (`ipSolved` filters it out), so its meta, still
/// open, is highlighted as an unsolved meta.  `give_gen` does this before
/// parsing the given string, and a command that fails after it is reported
/// in that state (`catchError_` keeps the failing state for `handleErr`).
pub fn compute_unsolved_info_solving(
    st: &crate::monad::state::TCState,
    solved: Option<agda_syntax::common::MetaId>,
) -> Result<Vec<(Range, Aspects)>, String> {
    use crate::monad::base::MetaInstantiation as MI;
    use crate::monad::state::Constraint as C;
    let base = st.display.as_deref().map_or(0, |d| d.meta_base);
    let mut iis = super::goals::interaction_metas(st);
    if let Some(m) = solved {
        iis.remove(&m);
    }
    let meta_range = |m: agda_syntax::common::MetaId| -> Result<Range, String> {
        let rid = st.meta(m).info.range;
        if rid.is_unknown() {
            return Err("highlighting an unsolved meta whose range this port does not track is not ported".into());
        }
        Ok(st.side.range(rid).continuous_per_line())
    };
    // `ms <- filterM notHasTwin =<< filterM notBlocked =<< getOpenMetas`;
    // `rs <- extend <$> mapM getMetaRange (ms \\ is)`.
    let mut rs: Vec<Range> = Vec::new();
    for m in st.open_metas() {
        if (m.id as usize) < base || iis.contains_key(&m) {
            continue;
        }
        let mv = st.meta(m);
        if matches!(mv.instantiation, MI::BlockedConst(_) | MI::PostponedTypeCheckingProblem(_))
            || mv.twin.is_some()
        {
            continue;
        }
        rs.push(meta_range(m)?);
    }
    // `rs' <- extend <$> mapM getMetaRange is`.
    let mut all = rs.clone();
    let mut ims: Vec<agda_syntax::common::MetaId> = iis.keys().copied().collect();
    ims.sort_by_key(|m| m.id);
    for m in ims {
        all.push(meta_range(m)?);
    }
    let overlaps = |a: &Range, b: &Range| {
        a.intervals().iter().any(|x| {
            b.intervals().iter().any(|y| x.start.pos < y.end.pos && y.start.pos < x.end.pos)
        })
    };
    let asp = |o: OtherAspect| Aspects {
        other_aspects: [o].into_iter().collect(),
        ..parser_based()
    };
    let mut out: Vec<(Range, Aspects)> =
        rs.into_iter().map(|r| (r, asp(OtherAspect::UnsolvedMeta))).collect();
    // `constraintsHighlighting ms <$> getAllConstraints`.
    for c in st.live_constraints() {
        let pc = st.constraint(c);
        // `IsEmpty r t -> Just r`; the comparisons take the closure's
        // `eRange`.
        let rid = match &pc.constraint.value {
            C::IsEmpty(r, _) => *r,
            C::ValueCmp { .. } | C::ElimCmp { .. } | C::SortCmp { .. } | C::LevelCmp { .. } => {
                pc.constraint.range
            }
            _ => continue,
        };
        if rid.is_unknown() {
            return Err("highlighting an unsolved constraint whose range this port does not track is not ported".into());
        }
        let r = st.side.range(rid).continuous_per_line();
        if all.iter().any(|m| overlaps(&r, m)) {
            continue;
        }
        out.push((r, asp(OtherAspect::UnsolvedConstraint)));
    }
    Ok(out)
}

/// `errorHighlighting' r s` (`Generate.hs:384-397`): erase the previous
/// highlighting on `continuousPerLine r`, then `error` with the message as
/// the tooltip on `r` itself.
pub fn error_highlighting(r: &Range, msg: &str) -> Vec<(Range, Aspects)> {
    vec![
        (r.continuous_per_line(), Aspects::default()),
        (
            r.clone(),
            Aspects {
                other_aspects: [OtherAspect::Error].into_iter().collect(),
                note: msg.to_owned(),
                ..parser_based()
            },
        ),
    ]
}

/// `HighlightModuleContents`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HighlightModuleContents {
    DontHighlightModuleContents,
    DoHighlightModuleContents,
}

/// `highlight_` (`TypeChecking/Rules/Decl.hs:415`).
///
/// Iterative over nested mutual blocks and sections.
pub fn highlight_(tc: &mut Tc<'_>, hlmod: HighlightModuleContents, d: &Declaration) {
    if !logging(tc) {
        return;
    }
    // (declaration, its HighlightModuleContents), processed in order.
    let mut stack: Vec<(&Declaration, HighlightModuleContents)> = vec![(d, hlmod)];
    while let Some((d, hlmod)) = stack.pop() {
        match d {
            Declaration::Field(_) => {
                // `__IMPOSSIBLE__` upstream.
                if let Some(l) = log_mut(tc) {
                    l.refuse("highlight_ reached a Field");
                }
            }
            Declaration::ScopedDecl(_) => {}
            Declaration::Mutual(m) => {
                let ds = deep_unscope_refs(m.decls.as_slice());
                for x in ds.into_iter().rev() {
                    stack.push((x, HighlightModuleContents::DoHighlightModuleContents));
                }
            }
            Declaration::Section(s) => {
                // `highlight (A.Section i er x tel [])` first, then (when
                // asked) the contents.
                let header = Declaration::Section(Box::new(a::decl::Section {
                    range: s.range.clone(),
                    erased: s.erased.clone(),
                    name: s.name.clone(),
                    telescope: s.telescope.clone(),
                    decls: Box::new([]),
                }));
                generate_syntax_info(tc, &header, HlLevel::Full);
                if hlmod == HighlightModuleContents::DoHighlightModuleContents {
                    let ds = deep_unscope_refs(&s.decls);
                    for x in ds.into_iter().rev() {
                        stack.push((x, hlmod));
                    }
                }
            }
            Declaration::RecDef(r) => {
                // Issue 1790: the constructor type is replaced by a dummy,
                // `A.Lit empty (LitString "do not highlight construct(ed/or)
                // type")`, which highlights to nothing.
                let mut r2 = (**r).clone();
                r2.ty = Expr::Lit(Box::new(a::expr::Lit {
                    info: Default::default(),
                    literal: agda_syntax::literal::Literal::LitString(
                        "do not highlight construct(ed/or) type".into(),
                    ),
                }));
                generate_syntax_info(tc, &Declaration::RecDef(Box::new(r2)), HlLevel::Full);
            }
            _ => generate_syntax_info(tc, d, HlLevel::Full),
        }
    }
}

/// `deepUnscopeDecls`, by reference: the `ScopedDecl` wrappers flattened
/// away.  (The expression-level `ScopedExpr`s it also removes highlight to
/// their body, so they are left in place.)
fn deep_unscope_refs(ds: &[Declaration]) -> Vec<&Declaration> {
    let mut out = Vec::new();
    let mut stack: Vec<&Declaration> = ds.iter().rev().collect();
    while let Some(d) = stack.pop() {
        match d {
            Declaration::ScopedDecl(s) => {
                for x in s.decls.as_slice().iter().rev() {
                    stack.push(x);
                }
            }
            _ => out.push(d),
        }
    }
    out
}

/// `generateAndPrintSyntaxInfo decl hlLevel _` (`Generate.hs:127`), the part
/// that needs the type checker: the name kinds and `nameInfo`.  The tokens
/// and the printing are the driver's.
pub fn generate_syntax_info(tc: &mut Tc<'_>, d: &Declaration, level: HlLevel) {
    if !logging(tc) {
        return;
    }
    let range = d.range();
    // `generateAndPrintSyntaxInfo decl _ _ | null $ getRange decl = return ()`.
    if range.intervals().is_empty() {
        return;
    }
    let (top, files) = {
        let l = log_mut(tc).expect("logging");
        (l.top.clone(), l.file_modules.clone())
    };
    let Some(top) = top else {
        if let Some(l) = log_mut(tc) {
            l.refuse("the loaded module's name is not known");
        }
        return;
    };
    let syntax = declared_kinds(d);
    // `constructorInfo` (`Generate.hs:156`; `generateConstructorInfo`,
    // `:336-357`): at `Full`, the disambiguated names whose key lies in
    // `[start, end)` of the declaration's range (`IntMap.split (pred start)`
    // then `IntMap.split end`), each `hilite (DisambiguatedName k x) =
    // hiliteQName (Just k) x`, placed before `nameInfo`.
    let constrs: Vec<(NameKind, QName)> = match level {
        HlLevel::Full => {
            let ivs = range.intervals();
            let start = ivs.first().map_or(0, |i| i.start.pos);
            let end = ivs.last().map_or(0, |i| i.end.pos).max(start);
            tc.st.disambiguated_names.range(start..end).map(|(_, v)| v.clone()).collect()
        }
        HlLevel::Partial => Vec::new(),
    };
    let mut h = Hiliter {
        tc,
        level,
        syntax,
        top,
        files,
        out: Vec::new(),
        refused: None,
        module_paths: Vec::new(),
    };
    for (k, q) in &constrs {
        h.hilite_qname(Some(*k), q);
    }
    h.run(d);
    let Hiliter { out, refused, module_paths, .. } = h;
    let l = log_mut(tc).expect("logging");
    if let Some(r) = refused {
        l.refuse(r);
    }
    for (m, p) in module_paths {
        if !l.module_paths.iter().any(|(m2, _)| *m2 == m) {
            l.module_paths.push((m, p));
        }
    }
    l.events.push(HlEvent {
        level,
        range,
        builder: out,
        warning: None,
        typechecks: None,
        cache: None,
    });
    l.notify();
}

/// `highlightWarning` (`Interaction/Highlighting/Generate.hs:104-113`) of a
/// type-checker warning, logged where it is raised, right after the
/// `TCState::warn` it goes with: `printHighlightingInfo KeepHighlighting
/// (convert $ warningHighlighting' False w)`.  Each call counts one warning
/// as highlighted ([`HighlightLog::warnings_logged`]); a load that raised a
/// warning no raise site logged refuses its highlighting.
pub fn log_warning(tc: &mut Tc<'_>, name: &'static str, builder: Vec<(Range, Aspects)>) {
    let Some(l) = log_mut(tc) else { return };
    l.warnings_logged += 1;
    l.events.push(HlEvent {
        level: HlLevel::Full,
        range: Range::None,
        builder,
        warning: Some(name),
        typechecks: None,
        cache: None,
    });
}

/// A singleton builder: `H.singleton (rToR r) parserBased{otherAspects = {a}}`.
pub fn other_aspect(r: Range, a: OtherAspect) -> Vec<(Range, Aspects)> {
    vec![(
        r,
        Aspects {
            other_aspects: [a].into_iter().collect(),
            ..parser_based()
        },
    )]
}

/// `runBuilder (declaredNames decl) HMap.empty` (`Generate.hs:287`).
///
/// `NameKindBuilder f <> NameKindBuilder g = f . g`, so the *last* declared
/// name is inserted first, each with `insertWith mergeNameKind`: the result
/// for a name is `merge k1 (merge k2 (... kn))` over its occurrences in
/// traversal order.
fn declared_kinds(d: &Declaration) -> Vec<(QName, NameKind)> {
    let mut all: Vec<(QName, NameKind)> = Vec::new();
    d.declared_names(&mut |k| all.push((k.thing, kind_of_name_to_name_kind(k.kind))));
    let mut out: Vec<(QName, NameKind)> = Vec::new();
    for (q, k) in all.into_iter().rev() {
        match out.iter_mut().find(|(q2, _)| *q2 == q) {
            Some((_, old)) => *old = merge_name_kind(k, *old),
            None => out.push((q, k)),
        }
    }
    out
}

/// `mergeNameKind` (`Generate.hs:305`).
fn merge_name_kind(k1: NameKind, k2: NameKind) -> NameKind {
    match (k1, k2) {
        (NameKind::Postulate, k) => k,
        (_, NameKind::Macro) => NameKind::Macro,
        (k, _) => k,
    }
}

/// `kindOfNameToNameKind` (`Precise.hs`).
pub fn kind_of_name_to_name_kind(k: KindOfName) -> NameKind {
    match k {
        KindOfName::ConName => NameKind::Constructor(Induction::Inductive),
        KindOfName::CoConName => NameKind::Constructor(Induction::CoInductive),
        KindOfName::FldName => NameKind::Field,
        KindOfName::PatternSynName => NameKind::Constructor(Induction::Inductive),
        KindOfName::GeneralizeName => NameKind::Generalizable,
        KindOfName::DisallowedGeneralizeName => NameKind::Generalizable,
        KindOfName::MacroName => NameKind::Macro,
        KindOfName::QuotableName => NameKind::Function,
        KindOfName::DataName => NameKind::Datatype,
        KindOfName::RecName => NameKind::Record,
        KindOfName::FunName => NameKind::Function,
        KindOfName::AxiomName => NameKind::Postulate,
        KindOfName::PrimName => NameKind::Primitive,
        KindOfName::OtherDefName => NameKind::Function,
    }
}

/// `defnToNameKind` (`TypeChecking/Pretty.hs:339`).
pub(crate) fn defn_to_name_kind(tc: &Tc<'_>, d: &Defn) -> NameKind {
    defn_to_name_kind_st(tc.st, d)
}

/// [`defn_to_name_kind`] on a state.
pub(crate) fn defn_to_name_kind_st(st: &crate::monad::state::TCState, d: &Defn) -> NameKind {
    match d {
        Defn::Axiom { .. } | Defn::DataOrRecSig { .. } => NameKind::Postulate,
        Defn::GeneralizableVar { .. } => NameKind::Generalizable,
        Defn::Function(f) => {
            // `isProperProjection d = projIndex > 0 && isJust projProper`.
            if f.projection.as_ref().is_some_and(|p| p.index > 0 && p.orig.is_some()) {
                NameKind::Field
            } else if f.flags.has(crate::monad::state::FunctionFlags::MACRO) {
                NameKind::Macro
            } else {
                NameKind::Function
            }
        }
        Defn::Datatype(_) => NameKind::Datatype,
        Defn::Record(_) => NameKind::Record,
        Defn::Constructor(c) => {
            NameKind::Constructor(st.terms.con_head(c.src_con).inductive)
        }
        // `SIZEUNIV` is a `FunctionDefn` upstream (`bindBuiltinNoDef`'s
        // `def fun | b == builtinSizeUniv`), which this port carries as a
        // primitive reducing to the sort (`rules::builtin`).
        Defn::Primitive(p)
            if p.name.as_str() == {
                use agda_syntax::builtin::IsBuiltin;
                agda_syntax::builtin::BuiltinId::BuiltinSizeUniv.get_builtin_id()
            } =>
        {
            NameKind::Function
        }
        Defn::Primitive(_) => NameKind::Primitive,
        Defn::AbstractDefn(_) => NameKind::Function,
    }
}

/// One unit of work of the fold.
enum Item<'a> {
    Decl(&'a Declaration),
    Expr(&'a Expr),
    Pat(&'a Pattern),
    PatV(&'a Pattern<a::Void>),
    LamB(&'a a::LamBinding),
    TBind(&'a a::TypedBinding),
    Binder(&'a a::Binder),
    Clause(&'a a::Clause),
    Rhs(&'a a::RHS),
    Lhs(&'a a::LHSCore),
    ArgInfo(&'a ArgInfo),
    /// `hilite (A.MName xs)`.
    Module(&'a ModuleName),
    /// `hiliteQName k q`.
    QName(&'a QName, Option<NameKind>),
    /// `hiliteAmbiguousQName k x`.
    Amb(&'a AmbiguousQName, Option<NameKind>),
    /// `hiliteBound x`.
    Bound(&'a Name),
    /// `hilite (Named mn e)`'s name part: `singleAspect (Name (Just Argument)
    /// False)` on its range.
    Emit(Range, Aspects),
    ModInfo(&'a agda_syntax::info::ModuleInfo),
    ImportDir(&'a a::ImportDirective),
    Pragma(&'a a::Pragma),
    Resolved(&'a ResolvedName),
    Let(&'a a::LetBinding),
    /// `hiliteField [] x Nothing`: a field name in a record expression or
    /// pattern.
    FieldName(&'a agda_syntax::concrete::name::Name),
}

struct Hiliter<'t, 'a> {
    tc: &'t Tc<'a>,
    level: HlLevel,
    syntax: Vec<(QName, NameKind)>,
    top: TopLevelModuleName<()>,
    files: Vec<(agda_utils::AbsolutePath, TopLevelModuleName<()>)>,
    out: Vec<(Range, Aspects)>,
    refused: Option<String>,
    module_paths: Vec<(TopLevelModuleName<()>, agda_utils::AbsolutePath)>,
}

fn parser_based() -> Aspects {
    Aspects {
        token_based: TokenBased::NotOnlyTokenBased,
        ..Aspects::default()
    }
}

/// `nameAsp' k isOp`.
fn name_asp(k: Option<NameKind>, is_op: bool) -> Aspects {
    Aspects {
        aspect: Some(Aspect::Name(k, is_op)),
        ..parser_based()
    }
}

fn single_aspect(a: Aspect, r: Range) -> Item<'static> {
    Item::Emit(
        r,
        Aspects {
            aspect: Some(a),
            ..parser_based()
        },
    )
}

/// Push items so that they are processed in the given order.
macro_rules! push_all {
    ($st:expr, [$($x:expr),* $(,)?]) => {{
        let v: Vec<Item<'_>> = vec![$($x),*];
        for x in v.into_iter().rev() { $st.push(x); }
    }};
}

impl<'t, 'a> Hiliter<'t, 'a> {
    fn refuse(&mut self, why: &str) {
        if self.refused.is_none() {
            self.refused = Some(format!("highlighting {why} is not ported"));
        }
    }

    /// Is `x` declared in the loaded file: does its module name start with
    /// the file's top-level module name?
    fn in_top_module(&self, x: &QName) -> bool {
        let top = self.top.to_dotted_string();
        let m: Vec<String> = x.module_name.to_list().iter().map(|n| n.concrete.to_string()).collect();
        let m = m.join(".");
        m == top || m.strip_prefix(top.as_str()).is_some_and(|r| r.starts_with('.'))
    }

    /// `nameKinds hlLevel decl` applied to a name (`Generate.hs:275`).
    fn kind_of(&mut self, q: &QName) -> Option<NameKind> {
        let mut ks: Vec<NameKind> = Vec::new();
        // `local` (Full only) and `imported`: one signature here.  At
        // `Partial` the local signature is empty upstream, and here nothing
        // of this module has been added yet when `Partial` runs (it runs
        // before the first declaration is checked), so reading the whole
        // signature is reading `stImports`.
        if let Some(id) = self.tc.st.terms.qnames().lookup(q) {
            if let Some(did) = self.tc.st.def_id(id) {
                match self.tc.st.definition(did) {
                    Some(def) => ks.push(defn_to_name_kind(self.tc, &def.the_def)),
                    None => self.refuse("a name whose definition is not decoded"),
                }
            }
        }
        // `con <$ Map.lookup n locPatSyns` (Full) and `impPatSyns`.
        if self.tc.st.pattern_syns.contains_key(q) {
            let local = self.is_local(q);
            if self.level == HlLevel::Full || !local {
                ks.push(NameKind::Constructor(Induction::Inductive));
            }
        }
        if let Some((_, k)) = self.syntax.iter().find(|(q2, _)| q2 == q) {
            ks.push(*k);
        }
        // `unionsMaybeWith mergeNameKind`: `foldl1`.
        let mut it = ks.into_iter();
        let first = it.next()?;
        Some(it.fold(first, merge_name_kind))
    }

    /// Is the name bound in the loaded module?
    fn is_local(&self, q: &QName) -> bool {
        self.range_in_top(&q.name.binding_site)
    }

    /// `rangeModule r == Just currentModule`.  A range in the loaded file
    /// whose file record carries no module name (it was registered before
    /// the module header was parsed) is the loaded module's too.
    fn range_in_top(&self, r: &Range) -> bool {
        module_of(r.file(), &self.files).as_ref() == Some(&self.top)
    }

    fn run(&mut self, d: &Declaration) {
        let mut st: Vec<Item<'_>> = vec![Item::Decl(d)];
        while let Some(it) = st.pop() {
            if self.refused.is_some() {
                return;
            }
            self.step(it, &mut st);
        }
    }

    fn named_arg<'b, T>(
        st: &mut Vec<Item<'b>>,
        x: &'b agda_syntax::common::NamedArg<T>,
        k: impl FnOnce(&'b T) -> Item<'b>,
    ) {
        // `hilite (Arg ai e) = hilite ai <> hilite e`, and
        // `hilite (Named mn e) = maybe mempty (singleAspect (Name (Just Argument) False)) mn <> hilite e`.
        let mut v = vec![Item::ArgInfo(&x.info)];
        if let Some(n) = &x.thing.name {
            v.push(Item::Emit(n.range(), name_asp(Some(NameKind::Argument), false)));
        }
        v.push(k(&x.thing.thing));
        for i in v.into_iter().rev() {
            st.push(i);
        }
    }

    fn step<'b>(&mut self, it: Item<'b>, st: &mut Vec<Item<'b>>) {
        use Item as I;
        match it {
            I::Emit(r, m) => self.emit(r, m),
            I::FieldName(x) => self.hilite_cname(&[], x, &Range::None, None, |op| {
                name_asp(Some(NameKind::Field), op)
            }),
            I::ArgInfo(ai) => {
                // `hilite modality = hilite quantity = singleAspect Symbol`.
                let r = ai.modality.quantity.range();
                self.emit(r, Aspects { aspect: Some(Aspect::Symbol), ..parser_based() });
            }
            I::QName(q, k) => self.hilite_qname(k, q),
            I::Amb(x, k) => self.hilite_ambiguous(k, x),
            I::Bound(x) => self.hilite_bound(x),
            I::Module(m) => self.hilite_module(m),
            I::Decl(d) => self.decl(d, st),
            I::Expr(e) => self.expr(e, st),
            I::Pat(p) => self.pat(p, st),
            I::PatV(p) => self.pat_v(p, st),
            I::LamB(b) => match b {
                // `A.DomainFree tac binds -> hilite tac <> hilite binds`;
                // `hilite (TacticAttribute (Just (Ranged _ e))) = hilite e`.
                a::LamBinding::DomainFree(b) => {
                    Self::named_arg(st, &b.binder, I::Binder);
                    if let Some(t) = b.tactic.the_tactic_attribute() {
                        st.push(I::Expr(&t.thing));
                    }
                }
                a::LamBinding::DomainFull(b) => st.push(I::TBind(b)),
            },
            I::TBind(b) => match b {
                // `A.TBind _r tac binds e -> hilite tac <> hilite binds <> hilite e`.
                a::TypedBinding::TBind(b) => {
                    st.push(I::Expr(&b.ty));
                    for x in b.names.as_slice().iter().rev() {
                        Self::named_arg(st, x, I::Binder);
                    }
                    if let Some(t) = b.info.tactic.the_tactic_attribute() {
                        st.push(I::Expr(&t.thing));
                    }
                }
                // `A.TLet _r binds -> hilite binds`.
                a::TypedBinding::TLet(b) => {
                    for x in b.bindings.as_slice().iter().rev() {
                        st.push(I::Let(x));
                    }
                }
            },
            I::Binder(b) => {
                // `hilite (A.Binder p _ x) = hilite p <> hilite x`.
                st.push(I::Bound(&b.name.0));
                if let Some(p) = &b.pattern {
                    st.push(I::Pat(p));
                }
            }
            I::Clause(c) => {
                // `hilite lhs <> hilite strippedPats <> hilite rhs <> hilite wh`.
                if let Some(wd) = &c.where_decls.decls {
                    st.push(I::Decl(wd));
                }
                if let Some(m) = &c.where_decls.module {
                    st.push(I::Module(m));
                }
                st.push(I::Rhs(&c.rhs));
                for p in c.stripped_pats.iter().rev() {
                    st.push(I::Pat(&p.in_pat));
                }
                st.push(I::Lhs(&c.lhs.core));
            }
            I::Rhs(r) => match r {
                a::RHS::RHS(r) => st.push(I::Expr(&r.expr)),
                a::RHS::AbsurdRHS => {}
                a::RHS::WithRHS(w) => {
                    // `hl es <> hl cs`; no highlighting of the with-function
                    // name.
                    for c in w.clauses.as_slice().iter().rev() {
                        st.push(I::Clause(c));
                    }
                    for e in w.exprs.as_slice().iter().rev() {
                        // `Named BindName (Arg Expr)`.
                        st.push(I::Expr(&e.thing.thing));
                        st.push(I::ArgInfo(&e.thing.info));
                        if let Some(n) = &e.name {
                            st.push(I::Emit(
                                n.range(),
                                name_asp(Some(NameKind::Argument), false),
                            ));
                        }
                    }
                }
                // `A.RewriteRHS eqs strippedPats rhs wh -> hl eqs <>
                // hl strippedPats <> hl rhs <> hl wh`, with
                // `WhereDecls m _ ds -> hl m <> hl ds`.
                a::RHS::RewriteRHS(rw) => {
                    if let Some(wd) = &rw.where_decls.decls {
                        st.push(I::Decl(wd));
                    }
                    if let Some(m) = &rw.where_decls.module {
                        st.push(I::Module(m));
                    }
                    st.push(I::Rhs(&rw.rhs));
                    for p in rw.stripped_pats.iter().rev() {
                        st.push(I::Pat(&p.in_pat));
                    }
                    for eq in rw.eqns.iter().rev() {
                        use agda_syntax::common::RewriteEqn as RE;
                        match eq {
                            // `Rewrite es -> hilite $ fmap snd es`.
                            RE::Rewrite(es) => {
                                for (_, e) in es.as_slice().iter().rev() {
                                    st.push(I::Expr(e));
                                }
                            }
                            // `Invert _x pes -> hilite pes`: each
                            // `Named n (p, e)` is the name as an argument
                            // (`hilite (Named mn e)`), then `p`, then `e`.
                            RE::Invert(_, pes) => {
                                for ne in pes.as_slice().iter().rev() {
                                    st.push(I::Expr(&ne.thing.1));
                                    st.push(I::Pat(&ne.thing.0));
                                    if let Some(n) = &ne.name {
                                        st.push(I::Emit(
                                            n.0.range(),
                                            name_asp(Some(NameKind::Argument), false),
                                        ));
                                    }
                                }
                            }
                            // `LeftLet pes -> hilite pes`.
                            RE::LeftLet(pes) => {
                                for (p, e) in pes.as_slice().iter().rev() {
                                    st.push(I::Expr(e));
                                    st.push(I::Pat(p));
                                }
                            }
                        }
                    }
                }
            },
            I::Lhs(l) => match l {
                a::LHSCore::LHSHead { def_name, pats } => {
                    for p in pats.iter().rev() {
                        Self::named_arg(st, p, I::Pat);
                    }
                    st.push(I::QName(def_name, None));
                }
                a::LHSCore::LHSProj { destructor, focus, pats } => {
                    for p in pats.iter().rev() {
                        Self::named_arg(st, p, I::Pat);
                    }
                    st.push(I::Amb(destructor, None));
                    Self::named_arg(st, focus, I::Lhs);
                }
                a::LHSCore::LHSWith { head, with_patterns, pats } => {
                    for p in pats.iter().rev() {
                        Self::named_arg(st, p, I::Pat);
                    }
                    for p in with_patterns.as_slice().iter().rev() {
                        st.push(I::Pat(&p.thing));
                        st.push(I::ArgInfo(&p.info));
                    }
                    st.push(I::Lhs(head));
                }
            },
            I::ModInfo(mi) => {
                // `singleAspect Symbol rAsTo <> maybe mempty hiliteAsName asName`.
                self.emit(mi.as_to.clone(), Aspects { aspect: Some(Aspect::Symbol), ..parser_based() });
                if let Some(n) = &mi.as_name {
                    self.hilite_cname(&[], n, &Range::None, None, |op| {
                        name_asp(Some(NameKind::Module), op)
                    });
                }
            }
            I::ImportDir(dir) => self.import_dir(dir, st),
            I::Pragma(p) => self.pragma(p, st),
            I::Let(b) => match b {
                a::LetBinding::LetBind(b) => push_all!(st, [
                    I::ArgInfo(&b.arg_info),
                    I::Bound(&b.name.0),
                    I::Expr(&b.ty),
                    I::Expr(&b.body)
                ]),
                a::LetBinding::LetAxiom(b) => push_all!(st, [
                    I::ArgInfo(&b.arg_info),
                    I::Bound(&b.name.0),
                    I::Expr(&b.ty)
                ]),
                a::LetBinding::LetPatBind(b) => push_all!(st, [
                    I::ArgInfo(&b.arg_info),
                    I::Pat(&b.pattern),
                    I::Expr(&b.body)
                ]),
                a::LetBinding::LetApply(b) => {
                    st.push(I::ImportDir(&b.directive));
                    match &b.application {
                        a::ModuleApplication::SectionApp(sa) => {
                            for e in sa.args.iter().rev() {
                                Self::named_arg(st, e, I::Expr);
                            }
                            st.push(I::Module(&sa.module));
                            for t in sa.telescope.iter().rev() {
                                st.push(I::TBind(t));
                            }
                        }
                        a::ModuleApplication::RecordModuleInstance(m) => st.push(I::Module(m)),
                    }
                    st.push(I::Module(&b.name));
                    st.push(single_aspect(Aspect::Symbol, b.erased.range()));
                    st.push(I::ModInfo(&b.info));
                }
                a::LetBinding::LetOpen(b) => push_all!(st, [
                    I::ModInfo(&b.info),
                    I::Module(&b.name),
                    I::ImportDir(&b.directive)
                ]),
            },
            I::Resolved(r) => match r {
                ResolvedName::VarName { var, .. } => self.hilite_bound(var),
                ResolvedName::DefinedName(_, x, _) => self.hilite_qname(None, &x.name),
                // `FieldName xs -> hiliteProjection $ A.ambigName xs`.  An
                // ambiguous name here is highlighted as upstream does: every
                // candidate with the one kind, and a definition site only if
                // they all share it.  No pragma stores a disambiguation.
                ResolvedName::FieldName(xs) => {
                    let amb = AmbiguousQName::ambig_name(xs.clone());
                    self.hilite_ambiguous(Some(NameKind::Field), &amb)
                }
                // `ConstructorName i xs -> hiliteAmbiguousQName k $ A.ambigName
                // xs where k = kindOfNameToNameKind <$> exactConName i`.
                ResolvedName::ConstructorName(is, xs) => {
                    let amb = AmbiguousQName::ambig_name(xs.clone());
                    let k = agda_syntax::scope::base::exact_con_name(is.iter().copied())
                        .map(kind_of_name_to_name_kind);
                    if k.is_none() && amb.is_ambiguous() {
                        // Then upstream takes the kind of the *first*
                        // candidate (`listToMaybe`), and that order is the
                        // scope's.  Refuse unless every candidate's kind
                        // agrees, so that the order cannot matter.
                        let mut kinds = Vec::new();
                        for q in amb.get_ambiguous().iter() {
                            if let Some(kq) = self.kind_of(q) {
                                kinds.push(kq);
                            }
                        }
                        if kinds.windows(2).any(|w| w[0] != w[1]) {
                            return self.refuse(
                                "an ambiguous constructor name of mixed kinds in a pragma",
                            );
                        }
                    }
                    self.hilite_ambiguous(k, &amb)
                }
                ResolvedName::PatternSynResName(xs) => {
                    let amb = AmbiguousQName::ambig_name(xs.clone());
                    self.hilite_ambiguous(
                        Some(NameKind::Constructor(Induction::Inductive)),
                        &amb,
                    )
                }
                ResolvedName::UnknownName => {}
            },
        }
    }

    fn decl<'b>(&mut self, d: &'b Declaration, st: &mut Vec<Item<'b>>) {
        use Item as I;
        match d {
            Declaration::Axiom(x) => {
                push_all!(st, [I::ArgInfo(&x.arg_info), I::QName(&x.name, None), I::Expr(&x.ty)])
            }
            Declaration::Generalize(x) => {
                push_all!(st, [I::ArgInfo(&x.arg_info), I::QName(&x.name, None), I::Expr(&x.ty)])
            }
            Declaration::Field(x) => {
                // `hlField x <> hl e`: `hiliteField (concreteQualifier x)
                // (concreteBase x) (Just $ nameBindingSite x)`.
                st.push(I::Expr(&x.ty.thing));
                st.push(I::ArgInfo(&x.ty.info));
                let quals: Vec<agda_syntax::concrete::name::Name> =
                    x.name.module_name.to_list().iter().map(|n| n.concrete.clone()).collect();
                let bs = x.name.name.binding_site.clone();
                self.hilite_cname(&quals, &x.name.name.concrete, &Range::None, Some(&bs), |op| {
                    name_asp(Some(NameKind::Field), op)
                });
            }
            Declaration::Primitive(x) => {
                push_all!(st, [I::QName(&x.name, None), I::ArgInfo(&x.ty.info), I::Expr(&x.ty.thing)])
            }
            Declaration::Mutual(m) => {
                for x in m.decls.as_slice().iter().rev() {
                    st.push(I::Decl(x));
                }
            }
            Declaration::Section(s) => {
                for x in s.decls.iter().rev() {
                    st.push(I::Decl(x));
                }
                for b in s.telescope.telescope.iter().rev() {
                    st.push(I::TBind(b));
                }
                st.push(I::Module(&s.name));
                st.push(single_aspect(Aspect::Symbol, s.erased.range()));
            }
            Declaration::Apply(x) => {
                st.push(I::ImportDir(&x.directive));
                match &x.application {
                    a::ModuleApplication::SectionApp(sa) => {
                        for e in sa.args.iter().rev() {
                            Self::named_arg(st, e, I::Expr);
                        }
                        st.push(I::Module(&sa.module));
                        for b in sa.telescope.iter().rev() {
                            st.push(I::TBind(b));
                        }
                    }
                    a::ModuleApplication::RecordModuleInstance(m) => st.push(I::Module(m)),
                }
                st.push(I::Module(&x.name));
                st.push(single_aspect(Aspect::Symbol, x.erased.range()));
                st.push(I::ModInfo(&x.info));
            }
            Declaration::Import(x) => {
                push_all!(st, [I::ModInfo(&x.info), I::Module(&x.name), I::ImportDir(&x.directive)])
            }
            Declaration::Open(x) => {
                push_all!(st, [I::ModInfo(&x.info), I::Module(&x.name), I::ImportDir(&x.directive)])
            }
            Declaration::FunDef(f) => {
                for c in f.clauses.as_slice().iter().rev() {
                    st.push(I::Clause(c));
                }
                st.push(I::QName(&f.name, None));
            }
            Declaration::DataSig(x) => {
                st.push(I::Expr(&x.ty));
                for b in x.telescope.telescope.iter().rev() {
                    st.push(I::TBind(b));
                }
                st.push(I::QName(&x.name, None));
                st.push(single_aspect(Aspect::Symbol, x.erased.range()));
            }
            Declaration::DataDef(x) => {
                for c in x.constructors.iter().rev() {
                    st.push(I::Decl(c));
                }
                for b in x.params.params.iter().rev() {
                    st.push(I::LamB(b));
                }
                st.push(I::QName(&x.name, None));
            }
            Declaration::RecSig(x) => {
                st.push(I::Expr(&x.ty));
                for b in x.telescope.telescope.iter().rev() {
                    st.push(I::TBind(b));
                }
                st.push(I::QName(&x.name, None));
                st.push(single_aspect(Aspect::Symbol, x.erased.range()));
            }
            Declaration::RecDef(x) => {
                // `hl x <> hl dir <> hl bs <> hl e <> hl ds`.
                for c in x.decls.iter().rev() {
                    st.push(I::Decl(c));
                }
                st.push(I::Expr(&x.ty));
                for b in x.params.params.iter().rev() {
                    st.push(I::LamB(b));
                }
                if let a::RecordConName::NamedRecCon(c) = &x.directives.constructor {
                    st.push(I::QName(c, None));
                }
                st.push(I::QName(&x.name, None));
            }
            Declaration::PatternSynDef(x) => {
                st.push(I::PatV(&x.pattern));
                for b in x.params.iter().rev() {
                    st.push(I::Bound(&b.thing.0));
                }
                st.push(I::QName(&x.name, None));
            }
            // `A.UnquoteDecl _mi _di xs e -> hl xs <> hl e`,
            // `A.UnquoteDef _di xs e -> hl xs <> hl e`.
            Declaration::UnquoteDecl(x) => {
                st.push(I::Expr(&x.expr));
                for q in x.names.iter().rev() {
                    st.push(I::QName(q, None));
                }
            }
            Declaration::UnquoteDef(x) => {
                st.push(I::Expr(&x.expr));
                for q in x.names.iter().rev() {
                    st.push(I::QName(q, None));
                }
            }
            // `A.UnquoteData _i xs _uc _j cs e -> hl xs <> hl cs <> hl e`.
            Declaration::UnquoteData(x) => {
                st.push(I::Expr(&x.expr));
                for q in x.con_names.iter().rev() {
                    st.push(I::QName(q, None));
                }
                st.push(I::QName(&x.name, None));
            }
            Declaration::ScopedDecl(s) => {
                for x in s.decls.as_slice().iter().rev() {
                    st.push(I::Decl(x));
                }
            }
            Declaration::Pragma(p) => st.push(I::Pragma(&p.pragma)),
            Declaration::UnfoldingDecl(u) => {
                for q in u.names.iter().rev() {
                    st.push(I::QName(q, None));
                }
            }
        }
    }

    fn pragma<'b>(&mut self, p: &'b a::Pragma, st: &mut Vec<Item<'b>>) {
        use Item as I;
        let kw = |r: Range| single_aspect(Aspect::Keyword, r);
        match p {
            a::Pragma::OptionsPragma(_) => {}
            a::Pragma::BuiltinPragma(b) => push_all!(st, [kw(b.0.range.clone()), I::Resolved(&b.1)]),
            a::Pragma::BuiltinNoDefPragma(b) => push_all!(st, [
                kw(b.0.range.clone()),
                I::QName(&b.2, Some(kind_of_name_to_name_kind(b.1)))
            ]),
            a::Pragma::CompilePragma(b) => push_all!(st, [kw(b.0.range.clone()), I::QName(&b.1, None)]),
            // Upstream master's `A.ForeignPragma b _foreign -> singleAspect
            // Keyword b` arrived with the fix for #8647 (26576a81ea), which
            // the 2.9.0 release does not contain: there a FOREIGN pragma
            // never reaches abstract syntax, so its backend name keeps only
            // the lexer's `Pragma` aspect.  The `agda` 2.9.0 binary is the
            // reference, so nothing is highlighted here.
            a::Pragma::ForeignPragma(_) => {}
            a::Pragma::RewritePragma(b) => {
                for q in b.1.iter().rev() {
                    st.push(I::QName(q, None));
                }
                st.push(kw(b.0.clone()));
            }
            a::Pragma::StaticPragma(q)
            | a::Pragma::InjectivePragma(q)
            | a::Pragma::InjectiveForInferencePragma(q)
            | a::Pragma::NotProjectionLikePragma(q)
            | a::Pragma::InlinePragma(_, q) => st.push(I::QName(q, None)),
            a::Pragma::OverlapPragma(b) => st.push(I::QName(&b.0, None)),
            a::Pragma::DisplayPragma(dp) => {
                st.push(I::Expr(&dp.expr));
                for p in dp.pats.iter().rev() {
                    Self::named_arg(st, p, I::Pat);
                }
                st.push(I::QName(&dp.name, None));
            }
        }
    }

    fn import_dir<'b>(&mut self, dir: &'b a::ImportDirective, st: &mut Vec<Item<'b>>) {
        use agda_syntax::common::{ImportedName, Using};
        // `hilite using <> hilite hiding <> hilite renaming`; processed
        // eagerly in that order (the parts are names only, so nothing nests).
        let _ = st;
        let imported = |h: &mut Self, x: &ImportedName<QName, ModuleName>| match x {
            ImportedName::ImportedModule(m) => h.hilite_module(m),
            ImportedName::ImportedName(n) => h.hilite_qname(None, n),
        };
        if let Using::Using(xs) = &dir.using {
            for x in xs {
                imported(self, x);
            }
        }
        for x in &dir.hiding {
            imported(self, x);
        }
        for r in &dir.renaming {
            imported(self, &r.from);
            self.emit(r.to_range.clone(), Aspects { aspect: Some(Aspect::Symbol), ..parser_based() });
            match &r.to {
                // `RenamingTo q`: the kind, and no binding site (#4952).
                ImportedName::ImportedName(q) => {
                    let k = self.kind_of(q);
                    self.hilite_aname(q, false, move |op| name_asp(k, op));
                }
                ImportedName::ImportedModule(m) => {
                    for n in m.to_list() {
                        self.hilite_cname(&[], &n.concrete, &Range::None, None, |op| {
                            name_asp(Some(NameKind::Module), op)
                        });
                    }
                }
            }
        }
    }

    fn expr<'b>(&mut self, e: &'b Expr, st: &mut Vec<Item<'b>>) {
        use Item as I;
        match e {
            Expr::Var(x) => self.hilite_bound(x),
            Expr::Def_(d) => self.hilite_qname(None, &d.name),
            // Issue #4604: not `hiliteProjection`.
            Expr::Proj(p) => self.hilite_ambiguous(None, &p.name),
            Expr::Con(c) => self.hilite_ambiguous(None, c),
            Expr::PatternSyn(c) => {
                self.hilite_ambiguous(Some(NameKind::Constructor(Induction::Inductive)), c)
            }
            Expr::Macro(q) => self.hilite_qname(Some(NameKind::Macro), q),
            Expr::Lit(l) => self.literal(&l.literal),
            Expr::QuestionMark(_) | Expr::Underscore(_) => {}
            Expr::Dot(d) => st.push(I::Expr(&d.expr)),
            Expr::App(app) => {
                Self::named_arg(st, &app.arg, I::Expr);
                st.push(I::Expr(&app.fun));
            }
            Expr::WithApp(w) => {
                for x in w.args.as_slice().iter().rev() {
                    st.push(I::Expr(x));
                }
                st.push(I::Expr(&w.fun));
            }
            Expr::Lam(l) => {
                st.push(I::Expr(&l.body));
                st.push(I::LamB(&l.binding));
            }
            Expr::AbsurdLam(_) => {}
            Expr::ExtendedLam(x) => {
                // No highlighting of the generated extended lambda name.
                for c in x.clauses.as_slice().iter().rev() {
                    st.push(I::Clause(c));
                }
                st.push(single_aspect(Aspect::Symbol, x.erased.range()));
            }
            Expr::Pi(p) => {
                st.push(I::Expr(&p.body));
                for b in p.telescope.as_slice().iter().rev() {
                    st.push(I::TBind(b));
                }
            }
            Expr::Generalized(g) => st.push(I::Expr(&g.body)),
            Expr::Fun(f) => push_all!(st, [
                I::ArgInfo(&f.domain.info),
                I::Expr(&f.domain.thing),
                I::Expr(&f.codomain)
            ]),
            Expr::Let(l) => {
                st.push(I::Expr(&l.body));
                for x in l.bindings.as_slice().iter().rev() {
                    st.push(I::Let(x));
                }
            }
            // `A.Rec _kwr _r ass -> hl ass`: a field assignment is
            // `hiliteField [] x Nothing <> hilite e`, a module part
            // `hilite m`.
            Expr::Rec(r) => {
                for x in r.assigns.iter().rev() {
                    match x {
                        a::RecordAssign::Field(f) => {
                            st.push(I::Expr(&f.expr));
                            st.push(I::FieldName(&f.name));
                        }
                        a::RecordAssign::Module(m, _) => st.push(I::Module(m)),
                    }
                }
            }
            // `A.RecUpdate _kwr _r e ass -> hl e <> hl ass`.
            Expr::RecUpdate(r) => {
                for f in r.assigns.iter().rev() {
                    st.push(I::Expr(&f.expr));
                    st.push(I::FieldName(&f.name));
                }
                st.push(I::Expr(&r.expr));
            }
            // `A.RecWhere _kwr _r e ass -> hl e`: the bindings only.
            Expr::RecWhere(r) => {
                for x in r.bindings.iter().rev() {
                    st.push(I::Let(x));
                }
            }
            // `A.RecUpdateWhere _k _r e bs _ -> hl e <> hl bs`.
            Expr::RecUpdateWhere(r) => {
                for x in r.bindings.iter().rev() {
                    st.push(I::Let(x));
                }
                st.push(I::Expr(&r.expr));
            }
            Expr::ScopedExpr(s) => st.push(I::Expr(&s.expr)),
            Expr::Quote(_) | Expr::QuoteTerm(_) | Expr::Unquote(_) => {}
            Expr::DontCare(e) => st.push(I::Expr(e)),
            Expr::Qualified(q) => push_all!(st, [I::Module(&q.module), I::Expr(&q.expr)]),
            Expr::Highlighted(_) => self.refuse("a pre-highlighted expression"),
        }
    }

    fn literal(&mut self, l: &agda_syntax::literal::Literal) {
        // `LitQName x -> hilite x`; every other literal highlights to nothing.
        if let agda_syntax::literal::Literal::LitQName(q) = l {
            self.hilite_qname(None, q);
        }
    }

    fn pat<'b>(&mut self, p: &'b Pattern, st: &mut Vec<Item<'b>>) {
        use Item as I;
        match p {
            Pattern::VarP(x) => self.hilite_bound(&x.0),
            Pattern::ConP(c) => {
                for x in c.args.iter().rev() {
                    Self::named_arg(st, x, I::Pat);
                }
                st.push(I::Amb(&c.name, Some(NameKind::Constructor(Induction::Inductive))));
            }
            Pattern::ProjP(x) => self.hilite_ambiguous(Some(NameKind::Field), &x.name),
            Pattern::DefP(x) => {
                for y in x.args.iter().rev() {
                    Self::named_arg(st, y, I::Pat);
                }
                st.push(I::Amb(&x.name, None));
            }
            Pattern::WildP(_) | Pattern::AbsurdP(_) => {}
            Pattern::AsP(x) => {
                st.push(I::Pat(&x.pattern));
                st.push(I::Bound(&x.name.0));
            }
            Pattern::DotP(x) => match x.expr.is_proj_p() {
                None => {
                    st.push(I::Expr(&x.expr));
                    st.push(I::Emit(
                        x.info.0.clone(),
                        Aspects {
                            other_aspects: [OtherAspect::DottedPattern].into_iter().collect(),
                            ..parser_based()
                        },
                    ));
                }
                Some((_, qs)) => self.hilite_ambiguous(Some(NameKind::Field), &qs),
            },
            Pattern::LitP(l) => self.literal(&l.literal),
            Pattern::PatternSynP(x) => {
                for y in x.args.iter().rev() {
                    Self::named_arg(st, y, I::Pat);
                }
                st.push(I::Amb(&x.name, Some(NameKind::Constructor(Induction::Inductive))));
            }
            // `A.RecP _kwr _r ps -> hl ps`, each `hiliteField [] x Nothing
            // <> hilite p`.
            Pattern::RecP(r) => {
                for f in r.fields.iter().rev() {
                    st.push(I::Pat(&f.expr));
                    st.push(I::FieldName(&f.name));
                }
            }
            Pattern::EqualP(x) => {
                for (l, r) in x.equations.as_slice().iter().rev() {
                    st.push(I::Expr(r));
                    st.push(I::Expr(l));
                }
            }
            Pattern::WithP(x) => st.push(I::Pat(&x.pattern)),
        }
    }

    /// `Pattern' Void`: a pattern synonym's right-hand side.
    fn pat_v<'b>(&mut self, p: &'b Pattern<a::Void>, st: &mut Vec<Item<'b>>) {
        use Item as I;
        match p {
            Pattern::VarP(x) => self.hilite_bound(&x.0),
            Pattern::ConP(c) => {
                for x in c.args.iter().rev() {
                    st.push(I::PatV(&x.thing.thing));
                    if let Some(n) = &x.thing.name {
                        st.push(I::Emit(n.range(), name_asp(Some(NameKind::Argument), false)));
                    }
                    st.push(I::ArgInfo(&x.info));
                }
                st.push(I::Amb(&c.name, Some(NameKind::Constructor(Induction::Inductive))));
            }
            Pattern::ProjP(x) => self.hilite_ambiguous(Some(NameKind::Field), &x.name),
            Pattern::DefP(x) => {
                for y in x.args.iter().rev() {
                    st.push(I::PatV(&y.thing.thing));
                    if let Some(n) = &y.thing.name {
                        st.push(I::Emit(n.range(), name_asp(Some(NameKind::Argument), false)));
                    }
                    st.push(I::ArgInfo(&y.info));
                }
                st.push(I::Amb(&x.name, None));
            }
            Pattern::WildP(_) | Pattern::AbsurdP(_) => {}
            Pattern::AsP(x) => {
                st.push(I::PatV(&x.pattern));
                st.push(I::Bound(&x.name.0));
            }
            Pattern::LitP(l) => self.literal(&l.literal),
            Pattern::WithP(x) => st.push(I::PatV(&x.pattern)),
            // `A.PatternSynP _r qs es -> hilitePatternSynonym qs <> hl es`.
            Pattern::PatternSynP(x) => {
                for y in x.args.iter().rev() {
                    st.push(I::PatV(&y.thing.thing));
                    if let Some(n) = &y.thing.name {
                        st.push(I::Emit(n.range(), name_asp(Some(NameKind::Argument), false)));
                    }
                    st.push(I::ArgInfo(&y.info));
                }
                st.push(I::Amb(&x.name, Some(NameKind::Constructor(Induction::Inductive))));
            }
            // `A.RecP _kwr _r ps -> hl ps`.
            Pattern::RecP(r) => {
                for f in r.fields.iter().rev() {
                    st.push(I::PatV(&f.expr));
                    st.push(I::FieldName(&f.name));
                }
            }
            // `A.EqualP _r ps -> hl ps`: pairs of `Void`, which highlight to
            // nothing.
            Pattern::EqualP(_) => {}
            // `A.DotP r e` with `e : Void` cannot be built.
            Pattern::DotP(_) => self.refuse("this pattern in a pattern synonym"),
        }
    }

    fn emit(&mut self, r: Range, m: Aspects) {
        if r.intervals().is_empty() {
            return;
        }
        self.out.push((r, m));
    }

    /// `hiliteQName` (`FromAbstract.hs`).
    fn hilite_qname(&mut self, mkind: Option<NameKind>, q: &QName) {
        let s = q.name.concrete.to_string();
        if s.starts_with(".extendedlambda") || s.starts_with(".absurdlambda") {
            return;
        }
        let kind = match mkind {
            Some(k) => Some(k),
            None => self.kind_of(q),
        };
        self.hilite_aname(q, true, move |op| name_asp(kind, op));
    }

    /// `hiliteAmbiguousQName`: the first known kind; the binding site only
    /// if all candidates agree on it.
    fn hilite_ambiguous(&mut self, mkind: Option<NameKind>, x: &AmbiguousQName) {
        let qs = x.get_ambiguous();
        let kind = match mkind {
            Some(k) => Some(k),
            None => {
                let mut found = None;
                for q in qs.iter() {
                    if let Some(k) = self.kind_of(q) {
                        found = Some(k);
                        break;
                    }
                }
                found
            }
        };
        let first = qs.head().name.binding_site.clone();
        let include = qs.iter().all(|q| q.name.binding_site == first);
        for q in qs.iter() {
            self.hilite_aname(q, include, move |op| name_asp(kind, op));
        }
    }

    /// `hiliteBound`.
    fn hilite_bound(&mut self, x: &Name) {
        let bs = x.binding_site.clone();
        self.hilite_cname(&[], &x.concrete, &Range::None, Some(&bs), |op| {
            name_asp(Some(NameKind::Bound), op)
        });
    }

    /// `hiliteModule` with `hilite (A.MName xs)`'s `isTopLevelModule`.
    fn hilite_module(&mut self, m: &ModuleName) {
        let xs = m.to_list();
        let Some((last, init)) = xs.split_last() else {
            return;
        };
        // `case mapMaybe (P.rangeModule . A.nameBindingSite) xs of
        //    [] -> False; top : _ -> rawTopLevelModuleName top ==
        //    rawTopLevelModuleNameForModuleName m`.
        let is_top = match xs.iter().find_map(|n| {
            let r = &n.binding_site;
            if r.is_none() {
                return None;
            }
            module_of(r.file(), &self.files)
        }) {
            None => false,
            // Upstream names a `module _ where` file module after its file
            // (`ConcreteToAbstract.hs:1531`), and so does the scope checker
            // here when it is told the file's name (it keeps `_` otherwise).
            // The file's own record of its module name
            // ([`module_of`]) is still the header as written, `_`, so the two
            // are not compared: a one-part module name is always a file's
            // top module.
            Some(_) if xs.len() == 1 => true,
            Some(top) => {
                let parts: Vec<String> = xs.iter().map(|n| n.concrete.to_string()).collect();
                top.to_string() == parts.join(".")
            }
        };
        let quals: Vec<agda_syntax::concrete::name::Name> =
            init.iter().map(|n| n.concrete.clone()).collect();
        let mr = if is_top {
            let f = last.binding_site.file();
            if last.binding_site.is_none() {
                Range::None
            } else {
                Range::beginning_of_file(f)
            }
        } else {
            last.binding_site.clone()
        };
        self.hilite_cname(&quals, &last.concrete, &Range::None, Some(&mr), |op| {
            name_asp(Some(NameKind::Module), op)
        });
    }

    /// `hiliteAName` (`FromAbstract.hs`): the name, then its notation.
    fn hilite_aname(&mut self, x: &QName, include: bool, asp: impl Fn(bool) -> Aspects) {
        let quals: Vec<agda_syntax::concrete::name::Name> =
            x.module_name.to_list().iter().map(|n| n.concrete.clone()).collect();
        let fix = &x.name.fixity;
        // `rangeOfFixityDeclaration`.
        let fr = if self.range_in_top(&fix.name_range) && !fix.name_range.is_none() {
            fix.name_range.clone()
        } else {
            Range::None
        };
        let mut bs = x.name.binding_site.clone();
        // A name with no range to highlight at all (`hiliteCName` emits at
        // `fr` and `getRange (x : xs)` only), such as `highlightExpr`'s
        // `dummy` axiom name, produces nothing whatever its binding site:
        // there is no site to look up.
        let nowhere = fr.is_none() && x.name.concrete.range().is_none() && quals.iter().all(|q| q.range().is_none());
        if include && bs.is_none() && !nowhere && !self.in_top_module(x) {
            // A name of another file read back from an interface's
            // signature: upstream serialises its binding site
            // (`SerialisedRange`), this port's term tables do not
            // (`serialise::tables`).  The scope tables do, and the scope
            // holds the same `A.Name` (same `NameId`), so the site is read
            // from there.  A name in no scope is refused.
            match imported_binding_site(self.tc, x.name.id) {
                Some(r) => bs = r,
                None => {
                    return self.refuse("a name of another module whose binding site is in no scope");
                }
            }
        }
        self.hilite_cname(&quals, &x.name.concrete, &fr, if include { Some(&bs) } else { None }, &asp);
        // `notationFile`.
        let notation = &fix.notation;
        let nr = agda_syntax::position::fuse_ranges(notation.iter().map(|p| p.range()));
        if !nr.is_none() && self.range_in_top(&nr) {
            let bound = name_asp(Some(NameKind::Bound), false);
            for part in notation {
                match part {
                    NotationPart::VarPart { range, position } => {
                        self.emit(range.clone(), bound.clone());
                        self.emit(position.range.clone(), bound.clone());
                    }
                    NotationPart::HolePart { range, hole } => {
                        self.emit(range.clone(), bound.clone());
                        self.emit(hole.range(), bound.clone());
                    }
                    NotationPart::WildPart(_) => {}
                    NotationPart::IdPart(s) => self.emit(s.range.clone(), asp(false)),
                }
            }
        }
    }

    /// `hiliteCName` (`FromAbstract.hs`, formerly `nameToFile`).
    fn hilite_cname(
        &mut self,
        xs: &[agda_syntax::concrete::name::Name],
        x: &agda_syntax::concrete::name::Name,
        fr: &Range,
        mr: Option<&Range>,
        asp: impl Fn(bool) -> Aspects,
    ) {
        // `all (== Just currentModule) (mapMaybe (rangeModule' . getRange) (x : xs))`.
        let ok = std::iter::once(x).chain(xs.iter()).all(|n| {
            let r = n.range();
            r.is_none() || self.range_in_top(&r)
        });
        if !ok {
            return;
        }
        let aspects = asp(x.is_operator());
        let site = mr.and_then(|r| {
            let start = r.start()?;
            let f = r.file();
            let module = module_of(f, &self.files)?;
            if let Some(p) = f.path() {
                if !self.module_paths.iter().any(|(m, _)| *m == module) {
                    self.module_paths.push((module.clone(), p));
                }
            }
            // Andreas, 2017-06-16, Issue #2604: symbolic anchors, of the
            // form `LocalModule.NestedModule.identifier`: the qualifiers
            // less the top-level module's own parts, which the HTML file
            // name already says.  None for a bound variable or the like
            // (`isLocalAspect`; if in doubt, local), nor for a name under
            // an anonymous module, whose anchor would not be unique.
            let qualifiers = xs.get(module.parts.len()..).unwrap_or(&[]);
            let local = match &aspects.aspect {
                Some(agda_syntax::common::aspect::Aspect::Name(Some(k), _)) => matches!(
                    k,
                    NameKind::Bound | NameKind::Generalizable | NameKind::Argument
                ),
                _ => true,
            };
            use agda_syntax::concrete::name::IsNoName as _;
            let anchor = if local || x.is_no_name() || qualifiers.iter().any(|q| q.is_underscore()) {
                None
            } else {
                // `prettyShow $ foldr C.Qual (C.QName x) qualifiers`.
                let mut s = String::new();
                for q in qualifiers {
                    s.push_str(&q.to_string());
                    s.push('.');
                }
                s.push_str(&x.to_string());
                Some(s)
            };
            Some(DefinitionSite {
                module,
                pos: start.pos,
                here: *r == x.range(),
                anchor,
            })
        });
        // `frFile`: the fixity declaration, with a definition site that is
        // not "here".
        let fr_site = site.clone().map(|mut d| {
            d.here = false;
            d
        });
        self.emit(fr.clone(), Aspects { definition_site: fr_site, ..aspects.clone() });
        // `rs = getRange (x : xs)`.
        let mut rs = x.range();
        for q in xs {
            rs = rs.fuse(&q.range());
        }
        self.emit(rs, Aspects { definition_site: site, ..aspects });
    }
}

thread_local! {
    /// The binding sites of every name in the last whole scope asked about,
    /// keyed by `NameId`, with that scope (kept alive, so the pointer
    /// comparison cannot be fooled by reuse).
    static SCOPE_SITES: std::cell::RefCell<
        Option<(
            std::rc::Rc<agda_syntax::scope::base::ScopeInfo>,
            std::rc::Rc<std::collections::HashMap<agda_syntax::common::NameId, Range>>,
        )>,
    > = const { std::cell::RefCell::new(None) };
}

/// The binding site the installed scope records for the name `id`: every
/// module's scope (`scopeModules`, the imported ones included), every name
/// space.  `None` if no scope is installed or no scope names it.
fn imported_binding_site(tc: &Tc<'_>, id: agda_syntax::common::NameId) -> Option<Range> {
    let scope = tc.st.whole_scope()?;
    SCOPE_SITES.with(|c| {
        let mut c = c.borrow_mut();
        let fresh = !matches!(&*c, Some((s, _)) if std::rc::Rc::ptr_eq(s, &scope));
        if fresh {
            let mut m = std::collections::HashMap::new();
            for s in scope.modules.values() {
                for ns in s.name_spaces.iter() {
                    for xs in ns.names.values() {
                        for an in xs.iter() {
                            let n = &an.name.name;
                            if !n.binding_site.is_none() {
                                m.entry(n.id).or_insert_with(|| n.binding_site.clone());
                            }
                        }
                    }
                }
            }
            *c = Some((scope, std::rc::Rc::new(m)));
        }
        c.as_ref().and_then(|(_, m)| m.get(&id).cloned())
    })
}

/// `rangeFileName`: the module a range file holds, by its registered name or
/// else by its path in the load's file table.
fn module_of(
    f: SrcFile,
    files: &[(agda_utils::AbsolutePath, TopLevelModuleName<()>)],
) -> Option<TopLevelModuleName<()>> {
    if let Some(m) = f.module_name() {
        return Some(m);
    }
    let p = f.path()?;
    files.iter().find(|(q, _)| *q == p).map(|(_, m)| m.clone())
}

/// Does checking these declarations make no call that `traceCall` would
/// highlight at level `Interactive` (`TypeChecking/Monad/Trace.hs:188`)?
///
/// At `Interactive`, every traced call whose `highlightCall` holds is wrapped
/// in `highlightAsTypeChecked`, which prints `typechecks` chunks as checking
/// proceeds.  Those chunks are not produced by this port, so an `Interactive`
/// load is answered only when there can be none: the declarations are
/// imports, opens and parameterless sections of those (`checkDecl`'s own
/// `setCurrentRange` is a `SetRange` call, which is not highlighted, and
/// `checkImportDirective` makes no call).
pub fn interactive_trivial(ds: &[Declaration]) -> bool {
    let mut stack: Vec<&Declaration> = ds.iter().collect();
    while let Some(d) = stack.pop() {
        match d {
            Declaration::Import(_) => {}
            Declaration::Open(o) if o.directive.renaming.is_empty() => {}
            Declaration::ScopedDecl(s) => stack.extend(s.decls.as_slice().iter()),
            Declaration::Section(s) if s.telescope.telescope.is_empty() => {
                stack.extend(s.decls.iter())
            }
            _ => return false,
        }
    }
    true
}
