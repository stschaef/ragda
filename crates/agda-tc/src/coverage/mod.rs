//! `Agda.TypeChecking.Coverage.*`: does a definition's clauses cover every
//! case?
//!
//! | upstream | here |
//! |---|---|
//! | `Coverage/SplitTree.hs` | [`split_tree`] |
//! | `Coverage/SplitPattern.hs` | [`split_pattern`] |
//! | `Coverage/Match.hs` | the `match` submodule |
//! | `Coverage/SplitClause.hs` | [`split_clause`] |
//! | `Coverage.hs`'s splitting half | [`split`] |
//! | `Coverage.hs`'s `cover`/`coverageCheck` | this module |
//! | `Coverage/Cubical.hs` | not ported; see below |
//!
//! # Why the verdict type has three cases
//!
//! An incomplete pattern match accepted as complete is not a cosmetic defect:
//! it lets a user write a total function that is not total, and from that a
//! proof of anything.  Coverage is the single place in this project where a
//! wrong *accept* is most dangerous, so the answer type is arranged so that a
//! wrong accept cannot be spelled.
//!
//! [`Coverage`] has three variants and exactly one of them —
//! [`Coverage::Covered`] — licenses acceptance.  [`Coverage::is_covered`] is
//! `true` for that one and nothing else, and it is the only accessor a caller
//! should branch on.  The other two are [`Coverage::Incomplete`] (we know
//! which cases are missing) and [`Coverage::CannotDecide`] (the analysis did
//! not finish).
//!
//! The verdict is not built by hand anywhere.  The only way to obtain one is
//! [`CoverResult::verdict`], which
//!
//! 1. checks [`CoverResult::incompleteness`] **first**, before it looks at the
//!    missing-clause list at all — exactly as
//!    [`decide_positivity`](crate::positivity::decide_positivity) checks
//!    `graph.is_complete()` before it consults the closure; and only then
//! 2. checks whether any case is missing.
//!
//! And the belt-and-braces half, which is the analogue of positivity's
//! `give_up` emitting a `Mixed` self-edge as well as recording the
//! incompleteness: `CoverResult::give_up` is the *only* writer of the
//! incompleteness list, and it also pushes a
//! [`MissingClause`] marked [`MissingClause::unanalysed`].  So a caller that
//! ignored the verdict entirely and merely asked "is `missing()` empty?" is
//! still told "no" rather than being told the match is complete.  There is no
//! path from an unfinished analysis to `Covered`.
//!
//! The same discipline applies inside: every `__IMPOSSIBLE__` upstream reaches
//! by an argument this port cannot reproduce, every construct `Rules/LHS` does
//! not support, and every answer the index unifier cannot give becomes
//! [`TCErr::NotImplemented`], which [`cover`] converts into a `give_up`.  Not
//! one of them falls through to "covered".
//!
//! # Status: this runs on real source
//!
//! It is wired at upstream's own call site.  `coverageCheck` is called from
//! **`CompiledClause/Compile.hs`'s `compileClauses`**, which takes a
//! `Maybe (QName, Type)` and coverage-checks when it is `Just`;
//! [`compile_clauses`](crate::compiled_clause::compile_clauses) is that
//! function here and now has the same parameter.
//! [`compile_definition`](crate::compiled_clause::compile_definition) passes
//! `Some((name, type))` for a `Defn::Function` — upstream's `checkFunDef'`
//! call — and `None` for a `Defn::Primitive`, whose clauses `Primitive.hs`
//! builds rather than the user.
//!
//! The verdict ladder lives on `compile_clauses` and is the one
//! `rules/decl.rs`'s `check_positivity` uses for positivity: `Covered`
//! proceeds, `Incomplete` is `TypeError::CoverageIssue` (exit 42, the tag the
//! `test/Fail` goldens carry), `CannotDecide` is [`TCErr::NotImplemented`]
//! (exit 86).  It reads the verdict through [`CoverResult::verdict`] and
//! never the `missing()` list.
//!
//! What this cost `rules/def.rs` is that its `is_trivially_covering`
//! stand-in — one clause, every pattern a `VarP`, everything else refused —
//! is **deleted**.  Definitions that used to be refused for want of a
//! coverage checker are now decided by one where it can decide, and refused
//! with the same exit code where it cannot.
//!
//! Two things still stand between a `test/Fail` case with a `[CoverageIssue]`
//! golden and that verdict, and neither is in this module:
//!
//! * `rules/def.rs`'s **termination** stand-in, `calls_an_incomplete_function`,
//!   runs before the definition is added to the signature and therefore
//!   before this check. A *recursive* non-covering function is refused there,
//!   at exit 86, and never reaches coverage. Upstream's termination check is
//!   a mutual-block post-pass that runs *after* `compileClauses`, so this is
//!   an ordering the port imposes and the missing `TermCheck.hs` is what pays
//!   for it.
//! * the fragment `rules/lhs.rs` elaborates. A clause this port cannot
//!   left-hand-side-check never produces a `Clause` for coverage to look at.
//!
//! `rules::data::warn_checks_not_run` names the termination checker only and
//! is emitted per data/record type; it never claimed coverage did not run, so
//! nothing there changes.
//!
//! [`TCErr::NotImplemented`]: crate::monad::base::TCErr::NotImplemented
//!
//!
//! # What is not ported, and why
//!
//! | upstream | why |
//! |---|---|
//! | `Coverage/Cubical.hs` in its entirety (`createMissingHCompClause`, `createMissingIndexedClauses`, `computeHCompSplit`) | needs `primHComp`/`primTransp` and the left inverse from `Unify/LeftInverse.hs`, none of which is ported |
//! | `splitResult`, `splitResultPath` | `splitResult` is the `Interaction.MakeCase` entry point and has no caller; `splitResultPath` needs the cubical `isPath`.  **`splitResultRecord` is ported** ([`split::split_result_record`]) — it is what turns a copattern left-hand side into a coverage obligation |
//! | `inferMissingClause` | elaborates an instance or `@tactic` right-hand side into the signature; needs `newInstanceMeta`/`unquoteTactic` |
//! | `applyCl`/`renTeleFromNap`, i.e. `coverPatterns` | the covering clauses are only stored for `--cubical` and `--keep-covering-clauses`, and building them wrong would miscompile rather than misreport.  There is deliberately **no** `patterns` field on [`CoverResult`]: an empty `Vec` would read as "there are none" |
//! | `lazySplits`/`addLazySplits` | eta-expanded record splits; there are none without record splitting |
//! | the `hcomp` branch of `splitStrategy`'s `all_tags` | same |
//! | `splitClauseWithAbsurd`, `splitLast` | entry points for `Interaction.MakeCase` and `TypeChecking.Empty`, neither of which exists |
//! | `isCovered` | the interactive redundant-clause check; it is `cover` plus `insertTrailingArgs`, and has no caller |
//!
//! # Interface requests
//!
//! Neither could be made from here (`syntax_internal.rs` is another agent's):
//!
//! * `Terms::intern_pattern_info`.  As `rules/lhs.rs` already records, the
//!   `PatternInfo` table has a reader and no writer, so every pattern this
//!   module builds carries `PatternInfoId(0)`.  The consequences here are
//!   confined to rendering: a missing case prints without `PatOSplit` /
//!   `PatOAbsurd` origins and without as-pattern names.  Nothing branches on
//!   it.
//! * A non-recursive `Drop` for
//!   [`Pattern`](crate::syntax_internal::Pattern).  Its `Drop`, `Clone` and
//!   `Debug` are derived and recurse once per level, and a split pattern gains
//!   a level per split.  Every traversal *in this subtree* is iterative
//!   ([`split_tree::SplitTree`] has hand-written `Drop`/`Clone`/`PartialEq`,
//!   and [`split_pattern::SplitPatSubst`] uses a `Vec` spine precisely so that
//!   it has no recursive `Drop` at all), but the payload type's own derived
//!   traversals are outside this module's ownership.

pub mod r#match;
pub mod split;
pub mod split_clause;
pub mod split_pattern;
pub mod split_tree;

use std::collections::BTreeSet;

use agda_syntax::common::NamedArg;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::syntax_internal::{Clause, DeBruijnPattern, QNameId, Telescope, Type};

use r#match::{BlockedOnResult, Match};
use split::AllowPartialCover;
use split_clause::SplitClause;
use split_pattern::{from_split_patterns, is_trivial_pattern, SplitPatSubst};
use split_tree::{LazySplit, SplitArg, SplitTag, SplitTree};

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// A case the clauses do not handle.
#[derive(Clone, Debug)]
pub struct MissingClause {
    /// The telescope the missing patterns live in.
    pub tel: Telescope,
    /// The patterns of the missing case.
    pub pats: Vec<NamedArg<DeBruijnPattern>>,
    /// `true` when this entry is a *marker* pushed by
    /// `CoverResult::give_up` rather than a case the checker actually
    /// refuted.  It exists so that a caller reading only
    /// [`CoverResult::missing`] still cannot conclude "the match is
    /// complete"; see the module documentation.
    pub unanalysed: bool,
}

/// Why the analysis did not finish.
#[derive(Clone, Debug)]
pub struct Incompleteness {
    /// Upstream's name for the construct, verbatim from the
    /// [`TCErr::NotImplemented`] that produced it.
    pub why: &'static str,
}

/// `CoverResult`.
///
/// The two lists that decide the verdict are private and have exactly one
/// writer each.  See the module documentation.
#[derive(Debug)]
pub struct CoverResult {
    /// `coverSplitTree`.
    pub split_tree: SplitTree,
    /// `coverUsedClauses`: indices into the clause list.
    pub used_clauses: BTreeSet<usize>,
    /// `coverNoExactClauses`.
    pub no_exact_clauses: BTreeSet<usize>,
    missing: Vec<MissingClause>,
    incomplete: Vec<Incompleteness>,
}

impl CoverResult {
    fn leaf(bindings: u32) -> CoverResult {
        CoverResult {
            split_tree: SplitTree::SplittingDone { bindings },
            used_clauses: BTreeSet::new(),
            no_exact_clauses: BTreeSet::new(),
            missing: Vec::new(),
            incomplete: Vec::new(),
        }
    }

    /// `coverMissingClauses`.
    #[must_use]
    pub fn missing(&self) -> &[MissingClause] {
        &self.missing
    }

    /// Why, if at all, the analysis did not finish.
    #[must_use]
    pub fn incompleteness(&self) -> &[Incompleteness] {
        &self.incomplete
    }

    /// Record a case the clauses demonstrably do not handle.
    fn add_missing(&mut self, tel: Telescope, pats: Vec<NamedArg<DeBruijnPattern>>) {
        self.missing.push(MissingClause {
            tel,
            pats,
            unanalysed: false,
        });
    }

    /// Record that a part of the analysis could not be carried out.
    ///
    /// **The only writer of [`Self::incomplete`]**, and it deliberately writes
    /// to [`Self::missing`] as well: a caller that ignores the verdict and
    /// merely tests `missing().is_empty()` must still be told "not complete".
    /// This is the analogue of positivity's `give_up` emitting a `Mixed`
    /// self-edge alongside the incompleteness flag.
    fn give_up(&mut self, why: &'static str, tel: Telescope, pats: Vec<NamedArg<DeBruijnPattern>>) {
        // `compile_clauses` replaces this `&'static str` wholesale with "the
        // coverage checker met a definition it cannot analyse", so *which*
        // refusal fired never reaches the user and `scripts/census.sh` cannot
        // bucket the coverage rows by reason.  Recovering it otherwise costs a
        // rebuild; it cost one while the record split was being written.  Same
        // shape and same justification as
        // [`crate::termination::term_check`]'s `RAGDA_TERM_DEBUG`: env-gated,
        // so it costs one `var_os` on the refusing path only.
        if std::env::var_os("RAGDA_COVER_DEBUG").is_some() {
            eprintln!("COVERDEBUG give_up: {why}");
        }
        self.incomplete.push(Incompleteness { why });
        self.missing.push(MissingClause {
            tel,
            pats,
            unanalysed: true,
        });
    }

    fn absorb(&mut self, other: CoverResult) {
        self.used_clauses.extend(other.used_clauses);
        self.no_exact_clauses.extend(other.no_exact_clauses);
        self.missing.extend(other.missing);
        self.incomplete.extend(other.incomplete);
    }

    /// The verdict.
    ///
    /// Checks the incompleteness list **before** the missing-clause list, for
    /// the same reason `decide_positivity` checks `graph.is_complete()` before
    /// it consults the closure: an analysis that met syntax it does not
    /// understand must not be able to answer the favourable case, whatever the
    /// rest of the data says.
    #[must_use]
    pub fn verdict(self) -> Coverage {
        if !self.incomplete.is_empty() {
            return Coverage::CannotDecide(Box::new(self));
        }
        if !self.missing.is_empty() {
            return Coverage::Incomplete(Box::new(self));
        }
        Coverage::Covered(Box::new(self))
    }

    /// `clauseUnreachable`: which of the `n` clauses were never used?
    ///
    /// Only meaningful when the verdict is [`Coverage::Covered`]; an
    /// unfinished analysis has not visited every branch and would call
    /// reachable clauses unreachable.
    #[must_use]
    pub fn unreachable_clauses(&self, n: usize) -> Vec<usize> {
        (0..n)
            .filter(|i| !self.used_clauses.contains(i))
            .collect()
    }
}

/// The answer.  **Exactly one variant means the match is complete.**
#[derive(Debug)]
pub enum Coverage {
    /// Every case is handled.  The only variant that licenses acceptance.
    Covered(Box<CoverResult>),
    /// These cases are not handled.  [`CoverResult::missing`] says which.
    Incomplete(Box<CoverResult>),
    /// The checker could not analyse the match.  This is **not** an
    /// acceptance and it is **not** a coverage failure;
    /// [`CoverResult::incompleteness`] says what stopped it.
    CannotDecide(Box<CoverResult>),
}

impl Coverage {
    /// True for exactly one variant.  The only predicate a caller deciding
    /// whether to accept a definition may use.
    #[must_use]
    pub fn is_covered(&self) -> bool {
        matches!(self, Coverage::Covered(_))
    }

    /// The result, whatever the verdict.
    #[must_use]
    pub fn result(&self) -> &CoverResult {
        match self {
            Coverage::Covered(r) | Coverage::Incomplete(r) | Coverage::CannotDecide(r) => r,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* coverageCheck                                                              */
/* -------------------------------------------------------------------------- */

/// `coverageCheck f t cs`.
///
/// # Deviation from the Haskell original
///
/// This function is pure with respect to the signature: it does **not** mark
/// clauses reachable or unreachable, add inferred absurd or instance clauses,
/// or store the covering clauses.  All three need machinery that is not ported
/// (`inferMissingClause`, `checkEmptyTel`, `applyCl`) and all three are effects
/// on the *signature*, which a checker whose job is to return a verdict has
/// no business performing.  [`CoverResult::unreachable_clauses`] gives a
/// caller what it needs to do the first of them when there is one; the
/// caller in [`crate::compiled_clause::compile_clauses`] does not, because
/// the `UnreachableClauses` warning is not in `errorWarnings` and so changes
/// no verdict.
///
/// The warnings upstream emits (`CoverageIssue`, `UnreachableClauses`,
/// `CoverageNoExactSplit`) are left to the caller for the same reason.
pub fn coverage_check(tc: &mut Tc<'_>, f: QNameId, t: Type, cs: &[Clause]) -> TCM<Coverage> {
    // Upstream prepends the ambient context as wildcard patterns and builds a
    // `paramSub` for module parameters.  `Rules/LHS` refuses a non-empty
    // ambient context outright rather than dropping it, and so do we: dropping
    // it would make every de Bruijn index below wrong.
    if !tc.context_telescope().is_empty() {
        return Ok(cannot_decide(
            "coverage checking in a non-empty ambient context (needs the module-parameter substitution)",
        ));
    }
    let (gamma, a) = split::pi_view(tc, t)?;
    let xs = split::tele_split_patterns(tc, &gamma);
    let target = {
        let info = agda_syntax::common::default_arg_info();
        let id = tc.st.terms.intern_arg_info(info);
        tc.st.terms.alloc_dom(
            crate::syntax_internal::Tier::Scratch,
            crate::syntax_internal::Dom {
                info: id,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        )
    };
    let sc = SplitClause {
        tel: gamma,
        pats: xs,
        subst: SplitPatSubst::id(),
        target: Some(target),
    };
    cover(tc, f, cs, sc)
}

/// A verdict that says only "I could not tell".
fn cannot_decide(why: &'static str) -> Coverage {
    let mut r = CoverResult::leaf(0);
    r.give_up(why, Telescope::empty(), Vec::new());
    r.verdict()
}

/* -------------------------------------------------------------------------- */
/* cover                                                                      */
/* -------------------------------------------------------------------------- */

/// What analysing one split clause decided.
enum Step {
    /// Nothing more to do on this branch.
    Leaf(CoverResult),
    /// Split: recurse into each of these.
    Descend {
        arg: SplitArg,
        children: Vec<(SplitTag, SplitClause)>,
    },
    /// Re-analyse this (strictly larger) split clause instead.  Upstream's
    /// `trySplitRes (BlockedOnApply IsApply)` path.
    Retry(SplitClause),
}

/// One frame of the explicit stack [`cover`] runs on.
struct Frame {
    arg: SplitArg,
    /// Remaining children, innermost-last so that `pop` walks them in order.
    queue: Vec<(SplitTag, SplitClause)>,
    /// The tag of the child currently being analysed.
    cur_tag: SplitTag,
    done: Vec<(SplitTag, SplitTree)>,
    acc: CoverResult,
}

/// `cover f cs sc`: do `cs` cover `sc`?
///
/// # Deviation from the Haskell original
///
/// Upstream's `cover` recurses once per level of the split tree, which is
/// user-sized.  This is the same algorithm on an explicit stack:
/// `Frame` is one `SplitAt` node under construction, and the loop below is
/// its scheduler.  Nothing here uses the Rust stack for tree depth, and
/// [`SplitTree`]'s own `Drop` does not either, so unwinding a deep tree on the
/// error path is safe too.
pub fn cover(
    tc: &mut Tc<'_>,
    f: QNameId,
    cs: &[Clause],
    root: SplitClause,
) -> TCM<Coverage> {
    let mut stack: Vec<Frame> = Vec::new();
    let mut pending: Option<SplitClause> = Some(root);
    let mut result: Option<CoverResult> = None;
    // Belt and braces: `Retry` strictly grows the pattern vector, so it cannot
    // cycle, but a bug here would hang the checker rather than fail it.
    let mut fuel: u64 = 10_000_000;

    loop {
        if let Some(sc) = pending.take() {
            fuel = fuel.saturating_sub(1);
            if fuel == 0 {
                let mut r = CoverResult::leaf(sc.tel.len() as u32);
                r.give_up(
                    "the coverage checker did not terminate",
                    sc.tel.clone(),
                    from_split_patterns(&sc.pats),
                );
                result = Some(r);
            } else {
                match analyse(tc, f, cs, &sc) {
                    Ok(Step::Leaf(r)) => result = Some(r),
                    Ok(Step::Retry(sc2)) => {
                        pending = Some(sc2);
                        continue;
                    }
                    Ok(Step::Descend { arg, mut children }) => {
                        if children.is_empty() {
                            // An *empty* covering means the split variable's
                            // type has no inhabitants, so this branch is
                            // unreachable and needs no clause.  This is the
                            // one place an absence is read as success, and it
                            // is sound because `split` only produces it when
                            // the datatype declares no constructors or every
                            // constructor was refuted by a genuine index
                            // clash; see `split.rs`.
                            result = Some(CoverResult::leaf(sc.tel.len() as u32));
                        } else {
                            children.reverse();
                            let (tag, first) = children.pop().expect("non-empty");
                            stack.push(Frame {
                                arg,
                                queue: children,
                                cur_tag: tag,
                                done: Vec::new(),
                                acc: CoverResult::leaf(0),
                            });
                            pending = Some(first);
                            continue;
                        }
                    }
                    // Anything the port cannot analyse becomes an explicit
                    // "cannot decide" on this branch.  It never becomes
                    // "covered", and it never silently becomes "missing"
                    // either: `give_up` records both.
                    Err(TCErr::NotImplemented(why)) => {
                        let mut r = CoverResult::leaf(sc.tel.len() as u32);
                        r.give_up(why, sc.tel.clone(), from_split_patterns(&sc.pats));
                        result = Some(r);
                    }
                    Err(e) => return Err(e),
                }
            }
        }

        let r = result.take().expect("a step always produces a result");
        match stack.last_mut() {
            None => return Ok(r.verdict()),
            Some(fr) => {
                let tag = fr.cur_tag.clone();
                fr.done.push((tag, r.split_tree));
                fr.acc.absorb(CoverResult {
                    split_tree: SplitTree::SplittingDone { bindings: 0 },
                    used_clauses: r.used_clauses,
                    no_exact_clauses: r.no_exact_clauses,
                    missing: r.missing,
                    incomplete: r.incomplete,
                });
                match fr.queue.pop() {
                    Some((tag, sc)) => {
                        fr.cur_tag = tag;
                        pending = Some(sc);
                    }
                    None => {
                        let fr = stack.pop().expect("just borrowed");
                        let mut acc = fr.acc;
                        acc.split_tree = SplitTree::SplitAt {
                            arg: fr.arg,
                            // Lazy splits come from eta-expanded record
                            // patterns, which this port does not produce.
                            lazy: LazySplit::StrictSplit,
                            trees: fr.done,
                        };
                        result = Some(acc);
                    }
                }
            }
        }
    }
}

/// Analyse one split clause: the body of upstream's `cover`, minus the
/// recursion.
fn analyse(tc: &mut Tc<'_>, f: QNameId, cs: &[Clause], sc: &SplitClause) -> TCM<Step> {
    match r#match::match_clauses(tc, cs, &sc.pats)? {
        Match::Yes((i, mps)) => {
            // Agda issue #7495: when the split clause has more patterns than
            // the covering clause, the extra ones must be trivial for the
            // clause to be *exact*.
            let cl0 = &cs[i];
            let mut exact = true;
            for (_, p) in &mps {
                if !is_trivial_pattern(tc, p)? {
                    exact = false;
                    break;
                }
            }
            if exact {
                for p in sc.pats.iter().skip(cl0.named_pats.len()) {
                    if !is_trivial_pattern(tc, &p.thing.thing)? {
                        exact = false;
                        break;
                    }
                }
            }
            let mut r = CoverResult::leaf(sc.tel.len() as u32);
            r.used_clauses.insert(i);
            if !exact {
                r.no_exact_clauses.insert(i);
            }
            Ok(Step::Leaf(r))
        }

        Match::No => {
            // Upstream may instead *infer* the clause when the target is an
            // instance or `@tactic` domain; `inferMissingClause` is not ported,
            // so the case is reported missing.  Reporting a case missing that
            // upstream would have filled in is the over-rejecting direction.
            let mut r = CoverResult::leaf(sc.tel.len() as u32);
            r.add_missing(sc.tel.clone(), from_split_patterns(&sc.pats));
            Ok(Step::Leaf(r))
        }

        Match::Block {
            on_result,
            on_vars,
        } => {
            let final_split = on_vars.is_empty();
            match on_result {
                BlockedOnResult::NotBlockedOnResult => {
                    if final_split {
                        // `__IMPOSSIBLE__` upstream: there must be *some*
                        // reason we are blocked.
                        return Err(TCErr::NotImplemented(
                            "a blocked match with neither a blocking variable nor a blocked result",
                        ));
                    }
                    split_on_a_variable(tc, sc, &on_vars)
                }

                // We must introduce the remaining arguments before we can
                // split on them.
                BlockedOnResult::BlockedOnApply(r#match::ApplyOrIApply::IsApply) => {
                    let (tel, sc2) = split::insert_trailing_args(tc, sc)?;
                    if tel.is_empty() {
                        if final_split {
                            return Err(TCErr::NotImplemented(
                                "a match blocked on an argument that cannot be introduced",
                            ));
                        }
                        split_on_a_variable(tc, sc, &on_vars)
                    } else {
                        Ok(Step::Retry(sc2))
                    }
                }

                // ```haskell
                // trySplitRes (BlockedOnApply IsIApply) finalSplit splitError cont
                //    = do
                //      caseMaybeM (splitResultPath f sc) fallback $
                //        (cover infermissing f cs . snd) <=< insertTrailingArgs False
                //   where
                //     fallback | finalSplit = __IMPOSSIBLE__
                //              | otherwise  = cont
                // ```
                //
                // "…or it was an IApply pattern, so we might just need to
                // introduce the variable now."  The retried clause is strictly
                // larger (one more pattern), which is what [`cover`]'s `Retry`
                // bound relies on.
                BlockedOnResult::BlockedOnApply(r#match::ApplyOrIApply::IsIApply) => {
                    match split::split_result_path(tc, sc)? {
                        Some(sc1) => {
                            let (_, sc2) = split::insert_trailing_args(tc, &sc1)?;
                            Ok(Step::Retry(sc2))
                        }
                        None if final_split => Err(TCErr::NotImplemented(
                            "a match blocked on a path argument at a target that is not a \
                             path (Coverage.hs's __IMPOSSIBLE__)",
                        )),
                        None => split_on_a_variable(tc, sc, &on_vars),
                    }
                }

                // Agda issue #8139.  Blocked on a copattern, but some clauses
                // have none: try the ordinary splits.  (The old logic
                // `splitError CosplitCatchall`ed on a final split here; the
                // new one "allows copattern catchalls for the sake of further
                // splitting but they are reported as unreachable".)
                BlockedOnResult::BlockedOnProj(true) if !final_split => {
                    split_on_a_variable(tc, sc, &on_vars)
                }

                // All clauses have an unsplit copattern: split the *result*.
                //
                // ```haskell
                // trySplitRes (BlockedOnProj _) finalSplit splitError cont = do
                //   mcov <- splitResultRecord f sc
                //   case mcov of
                //     Left err | finalSplit -> splitError err
                //              | otherwise  -> cont
                //     Right (Covering n scs) -> ...
                // ```
                BlockedOnResult::BlockedOnProj(_) => {
                    match split::split_result_record(tc, f, sc)? {
                        Some(cov) => Ok(Step::Descend {
                            arg: cov.split_arg,
                            children: cov.clauses,
                        }),
                        // `Left err`: no target type, or the target is not a
                        // record.  On a final split that is the answer — the
                        // clauses eliminate something that has no projections
                        // — and upstream reports it as a coverage failure.
                        // Reporting the *whole* split clause missing is the
                        // same verdict by the same route the `Match::No` arm
                        // above takes, and it names the case.
                        None if final_split => {
                            let mut r = CoverResult::leaf(sc.tel.len() as u32);
                            r.add_missing(sc.tel.clone(), from_split_patterns(&sc.pats));
                            Ok(Step::Leaf(r))
                        }
                        None => split_on_a_variable(tc, sc, &on_vars),
                    }
                }
            }
        }
    }
}

/// Upstream's `continue`: try the blocking variables in the order
/// [`split::split_strategy`] gives, first insisting on a precomputed cover and
/// then allowing a partial one so that the error names the missing case rather
/// than the split.
fn split_on_a_variable(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    bs: &[r#match::BlockingVar],
) -> TCM<Step> {
    let xs = split::split_strategy(bs);
    let mut last: Option<TCErr> = None;
    for allow in [
        AllowPartialCover::NoAllowPartialCover,
        AllowPartialCover::YesAllowPartialCover,
    ] {
        for x in &xs {
            let mark = tc.st.undo_mark();
            match split::split(tc, allow, sc, x) {
                Ok(cov) => {
                    tc.st.commit(mark);
                    return Ok(Step::Descend {
                        arg: cov.split_arg,
                        children: cov.clauses,
                    });
                }
                Err(e @ TCErr::PatternErr(_)) => {
                    // No rollback on a pattern violation; see
                    // `monad::base::try_speculative`'s note.
                    tc.st.commit(mark);
                    return Err(e);
                }
                Err(e) => {
                    tc.st.rollback(mark);
                    // Keep the *first* real failure, which is upstream's
                    // `altM1` behaviour, unless a later attempt gives a
                    // `NotImplemented` — that one must win, because it is the
                    // difference between "not covered" and "cannot tell".
                    match (&last, &e) {
                        (Some(TCErr::NotImplemented(_)), _) => {}
                        (_, TCErr::NotImplemented(_)) => last = Some(e),
                        (None, _) => last = Some(e),
                        _ => {}
                    }
                }
            }
        }
    }
    Err(last.unwrap_or(TCErr::NotImplemented("no blocking variable could be split")))
}

#[cfg(test)]
mod tests;
