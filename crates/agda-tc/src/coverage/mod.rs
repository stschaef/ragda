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
//! | `Coverage/Cubical.hs`: `createMissingTrXTrXClause`, `createMissingTrXHCompClause`, and `createMissingHCompClause`'s `alphab` | the `hcomp` clause is [`hcomp_clause`], the `trX-con` clause and the left inverse are [`indexed`] and `rules::lhs::left_inverse`; a missing one leaves a call stuck (over-rejection) |
//! | `splitResult`, `splitResultPath` | `splitResult` is the `Interaction.MakeCase` entry point and has no caller; `splitResultPath` needs the cubical `isPath`.  **`splitResultRecord` is ported** ([`split::split_result_record`]) — it is what turns a copattern left-hand side into a coverage obligation |
//! | `inferMissingClause` | elaborates an instance or `@tactic` right-hand side into the signature; needs `newInstanceMeta`/`unquoteTactic` |
//! | `renTeleFromNap` | only renames the covering clauses' telescope for error messages.  **`applyCl` is ported** ([`apply_cl`]): [`CoverResult::covering`] is upstream's `coverPatterns`, complete exactly when the verdict is [`Coverage::Covered`] |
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

pub mod hcomp_clause;
pub mod indexed;
pub mod r#match;
pub mod split;
pub mod split_clause;
pub mod split_pattern;
pub mod split_tree;
pub mod trx_clauses;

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
    /// `coverPatterns`: the covering clauses, one per `SplittingDone` leaf a
    /// user clause matched, built by [`apply_cl`].  Complete -- every case of
    /// the split tree accounted for -- exactly when the verdict is
    /// [`Coverage::Covered`]; read it under no other verdict.
    pub covering: Vec<Clause>,
    /// The clauses the checker wrote itself (`addClauses f [cl]` in
    /// `createMissingHCompClause`), in the order they were made: the
    /// definition gets them after its own clauses, numbered on from them.
    pub generated: Vec<Clause>,
}

impl CoverResult {
    fn leaf(bindings: u32) -> CoverResult {
        CoverResult {
            split_tree: SplitTree::SplittingDone { bindings },
            used_clauses: BTreeSet::new(),
            no_exact_clauses: BTreeSet::new(),
            missing: Vec::new(),
            incomplete: Vec::new(),
            covering: Vec::new(),
            generated: Vec::new(),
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
        self.covering.extend(other.covering);
        self.generated.extend(other.generated);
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
/// or store the covering clauses.  These are effects on the *signature*, which
/// a checker whose job is to return a verdict has no business performing.
/// The *verdict* half of inferring absurd clauses is ported
/// ([`infer_absurd_clauses`]); `inferMissingClause` and `applyCl` are not.  [`CoverResult::unreachable_clauses`] gives a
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
    // `xs = map (setOrigin Inserted) $ teleNamedArgs gamma`
    // (`Coverage.hs:121`): what lets `stripImplicits` drop a missing case's
    // hidden arguments when `CoverageIssue` prints it.
    let mut xs = split::tele_split_patterns(tc, &gamma);
    for x in &mut xs {
        x.info.origin = agda_syntax::common::Origin::Inserted;
    }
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
    let cov = cover(tc, f, cs, sc)?;
    infer_absurd_clauses(tc, cov)
}

/// "filter out the missing clauses that are absurd" (`Coverage.hs:169-176`):
/// under `--infer-absurd-clauses` (the default), a missing case whose
/// telescope `checkEmptyTel` shows empty is not missing — upstream adds it to
/// the definition as an absurd clause.
///
/// Only the verdict is ported, not the signature effect: an absurd clause has
/// no body, so adding it changes no reduction (a match that reaches it is
/// stuck either way).
///
/// Every `Left` of `checkEmptyTel` keeps the case missing, as upstream's
/// `caseEitherM (checkEmptyTel noRange tel) (\ _ -> return True)` does —
/// `DontKnow` included.  (Turning a `DontKnow` into an incompleteness was
/// measured: it moved `test/Fail/Issue1384.agda` from its golden
/// `[CoverageIssue]` to exit 86, because upstream's own unifier is stuck on
/// `a ∨ b ≡ c` there too.)  What [`crate::empty`] *refuses* to decide
/// (`NonEmpty::Refuse`: an unported split, its item budget) is different:
/// upstream might have shown that telescope empty, so a verdict resting
/// only on such cases is a refusal, not `[CoverageIssue]`; see the end of
/// the function.
///
/// Runs only on an [`Coverage::Incomplete`] verdict: a `Covered` one has
/// nothing missing and a `CannotDecide` one is already a refusal.
fn infer_absurd_clauses(tc: &mut Tc<'_>, cov: Coverage) -> TCM<Coverage> {
    let Coverage::Incomplete(mut r) = cov else {
        return Ok(cov);
    };
    if !tc.st.pragma_options().infer_absurd_clauses {
        return Ok(Coverage::Incomplete(r));
    }
    let missing = std::mem::take(&mut r.missing);
    // Cases kept missing only because `checkEmptyTel` *refused*
    // (`NonEmpty::Refuse`: an unported split, or `isEmptyType`'s own item
    // budget).  See the end of the loop.
    let mut refused: Vec<(&'static str, MissingClause)> = Vec::new();
    let mut kept: Vec<MissingClause> = Vec::new();
    for m in missing {
        // `coverage_check` runs in the empty context, and a missing case's
        // telescope is closed.
        // An *error* out of the emptiness check (rolled back) keeps the case
        // missing too: the verdict stays the one reached without it.
        let tel = m.tel.clone();
        // A refusal *error* (a budget, an unported construct) propagates out
        // of `try_speculative`: the verdict is then no one's.
        match crate::monad::base::try_speculative(tc, |tc| {
            crate::empty::check_empty_tel_index(tc, &tel)
        })? {
            Some(Ok(l)) if !m.unanalysed => {
                // "Andreas, 2019-04-13, issue #3692: when adding missing
                // absurd clauses, also put the absurd pattern in."  `l` is the
                // first empty entry of `tel` (0 = leftmost), `i = size tel - 1
                // - l` its de Bruijn index, and `sub = inplaceS i $ absurdP i`
                // (`Coverage.hs:174-177`).
                let i = u32::try_from(tel.len() - 1 - l).unwrap_or(u32::MAX);
                let pats = absurd_pattern_in(tc, m.pats.clone(), i);
                // "Jesper, 2018-11-28, Issue #3407: if the clause is absurd,
                // add the appropriate absurd clause to the definition."
                // (`Coverage.hs:180-205`, `addClauses f [cl]`).  It is not
                // cosmetic: positivity reads the definition's clauses, and an
                // absurd clause *matches* (issue #3692, "omission of
                // trivially absurd clauses caused wrong polarity
                // computation").  Without it `Fail/Issue3692`'s proof
                // argument came out Nonvariant and `refl` was accepted.
                r.generated.push(Clause {
                    lhs_range: agda_syntax::position::Range::None,
                    full_range: agda_syntax::position::Range::None,
                    tel: m.tel.clone(),
                    named_pats: pats.into_boxed_slice(),
                    body: None,
                    ty: None,
                    catchall: agda_syntax::common::Catchall::YesCatchall(
                        agda_syntax::position::Range::None,
                    ),
                    recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
                    unreachable: Some(false),
                    ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
                    where_module: None,
                });
            }
            Some(Ok(_)) => {}
            Some(Err(crate::empty::NonEmpty::Refuse(why))) if !m.unanalysed => refused.push((why, m)),
            Some(Err(_)) | None => kept.push(m),
        }
    }
    // A refused case is upstream's `[CoverageIssue]` only if a case it
    // cannot be blamed for is missing too: then the tag is the same whatever
    // the refused telescope would have shown.  With no such case, keeping
    // the refused ones missing would be a `[CoverageIssue]` made by this
    // port's limits, so the verdict is a refusal instead.
    if kept.is_empty() {
        for (why, m) in refused {
            r.give_up(why, m.tel, m.pats);
        }
    } else {
        kept.extend(refused.into_iter().map(|(_, m)| m));
    }
    for m in kept {
        r.missing.push(m);
    }
    Ok(r.verdict())
}

/// `applySubst (inplaceS i $ absurdP i) ps`: the pattern variable with de
/// Bruijn index `i` becomes `absurdP i = VarP (PatternInfo PatOAbsurd [])
/// (DBPatVar absurdPatternName i)` (`Syntax/Internal.hs:732`).  Only that
/// variable is touched, so no other index moves.
fn absurd_pattern_in(
    tc: &mut Tc<'_>,
    mut pats: Vec<NamedArg<DeBruijnPattern>>,
    i: u32,
) -> Vec<NamedArg<DeBruijnPattern>> {
    let info = tc.st.terms.intern_pattern_info(crate::syntax_internal::PatternInfo {
        origin: crate::syntax_internal::PatOrigin::PatOAbsurd,
        as_names: Vec::new(),
    });
    let name = agda_utils::intern("()");
    let mut work: Vec<&mut DeBruijnPattern> = pats.iter_mut().map(|p| &mut p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            crate::syntax_internal::Pattern::VarP(pi, x) if x.index == i => {
                *pi = info;
                x.name = name;
            }
            crate::syntax_internal::Pattern::ConP(_, _, qs) | crate::syntax_internal::Pattern::DefP(_, _, qs) => {
                work.extend(qs.iter_mut().map(|q| &mut q.thing.thing));
            }
            _ => {}
        }
    }
    pats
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
        /// The clause that was split and the split variable, for the
        /// `hcomp` branch's generated clause.
        parent: Option<(SplitClause, u32)>,
        /// The `transpX-D` branch (`trees_extra`) and its generated clauses
        /// ([`indexed::create_missing_indexed_clauses`]).
        extra: Option<((SplitTag, SplitTree), Vec<Clause>)>,
    },
    /// Re-analyse this (strictly larger) split clause instead.  Upstream's
    /// `trySplitRes (BlockedOnApply IsApply)` path.
    Retry(SplitClause),
}

/// `lazySplits n ps t (tag, sc)` (`Coverage.hs:681-686`): wrap the child's
/// split tree `t` in a `LazySplit` node for every variable of the parent's
/// patterns `ps` that the child's `scSubst` instantiated to a constructor
/// pattern -- the record variables the unifier eta-expanded (Jesper,
/// 2016-03-10, issue 1872).  Without them the split tree's positions, which
/// count the expanded record's fields, disagree with the clause patterns the
/// compiler splits, and the case tree came out unreachable: `to-Σ-＝ (refl ,
/// refl) = refl` (TypeTopology `UF.Base`) did not reduce on a variable pair.
///
/// ```haskell
/// gatherLazySplits n sc (p:ps) = case namedArg p of
///   VarP _ x
///    | n == 0    -> case p' of          -- this is the main split
///        VarP  _ _    -> p : gatherLazySplits (-1) sc ps
///        DotP  _ _    -> __IMPOSSIBLE__
///        ConP  _ _ qs -> qs ++ gatherLazySplits (-1) sc ps
///        LitP{}       -> gatherLazySplits (-1) sc ps
///        ProjP{}      -> __IMPOSSIBLE__
///        IApplyP{}    -> __IMPOSSIBLE__
///        DefP  _ _ qs -> qs ++ gatherLazySplits (-1) sc ps
///    | otherwise -> updateNamedArg (\ _ -> p') p : gatherLazySplits (n-1) sc ps
///     where p' = lookupS (scSubst sc) $ splitPatVarIndex x
///   IApplyP{}    -> updateNamedArg (applySubst (scSubst sc)) p : gatherLazySplits (n-1) sc ps
///   DotP  _ _    -> p : gatherLazySplits (n-1) sc ps
///   ConP  _ _ qs -> gatherLazySplits n sc (qs ++ ps)
///   DefP  _ _ qs -> gatherLazySplits n sc (qs ++ ps)
///   LitP{}       -> gatherLazySplits n sc ps
///   ProjP{}      -> gatherLazySplits n sc ps
///
/// addLazySplits k []     t = t
/// addLazySplits k (p:ps) t = case namedArg p of
///   VarP  _ _     -> addLazySplits (k + 1) ps t
///   DotP  _ _     -> addLazySplits (k + 1) ps t
///   ConP c cpi qs -> let qs' = map (mapQuantity $ composeQuantity $ getQuantity p) qs
///     in SplitAt (p $> k) LazySplit [(SplitCon (conName c), addLazySplits k (qs' ++ ps) t)]
///   IApplyP{}     -> addLazySplits (k + 1) ps t
///   LitP{}; ProjP{}; DefP{} -> __IMPOSSIBLE__
/// ```
///
/// Both are list recursions on user-sized pattern lists, so both run on an
/// explicit stack.  An `IApplyP` is kept unsubstituted: `addLazySplits` only
/// counts it.
fn lazy_splits(
    tc: &mut Tc<'_>,
    n: u32,
    ps: &[NamedArg<split_pattern::SplitPattern>],
    sub: &SplitPatSubst,
    t: SplitTree,
) -> TCM<SplitTree> {
    use crate::syntax_internal::Pattern as P;
    type NA = NamedArg<split_pattern::SplitPattern>;
    let impossible = || -> TCM<SplitTree> { crate::monad::base::impossible() };

    // gatherLazySplits
    //
    // Both loops take each popped pattern apart BY VALUE and move its
    // sub-patterns onto the stack.  Cloning them (as these loops once did)
    // copied each sub-pattern's whole subtree at every level: O(d²) per call
    // on a constructor pattern of depth d, once per split, so O(d³) in all.
    // `Fail/TerminationFailureSlowerWithHigherCutoff` (a 500-deep `s s s …`
    // pattern) spent most of its 36 s here and in `match::push_frame`.
    // Upstream's lists share their tails, so this is its cost.
    let mut n: i64 = i64::from(n);
    let mut work: Vec<NA> = ps.iter().rev().cloned().collect();
    let mut todo: Vec<NA> = Vec::new();
    while let Some(p) = work.pop() {
        let agda_syntax::common::Arg { info, thing: named } = p;
        let agda_syntax::common::Named { name, thing: pat } = named;
        let rebuild = |info, name, pat| agda_syntax::common::Arg {
            info,
            thing: agda_syntax::common::Named { name, thing: pat },
        };
        match pat {
            P::VarP(i, x) => {
                let p2 = sub.lookup(&mut tc.st.terms, x.index)?;
                if n == 0 {
                    match p2 {
                        P::VarP(..) => todo.push(rebuild(info, name, P::VarP(i, x))),
                        P::ConP(_, _, qs) | P::DefP(_, _, qs) => {
                            // `qs ++ gatherLazySplits (-1) sc ps`: the
                            // subpatterns go out as they are, and the rest
                            // of `ps` continues with n = -1.
                            todo.extend(qs.into_vec());
                            n = -1;
                            continue;
                        }
                        P::LitP(..) => {}
                        P::DotP(..) | P::ProjP(..) | P::IApplyP(..) => return impossible(),
                    }
                    n = -1;
                } else {
                    todo.push(rebuild(info, name, p2));
                    n -= 1;
                }
            }
            pat @ (P::IApplyP(..) | P::DotP(..)) => {
                todo.push(rebuild(info, name, pat));
                n -= 1;
            }
            P::ConP(_, _, qs) | P::DefP(_, _, qs) => {
                work.extend(qs.into_vec().into_iter().rev());
            }
            P::LitP(..) | P::ProjP(..) => {}
        }
    }
    if n >= 0 {
        // "we should have encountered the main split by now already"
        return impossible();
    }

    // addLazySplits 0 todo t: collect the nodes outermost-first, then build
    // the chain from the inside out.
    let mut nodes: Vec<(SplitArg, QNameId)> = Vec::new();
    let mut k: u32 = 0;
    let mut work: Vec<NA> = todo.into_iter().rev().collect();
    while let Some(p) = work.pop() {
        let agda_syntax::common::Arg { info: p_info, thing: named } = p;
        match named.thing {
            P::VarP(..) | P::DotP(..) | P::IApplyP(..) => k += 1,
            P::ConP(c, _, qs) => {
                let outer_q = p_info.modality.quantity.clone();
                let info = tc.st.terms.intern_arg_info(p_info);
                nodes.push((SplitArg { info, arg: k }, tc.st.terms.con_head(c).name));
                for mut q in qs.into_vec().into_iter().rev() {
                    q.info.modality.quantity =
                        agda_syntax::common::compose_quantity(&outer_q, &q.info.modality.quantity);
                    work.push(q);
                }
            }
            P::LitP(..) | P::ProjP(..) | P::DefP(..) => return impossible(),
        }
    }
    let mut t = t;
    for (arg, c) in nodes.into_iter().rev() {
        t = SplitTree::SplitAt {
            arg,
            lazy: LazySplit::LazySplit,
            trees: vec![(SplitTag::SplitCon(c), t)],
        };
    }
    Ok(t)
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
    /// The clause this node split and its split variable (see
    /// [`Step::Descend`]).
    parent: Option<(SplitClause, u32)>,
    /// `scSubst` of the child currently being analysed, for `lazySplits`.
    cur_subst: SplitPatSubst,
    /// Is the current child one of upstream's `trees_extra` (the `hcomp`
    /// branch), which `cover` appends *without* `lazySplits`?
    cur_extra: bool,
    /// The `transpX-D` branch, appended after every other child
    /// (`results_extra = results_hc ++ results_trX`).
    extra_tree: Option<(SplitTag, SplitTree)>,
}

/// The `hcomp` branch of the split at the top of `stack`, if `sc` is it:
/// `createMissingHCompClause`'s clause as the branch's whole result
/// (`coverPatterns = [cl]`, `coverMissingClauses = []`), the clause added to
/// [`CoverResult::generated`].  The user's clauses are not consulted, and the
/// clause's number is not one of theirs, so `used_clauses` is untouched.
///
/// Where the clause is not built ([`hcomp_clause`]'s header), the branch is a
/// leaf with no clause: the compiled tree then has no `hcomp` branch, as
/// before this was ported.
fn hcomp_branch(
    tc: &mut Tc<'_>,
    f: QNameId,
    stack: &[Frame],
    sc: &SplitClause,
) -> TCM<Option<CoverResult>> {
    let Some(fr) = stack.last() else {
        return Ok(None);
    };
    let SplitTag::SplitCon(q) = fr.cur_tag else {
        return Ok(None);
    };
    if crate::monad::builtin::get_primitive_name(tc.st, agda_syntax::builtin::PrimitiveId::PrimHComp)
        != Some(q)
    {
        return Ok(None);
    }
    let Some((old_sc, x)) = &fr.parent else {
        return Ok(None);
    };
    let mut r = CoverResult::leaf(sc.tel.len() as u32);
    // `createMissingHCompClause f … = setCurrentRange f $ do …`
    // (`Coverage/Cubical.hs:919`).
    let fr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(tc.st.terms.qname(f)));
    let made = tc.trace_range(fr, |tc| hcomp_clause::create_missing_hcomp_clause(tc, f, old_sc, *x, sc))?;
    if let Some(cl) = made {
        r.generated.push(cl);
    }
    Ok(Some(r))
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
            } else if let Some(r) = hcomp_branch(tc, f, &stack, &sc)? {
                // The `hcomp` branch is not covered by the user's clauses:
                // `cover` filters it out of the split and fills it with
                // `createMissingHCompClause` (`Coverage.hs:524-531`).
                if let Some(fr) = stack.last_mut() {
                    fr.cur_extra = true;
                }
                result = Some(r);
            } else {
                match analyse(tc, f, cs, &sc) {
                    Ok(Step::Leaf(r)) => result = Some(r),
                    Ok(Step::Retry(sc2)) => {
                        pending = Some(sc2);
                        continue;
                    }
                    Ok(Step::Descend {
                        arg,
                        mut children,
                        parent,
                        extra,
                    }) => {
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
                            let mut acc = CoverResult::leaf(0);
                            // `addClauses f clauses` for the `transpX-D`
                            // clauses, made before the `hcomp` clause.
                            let extra_tree = extra.map(|(t, cls)| {
                                acc.generated.extend(cls);
                                t
                            });
                            stack.push(Frame {
                                arg,
                                queue: children,
                                cur_tag: tag,
                                done: Vec::new(),
                                acc,
                                parent,
                                cur_subst: first.subst.clone(),
                                cur_extra: false,
                                extra_tree,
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
                // `trees' <- zipWithM (lazySplits (unArg n) ps) trees scs`
                // (`Coverage.hs:556`), for a split on a variable only (the
                // projection split, `:639`, has no `parent`), and not for
                // the `hcomp` branch (`trees_extra`).
                let tree = match &fr.parent {
                    Some((psc, _)) if !fr.cur_extra => {
                        lazy_splits(tc, fr.arg.arg, &psc.pats, &fr.cur_subst, r.split_tree)?
                    }
                    _ => r.split_tree,
                };
                fr.done.push((tag, tree));
                fr.acc.absorb(CoverResult {
                    split_tree: SplitTree::SplittingDone { bindings: 0 },
                    used_clauses: r.used_clauses,
                    no_exact_clauses: r.no_exact_clauses,
                    missing: r.missing,
                    incomplete: r.incomplete,
                    covering: r.covering,
                    generated: r.generated,
                });
                match fr.queue.pop() {
                    Some((tag, sc)) => {
                        fr.cur_tag = tag;
                        fr.cur_subst = sc.subst.clone();
                        fr.cur_extra = false;
                        pending = Some(sc);
                    }
                    None => {
                        let mut fr = stack.pop().expect("just borrowed");
                        if let Some(t) = fr.extra_tree.take() {
                            fr.done.push(t);
                        }
                        let mut acc = fr.acc;
                        acc.split_tree = SplitTree::SplitAt {
                            arg: fr.arg,
                            // `SplitAt n StrictSplit (trees' ++ trees_extra)`;
                            // the lazy splits are inside `trees'`.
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

/// `renTeleFromNap sc cl` (`Coverage.hs:396`): `scTel` with each binder
/// renamed after the variable or `IApplyP` pattern of the user clause `cl`
/// (patterns `ps`) that binds it, so that the IApply confluence check of a
/// covering clause prints `j` and not the path binder's `i₁`.
///
/// ```haskell
/// renTeleFromNap SClause{scTel = tel, scPats = sps} clause =
///   telFromList $ evalState (traverse upd (telToList tel)) (size - offset)
///   where
///     ps = namedClausePats clause
///     offset = 1 + length (fromSplitPatterns sps) - length ps
///     nameSuggest ps = flip foldPattern ps $ \case
///       VarP _ i | dbPatVarName i /= "_" -> IntMap.singleton (dbPatVarIndex i) (dbPatVarName i)
///       IApplyP _ _ _ i | dbPatVarName i /= "_" -> IntMap.singleton (dbPatVarIndex i) (dbPatVarName i)
///       _ -> mempty
///     suggestions = foldMap (nameSuggest . namedThing . unArg) ps
///     size = length (telToList tel)
///     upd dom = state $ \s -> case IntMap.lookup s suggestions of
///       Just nm' -> (dom with name nm', s - 1)
///       Nothing  -> (dom, s - 1)
/// ```
///
/// `IntMap`'s `<>` is a left-biased union and `foldPattern` visits a
/// pattern before its subpatterns, so the first suggestion for an index
/// wins.
fn ren_tele_from_nap(sc: &SplitClause, ps: &[NamedArg<DeBruijnPattern>]) -> Telescope {
    fn suggest(p: &DeBruijnPattern, out: &mut rustc_hash::FxHashMap<u32, agda_utils::Symbol>) {
        use crate::syntax_internal::Pattern;
        match p {
            Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
                if agda_utils::resolve(x.name) != "_" {
                    out.entry(x.index).or_insert(x.name);
                }
            }
            Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                for q in qs.iter() {
                    suggest(&q.thing.thing, out);
                }
            }
            Pattern::DotP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
        }
    }
    let mut suggestions = rustc_hash::FxHashMap::default();
    for p in ps {
        suggest(&p.thing.thing, &mut suggestions);
    }
    let size = sc.tel.entries.len() as i64;
    let offset = 1 + from_split_patterns(&sc.pats).len() as i64 - ps.len() as i64;
    let mut tel = sc.tel.clone();
    let mut s = size - offset;
    for e in tel.entries.iter_mut() {
        if let Some(nm) = u32::try_from(s).ok().and_then(|i| suggestions.get(&i)) {
            e.name = *nm;
        }
        s -= 1;
    }
    tel
}

/// `applyCl sc cl mps` (`Coverage.hs:434`): the user clause `cl`, instantiated
/// to the split clause `sc` it covers -- a *covering clause*.
///
/// ```haskell
/// applyCl sc@SClause{scTel = pretel, scPats = sps} cl mps
///     | tel <- renTeleFromNap sc cl = addContext tel $ do
///   let ps = namedClausePats cl
///   let extra = drop (length ps) $ fromSplitPatterns sps
///       n_extra = length extra
///   mtv <- (traverse . traverse) (telViewUpToPath n_extra) $ clauseType cl
///   let ty = (fmap . fmap) ((parallelS (reverse $ map' namedArg extra) `composeS`
///                            liftS n_extra s `applyPatSubst`) . theCore) mtv
///   let body = (`applyE` patternsToElims extra) . (s `applyPatSubst`) <$> clauseBody cl
///   let pats = (s `applySubst` ps) ++! extra
///   return $ Clause { clauseTel = tel, namedClausePats = pats
///                   , clauseBody = body, clauseType = ty, … }
///   where
///   mps' = Map.fromList $ map' (second (namedArg . fromSplitPattern . defaultNamedArg)) mps
///   s = parallelS (for [0 .. max] $ \ i -> fromMaybe (deBruijnVar i) (Map.lookup i mps'))
/// ```
///
/// The telescope is `renTeleFromNap sc cl` ([`ren_tele_from_nap`]).
///
/// # Why this exists
///
/// A covering clause is what IApply confluence must be checked on
/// (`crate::iapply_confluence`): `f base = true ; f x = false` on the circle
/// has no interval variable in any *user* clause, but its covering clause
/// for the split on `x` is `f (loop i) = false`, which disagrees with `f
/// base` at `i0`.
pub(crate) fn apply_cl(
    tc: &mut Tc<'_>,
    sc: &SplitClause,
    cl: &Clause,
    mps: &[(u32, split_pattern::SplitPattern)],
) -> TCM<Clause> {
    use crate::rules::lhs::unify::{apply_pat_subst_pattern, pattern_to_term, var_pat, PatSubst};
    let ps: Vec<NamedArg<DeBruijnPattern>> = cl.named_pats.to_vec();
    // `s = parallelS [ mps'[i] or var i | i <- [0..max] ]`.
    let max = mps.iter().map(|(i, _)| *i).max();
    let mut s = PatSubst::Id;
    if let Some(max) = max {
        for i in (0..=max).rev() {
            let p = match mps.iter().find(|(j, _)| *j == i) {
                Some((_, q)) => split_pattern::from_split_pattern(q),
                None => var_pat(i),
            };
            s = PatSubst::cons(p, s);
        }
    }
    // `extra = drop (length ps) $ fromSplitPatterns sps`.
    let all_sps = from_split_patterns(&sc.pats);
    let extra: Vec<NamedArg<DeBruijnPattern>> =
        all_sps.into_iter().skip(ps.len()).collect();
    let n_extra = extra.len() as u32;

    // `pats = (s `applySubst` ps) ++! extra`.
    let mut pats: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(ps.len() + extra.len());
    for p in &ps {
        let q = apply_pat_subst_pattern(tc, &s, p.thing.thing.clone())?;
        pats.push(agda_syntax::common::Arg::new(
            p.info.clone(),
            agda_syntax::common::Named {
                name: p.thing.name.clone(),
                thing: q,
            },
        ));
    }
    pats.extend(extra.iter().cloned());

    // `body = (`applyE` patternsToElims extra) . (s `applyPatSubst`) <$> clauseBody cl`.
    let extra_es = crate::rules::lhs::patterns_to_elims(tc, &extra)?;
    let body = match cl.body {
        None => None,
        Some(b) => {
            let b = s.apply_term(tc, b)?;
            Some(crate::substitute::apply_elims(&mut tc.st.terms, crate::syntax_internal::Tier::Scratch, b, &extra_es))
        }
    };

    // `ty`: peel `n_extra` binders (paths included) off the clause type, in
    // the clause's own context, then `parallelS (reverse extra) ∘ liftS
    // n_extra s`.
    let ty = match &cl.ty {
        None => None,
        Some(t) => {
            let t0: Type = *t.un_arg();
            let core = if n_extra == 0 {
                t0
            } else {
                let ctel = cl.tel.clone();
                let (tel, core, _) = tc.add_context_tele(&ctel, |tc| {
                    crate::rules::lhs::tel_view_up_to_path_boundary(tc, n_extra as usize, t0)
                })?;
                if tel.len() as u32 != n_extra {
                    return Err(TCErr::NotImplemented(
                        "a covering clause whose type has fewer binders than its extra patterns",
                    ));
                }
                core
            };
            let st = s.to_terms(tc)?;
            let lifted = crate::substitute::lift_s(&mut tc.st.terms, n_extra, st);
            let mut ty = crate::substitute::apply_subst_type(
                &mut tc.st.terms,
                crate::syntax_internal::Tier::Scratch,
                lifted,
                core,
            );
            if n_extra > 0 {
                let mut us: Vec<crate::syntax_internal::TermId> = Vec::with_capacity(extra.len());
                for p in extra.iter().rev() {
                    us.push(pattern_to_term(tc, &p.thing.thing)?);
                }
                let par = crate::substitute::parallel_s(&mut tc.st.terms, &us);
                ty = crate::substitute::apply_subst_type(
                    &mut tc.st.terms,
                    crate::syntax_internal::Tier::Scratch,
                    par,
                    ty,
                );
            }
            Some(agda_syntax::common::Arg::new(t.info.clone(), ty))
        }
    };

    Ok(Clause {
        lhs_range: cl.lhs_range.clone(),
        full_range: cl.full_range.clone(),
        tel: ren_tele_from_nap(sc, &ps),
        named_pats: pats.into_boxed_slice(),
        body,
        ty,
        catchall: cl.catchall.clone(),
        recursive: cl.recursive,
        unreachable: cl.unreachable,
        ellipsis: cl.ellipsis.clone(),
        where_module: cl.where_module.clone(),
    })
}

/// `inferMissingClause f sc` (`Coverage.hs:692-727`): the split clause `sc`
/// is covered by no clause, and its target `t` is an instance or `@tactic`
/// domain, so its right-hand side is inferred.
///
/// ```haskell
/// rhs <- addContext tel $ locallyTC eCheckpoints (const cps) $ checkpoint IdS $
///   case getHiding t of
///     _ | Just tac <- domTactic t -> do
///       (_, v) <- newValueMeta DontRunMetaOccursCheck CmpLeq (unDom t)
///       v <$ unquoteTactic tac v (unDom t)
///     Instance{} -> snd <$> newInstanceMeta "" (unDom t)
/// let cl = Clause { clauseTel = tel, namedClausePats = fromSplitPatterns ps
///                 , clauseBody = Just rhs, clauseType = Just (argFromDom t)
///                 , clauseCatchall = empty, clauseRecursive = MaybeRecursive
///                 , clauseUnreachable = Just False, … }
/// addClauses f $ singleton cl  -- Important: add at the end.
/// ```
///
/// `addClauses` is the caller's: the clause goes to
/// [`CoverResult::generated`], which `compile_clauses` appends to the
/// definition's clauses, after them.
///
/// # Refused: a definition under module parameters
///
/// The instance search (and the tactic) runs in the split clause's
/// telescope, where upstream's `scCheckpoints` map every enclosing module's
/// checkpoint to the substitution from that telescope; that is how a
/// candidate from a parameterised module is applied to the *right*
/// variables (#8687, where weakening them wrongly was unsound).  This port's
/// split clauses carry no checkpoints, so `freeVarsToApply` would apply such
/// a candidate to whatever the context happens to hold.  Only a definition
/// with no module parameters in scope is inferred; any other refuses.
/// `size gamma` of [`coverage_check`]'s root split clause: the length of the
/// telescope of `f`'s absolute type, as `coverage_check` computes it.
fn root_arity(tc: &mut Tc<'_>, f: QNameId) -> TCM<u32> {
    let Some(t) = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        return crate::monad::base::impossible();
    };
    let (gamma, _) = split::pi_view(tc, t)?;
    Ok(gamma.len() as u32)
}

fn infer_missing_clause(
    tc: &mut Tc<'_>,
    f: QNameId,
    sc: &SplitClause,
    target: crate::syntax_internal::DomId,
) -> TCM<Clause> {
    if !tc.context_telescope().is_empty() {
        return Err(TCErr::NotImplemented(
            "inferMissingClause in a non-empty ambient context",
        ));
    }
    // `scCheckpoints` (`Coverage.hs:116-127`, the #8687 fix): the
    // definition site's checkpoints, weakened over the rest of the
    // definition's telescope (`addContext gamma1 $ viewTC eCheckpoints`),
    // then carried through every split (`applySplitPSubst rho cps`).  The
    // splits compose to the substitution the split clause's own patterns
    // for the root variables make, so that is applied once here: the
    // checkpoint for the split clause's telescope is a child of the site's,
    // reached by `raiseS |gamma1|` and then by those patterns as terms.
    let Some((site, k)) = tc.env.cold.cover_site else {
        return Err(TCErr::NotImplemented(
            "inferMissingClause with no recorded definition site (scCheckpoints)",
        ));
    };
    let n = root_arity(tc, f)?;
    if k > n || sc.pats.len() < n as usize {
        return crate::monad::base::impossible();
    }
    let raise = crate::substitute::raise_s(&mut tc.st.terms, n - k);
    let c1 = tc.st.new_checkpoint(site, raise);
    let mut us: Vec<crate::syntax_internal::TermId> = Vec::with_capacity(n as usize);
    for p in from_split_patterns(&sc.pats[..n as usize]) {
        us.push(crate::rules::lhs::unify::pattern_to_term(tc, &p.thing.thing)?);
    }
    us.reverse();
    let tau = crate::substitute::parallel_s(&mut tc.st.terms, &us);
    let cps = tc.st.new_checkpoint(c1, tau);
    let dom = *tc.st.terms.dom(target);
    let t = crate::rules::term::dom_type(tc, target);
    let tel = sc.tel.clone();
    // The variable stack describes the same binders as the context (the
    // reflection machinery a tactic runs on reads both); the split clause's
    // variables have no source names.
    let mut vars = tc.env.vars.clone();
    for e in &tel.entries {
        let modality = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.clone();
        vars = Some(crate::rules::VarStack::push(
            &vars,
            crate::rules::VarEntry::Bound { name: None, modality },
        ));
    }
    // `inferMissingClause f … = setCurrentRange f $ do …`.
    let fr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(tc.st.terms.qname(f)));
    let rhs = tc.trace_range(fr, |tc| tc.scoped(|env| env.vars = vars, |tc| tc.add_context_tele(&tel, |tc| {
        // `locallyTC eCheckpoints (const cps) $ checkpoint IdS`.
        let fresh = tc.st.new_checkpoint(cps, crate::substitute::id_s());
        tc.scoped(|e| e.current_checkpoint = fresh, |tc| match dom.tactic {
            Some(tac) => {
                let (vm, v) = crate::meta_vars::new_value_meta(tc, t)?;
                crate::meta_vars::dont_run_meta_occurs_check(tc, vm);
                crate::reflection::eval::unquote_tactic(tc, tac, v, t)?;
                Ok::<_, TCErr>(v)
            }
            None => Ok(crate::meta_vars::new_instance_meta(tc, t)?.1),
        })
    })))?;
    let info = tc.st.terms.arg_info(dom.info).clone();
    Ok(Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel: sc.tel.clone(),
        named_pats: from_split_patterns(&sc.pats).into_boxed_slice(),
        body: Some(rhs),
        ty: Some(agda_syntax::common::Arg::new(info, t)),
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::MaybeRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    })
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
            // `cl <- applyCl sc cl0 mps; … coverPatterns = [cl]`.
            //
            // Upstream's `cl` is lazy and is only ever forced where
            // `coverageCheck` stores `qss`, i.e. `when (isJust (optCubical
            // opts) || optKeepCoveringClauses opts)` (`Coverage.hs:165`).  So
            // it is built here under `--cubical` only: elsewhere nothing reads
            // it, and building it could only add failure modes.
            if tc.st.pragma_options().cubical.is_some() {
                r.covering.push(apply_cl(tc, sc, cl0, &mps)?);
            }
            Ok(Step::Leaf(r))
        }

        Match::No => {
            // `infer dom = isInstance dom || isJust (domTactic dom)`
            // (`Coverage.hs:326-336`): upstream *infers* the clause when the
            // target is an instance or `@tactic` domain (`cover` is only ever
            // run `YesInferMissing` here).  `inferMissingClause` is not
            // ported.  Reporting the case missing would be a CoverageIssue
            // that upstream never raises, a rejection for the wrong reason
            // (`test/Fail/Issue2288`, whose real error comes from the instance
            // search), so it is refused instead.
            if let Some(d) = sc.target {
                let dm = tc.st.terms.dom(d);
                let (info, tactic) = (dm.info, dm.tactic);
                if agda_syntax::common::is_instance(tc.st.terms.arg_info(info)) || tactic.is_some() {
                    let cl = infer_missing_clause(tc, f, sc, d)?;
                    let mut r = CoverResult::leaf(sc.tel.len() as u32);
                    if tc.st.pragma_options().cubical.is_some() {
                        r.covering.push(cl.clone());
                    }
                    r.generated.push(cl);
                    return Ok(Step::Leaf(r));
                }
            }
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
                    split_on_a_variable(tc, f, cs, sc, &on_vars)
                }

                // We must introduce the remaining arguments before we can
                // split on them.
                BlockedOnResult::BlockedOnApply(r#match::ApplyOrIApply::IsApply) => {
                    let (tel, sc2) = split::insert_trailing_args_force(tc, sc, true)?;
                    if tel.is_empty() {
                        if final_split {
                            return Err(TCErr::NotImplemented(
                                "a match blocked on an argument that cannot be introduced",
                            ));
                        }
                        split_on_a_variable(tc, f, cs, sc, &on_vars)
                    } else {
                        Ok(Step::Retry(sc2))
                    }
                }

                // ```haskell
                // trySplitRes (BlockedOnApply IsIApply) finalSplit splitError cont = do
                //   caseMaybeM (splitResultPath f sc) fallback $
                //     (cover infermissing f cs . snd) <=< insertTrailingArgs False
                //   where
                //     fallback | finalSplit = __IMPOSSIBLE__
                //              | otherwise  = cont
                // ```
                //
                // (`Coverage.hs:592`): "it was an IApply pattern, so we might
                // just need to introduce the variable now".
                BlockedOnResult::BlockedOnApply(r#match::ApplyOrIApply::IsIApply) => {
                    match split::split_result_path(tc, sc)? {
                        Some(sc1) => {
                            let (_, sc2) = split::insert_trailing_args_force(tc, &sc1, false)?;
                            Ok(Step::Retry(sc2))
                        }
                        None if final_split => Err(TCErr::NotImplemented(
                            "a match blocked on a path argument whose target is not a path type",
                        )),
                        None => split_on_a_variable(tc, f, cs, sc, &on_vars),
                    }
                }

                // Agda issue #8139.  Blocked on a copattern, but some clauses
                // have none: try the ordinary splits.  (The old logic
                // `splitError CosplitCatchall`ed on a final split here; the
                // new one "allows copattern catchalls for the sake of further
                // splitting but they are reported as unreachable".)
                BlockedOnResult::BlockedOnProj(true) if !final_split => {
                    split_on_a_variable(tc, f, cs, sc, &on_vars)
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
                        // `mapM (traverseF $ cover infermissing f cs <=<
                        //  (snd <.> insertTrailingArgs False)) scs`
                        // (`Coverage.hs:629`): each projection's clause gets
                        // the arguments of the field's type introduced
                        // *before* it is covered.  That matters for a field
                        // no clause defines: its missing case then carries
                        // those arguments, and if one of them is empty
                        // (`inv : ⊥ → A`) `checkEmptyTel` turns the case
                        // into an inferred absurd clause instead of a
                        // `CoverageIssue`.
                        Some(cov) => {
                            let mut children = Vec::with_capacity(cov.clauses.len());
                            for (tag, c) in cov.clauses {
                                let (_, c2) = split::insert_trailing_args_force(tc, &c, false)?;
                                children.push((tag, c2));
                            }
                            Ok(Step::Descend {
                                arg: cov.split_arg,
                                children,
                                parent: None,
                                extra: None,
                            })
                        }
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
                        None => split_on_a_variable(tc, f, cs, sc, &on_vars),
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
    f: QNameId,
    cs: &[Clause],
    sc: &SplitClause,
    bs: &[r#match::BlockingVar],
) -> TCM<Step> {
    let xs = split::split_strategy(bs);
    let mut last: Option<TCErr> = None;
    // The payload of `last`, when it is a stuck unification and error
    // rendering records (`error_pretty::stash_unification_stuck`).
    let mut last_unif = None;
    for allow in [
        AllowPartialCover::NoAllowPartialCover,
        AllowPartialCover::YesAllowPartialCover,
    ] {
        for x in &xs {
            let mark = tc.st.undo_mark();
            crate::error_pretty::clear_unification_stuck(tc);
            match split::split(tc, allow, sc, x) {
                Ok(cov) => {
                    tc.st.commit(mark);
                    // `(results_trX, cs) <- createMissingIndexedClauses f n x sc scs' cs`
                    // (`Coverage.hs:521`), before the `hcomp` branch.
                    let extra = indexed::create_missing_indexed_clauses(
                        tc,
                        f,
                        cov.split_arg,
                        x.var,
                        sc,
                        &cov.infos,
                    )?;
                    // `createMissingHCompClause f n x sc newSc cs`
                    // (`Coverage.hs:523-530`), after the indexed clauses:
                    // its verdict, `CannotCreateMissingClause`, a type error
                    // outside `altM1`, so never a reason to try another
                    // variable.
                    // It runs under `createMissingHCompClause`'s
                    // `setCurrentRange f` (`Coverage/Cubical.hs:919`).
                    if let Some(ob) = &cov.hcomp_obligation {
                        let fr = crate::monad::base::CallRange::of(
                            agda_syntax::position::HasRange::range(tc.st.terms.qname(f)),
                        );
                        tc.trace_range(fr, |tc| split::discharge_hcomp_obligation(tc, sc, ob))?;
                    }
                    return Ok(Step::Descend {
                        arg: cov.split_arg,
                        children: cov.clauses,
                        parent: Some((sc.clone(), x.var)),
                        extra,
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
                    // `altM1 (split …) xs` moves on to the next variable only
                    // on a `Left SplitError` (`Coverage.hs:508`): `split` is
                    // `ExceptT SplitError TCM`, and anything raised with
                    // `typeError` or thrown otherwise propagates out of
                    // `cover`.  So only upstream's recoverable split
                    // failures may try another variable here.  Everything
                    // else -- in particular this port's own refusals
                    // (`NotImplemented`) -- is fatal: trying the next
                    // variable after a refusal builds a case tree upstream
                    // never builds, with different definitional behaviour
                    // on open terms.
                    if !recoverable_split_error(&e) {
                        return Err(e);
                    }
                    // `altM1` "Returns the last error message if all fail"
                    // (`Utils/Monad.hs:146-151`), and the error of the
                    // `NoAllowPartialCover` pass is dropped by its handler
                    // (`\ _err -> continue xs YesAllowPartialCover …`,
                    // `Coverage.hs:353-355`): the last failure wins.
                    last = Some(e);
                    last_unif = crate::error_pretty::clear_unification_stuck(tc);
                }
            }
        }
    }
    match last {
        // `splitError err = … typeError . SplitError` (`Coverage.hs:356-362`):
        // a stuck unification the unifier certified as upstream's is raised
        // as upstream's error, `SplitError.UnificationStuck`.  Its blocker is
        // `Nothing`: a blocked unification is a pattern violation here
        // ([`split::split`]), never this reason.
        Some(TCErr::NotImplemented(why)) if why == split::CERTIFIED_UNIFICATION_STUCK => {
            let e = crate::rules::type_error::<()>(
                tc,
                crate::monad::base::TypeError::SplitError(
                    crate::monad::base::SplitError::UnificationStuck(None),
                ),
            );
            let site = crate::error_pretty::take_unification_stuck(tc, last_unif);
            let e = crate::error_pretty::with_site(e, site).unwrap_err();
            Err(with_range_of_candidate_clauses(tc, cs, sc, e))
        }
        Some(e) => Err(with_range_of_candidate_clauses(tc, cs, sc, e)),
        None => Err(TCErr::NotImplemented("no blocking variable could be split")),
    }
}

/// `withRangeOfCandidateClauses` (`Coverage.hs:357-374`, issue #3966):
/// `splitError` raises its `SplitError` under `setCurrentRange cands`, the
/// left-hand sides (`getRange = clauseLHSRange`) of the clauses whose match
/// against the split clause is not `No`.
///
/// Here `split` hands back an error already built where it was raised, so
/// its position is replaced by the one `typeError` would read at that
/// `setCurrentRange`.  Only a `SplitError`, which upstream builds at this
/// point, is moved; anything else propagated out of `split` with its own
/// range, and keeps it.  Should matching fail, the error is left as it was.
#[cold]
fn with_range_of_candidate_clauses(
    tc: &mut Tc<'_>,
    cs: &[Clause],
    sc: &SplitClause,
    mut e: TCErr,
) -> TCErr {
    if !recoverable_split_error(&e) {
        return e;
    }
    let mut cands = agda_syntax::position::Range::None;
    for c in cs {
        match r#match::match_clause(tc, &sc.pats, c) {
            Ok(Match::No) => {}
            Ok(_) => cands = cands.fuse(&c.lhs_range),
            Err(_) => return e,
        }
    }
    if let TCErr::TypeError(d) = &mut e {
        let _ = tc.trace_range(crate::monad::base::CallRange::of(cands), |tc| {
            d.call = tc.env.call.clone();
            d.range = tc.error_cold_range();
            Ok(())
        });
    }
    e
}

/// Is `e` one of upstream's `SplitError`s, the `Left` that `altM1` in
/// `cover`'s `continue` steps past (`Coverage.hs:507-510`)?
///
/// * a `TypeError::SplitError` (this port's spelling of upstream's
///   `SplitError` constructors, e.g. `CannotCreateMissingClause`);
/// * the two `GenericError`s `split` raises for upstream `SplitError`s:
///   `NotADatatype` ([`split::is_datatype`] and the literal split, "Cannot
///   split on argument of non-datatype") and `GenericSplitError`
///   ("precomputed set of constructors does not cover all cases",
///   `Coverage.hs:1435`);
/// * `UnificationStuck`, which this port raises as a `NotImplemented` only
///   when its unifier certifies the stuck problem as upstream's
///   ([`split::CERTIFIED_UNIFICATION_STUCK`]).
///
/// Every other error is not a `SplitError` upstream, or is a refusal of
/// this port, and is fatal.
fn recoverable_split_error(e: &TCErr) -> bool {
    use crate::monad::base::TypeError;
    match e {
        TCErr::TypeError(d) => match &d.kind {
            // `typeError . SplitError $ CannotCreateMissingClause …`
            // (`Coverage/Cubical.hs:929`) is thrown, never a `Left`.
            TypeError::SplitError(crate::monad::base::SplitError::CannotCreateMissingClause) => false,
            TypeError::SplitError(_) => true,
            TypeError::GenericError(m) => {
                &**m == "Cannot split on argument of non-datatype"
                    || &**m == "precomputed set of constructors does not cover all cases"
            }
            _ => false,
        },
        TCErr::NotImplemented(why) => *why == split::CERTIFIED_UNIFICATION_STUCK,
        _ => false,
    }
}

#[cfg(test)]
mod tests;
