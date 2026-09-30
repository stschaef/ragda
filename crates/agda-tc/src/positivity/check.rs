//! `checkStrictlyPositive` and `buildOccurrenceGraph`: the driver.
//!
//! Upstream interleaves three things in one `TCM` traversal — reducing types,
//! walking syntax, and mutating the graph.  Here they are separated into two
//! passes, and the reason is the borrow checker rather than taste:
//! [`analysis::Analyser`] holds `&TCState` for the whole walk, while
//! `normalise` and `telView` need `&mut`.  So:
//!
//! 1. [`plan_block`] takes `&mut Tc` and does *all* the reduction, producing a
//!    [`DefPlan`] per definition: plain data, no borrows.
//! 2. [`run_plans`] takes `&TCState` and walks the plans, building the graph.
//!
//! The split is also a decent thing on its own: it makes the reducing part and
//! the counting part separately testable, and a test can hand
//! [`run_plans`] a plan directly without going anywhere near the reducer.
//!
//! # The caller
//!
//! [`crate::rules::decl::check_positivity`], reached from `checkMutual`'s
//! `mutualChecks`.  It deliberately calls [`plan_block`] and [`run_plans`]
//! directly rather than [`check_strictly_positive`], because it needs the
//! [`OccGraph`](crate::positivity::graph::OccGraph) as well as the verdicts:
//! upstream's `checkStrictlyPositive` also does `setMutual` and
//! `setArgOccurrences` from that graph, and leaving `defArgOccurrences` empty
//! makes every argument of an already-checked data type read back `Mixed`,
//! which rejects `data Rose where node : List Rose -> Rose`.
//!
//! # Wiring: why `rules::data::warn_checks_not_run` still fires
//!
//! `rules/data.rs` and `rules/record.rs` now exist and emit one `TCWarning` per
//! data/record type saying "the positivity and termination checkers have not
//! run".  That warning is **still correct and is deliberately left in place**,
//! for three reasons:
//!
//! 1. It covers termination as well as positivity, and termination genuinely
//!    has not run.  It has since been **narrowed to termination alone**, which
//!    is still a true statement and still the only one left.
//! 2. [`check_strictly_positive`] takes a *mutual block* — upstream is called
//!    once per block from `Rules/Decl.hs`'s `mutualChecks`.  `check_mutual`
//!    now forms real blocks (`TCState::set_mutual_block`, called from
//!    `add_definition`) and `DatatypeData::mutual`/`RecordData::mutual` are
//!    written by `decl::set_mutual` from this module's own SCCs.  Calling
//!    this per definition instead would silently miss every mutual-recursion
//!    cycle, which is the interesting half of the check — see
//!    `check::tests::a_mutual_block_rejects_both_halves_of_a_negative_cycle`
//!    and `decl::tests::a_negative_cycle_through_a_mutual_block_is_rejected`.
//! 3. `rules/**` was outside that change's blast radius.
//!
//! The wiring that landed, in `Rules/Decl.hs`, is:
//!
//! ```text
//! let qs = /* the names of the mutual block */;
//! let verdicts = positivity::check::check_strictly_positive(tc, policy, inf, &qs)?;
//! for (q, v) in verdicts {
//!     match v {
//!         Positivity::StrictlyPositive { .. } => {}       // drop the warning
//!         Positivity::NotStrictlyPositive { .. } => /* NotStrictlyPositive, fatal */,
//!         Positivity::CannotDecide { why, .. } => /* keep a warning, naming `why` */,
//!         Positivity::NotChecked { .. } => {}             // the user asked
//!     }
//! }
//! ```
//!
//! and `warn_checks_not_run` has narrowed to termination only.  It was not
//! dropped for a name that comes back `CannotDecide`: that case does not
//! reach a warning at all, because `check_positivity` turns it into
//! `TCErr::NotImplemented` — this module saying it does not know, reported as
//! "we did not check this" (exit 86) rather than as "your program is wrong".

//! Within that, the pieces that are *deliberately* parked are all recorded as
//! [`Incompleteness`] rather than skipped, so a definition that hits one gets
//! [`Positivity::CannotDecide`] and not a pass.  Grep
//! `Incompleteness::Unported` in this file for the list.

use rustc_hash::FxHashMap;

use crate::monad::base::{Tc, TCM};
use crate::monad::state::{Defn, TCState};
use crate::positivity::analysis::{Analyser, DefArgInEnv, PathId, Start};
use crate::positivity::graph::{Incompleteness, OccGraph};
use crate::positivity::occurrence::{Node, Occurrence, Step};
use crate::positivity::{decide_positivity, Positivity, PositivityPolicy};
use crate::syntax_internal::{
    Clause, DBPatVar, DeBruijnPattern, Elim, Pattern, PatternInfoId, QNameId, Telescope, Term,
    TermId, Tier,
};

/// `maxBound :: Int` — the "formal arity" of anything that is not a function,
/// i.e. no argument is ever considered to be beyond it.
const UNBOUNDED_ARITY: u32 = u32::MAX;

/* -------------------------------------------------------------------------- */
/* Plans                                                                      */
/* -------------------------------------------------------------------------- */

/// Everything the traversal needs about one definition, with all reduction
/// already done.
#[derive(Clone, Debug)]
pub enum DefPlan {
    /// `Function{}`: the clauses, already taken apart.
    Function {
        clauses: Vec<(Vec<DeBruijnPattern>, Option<TermId>)>,
        /// `getDefArity`: how many arguments the *type* says the definition
        /// takes.  A clause with fewer patterns than this is one upstream
        /// would have run through `etaExpandClause`; see [`run_plans`], which
        /// is the reader.
        arity: u32,
    },
    /// `Datatype{}`.
    Datatype {
        /// `dataPars`.
        n_pars: u32,
        /// The length of the type's full telescope: parameters *and* indices.
        n_tel: u32,
        constructors: Vec<ConPlan>,
    },
    /// `Record{}`: the field telescope, minus the parameters.
    Record {
        /// The parameter prefix, whose entries become the argument
        /// environment.
        n_pars: u32,
        /// The fields, i.e. the telescope past the parameters.
        fields: Telescope,
    },
    /// `Constructor{}`, `Axiom{}`, `DataOrRecSig{}`, `Primitive{}`,
    /// `GeneralizableVar{}`: arguments are hard-wired, nothing to walk.
    Nothing,
    /// Something the planner could not handle.  Becomes a `Mixed` self-edge
    /// and a [`Positivity::CannotDecide`].
    Gap(Incompleteness),
}

/// `paramsToDefArgs`: the argument environment a datatype's or record's
/// parameter telescope induces.
///
/// The environment is indexed by **de Bruijn index** (`topDefArgs !! (x -
/// locals)`), so entry `i` is the `i`-th innermost parameter, which is
/// parameter number `n - 1 - i`.  Upstream gets the reversal for free, by
/// consing:
///
/// ```haskell
/// paramsToDefArgs tel = go 0 (telToList tel) [] where
///   go i as acc = case as of
///     []   -> acc
///     a:as -> go (i + 1) as (DefArgInEnv i occs : acc)
/// ```
///
/// Mapping entry `i` to parameter `i` instead reads *every* parameter of a
/// multi-parameter type as the wrong one, which is silent: for a two-parameter
/// family it swaps them, so an index-induced `Mixed` on the second parameter is
/// attributed to the first and the offending type passes the positivity check.
/// `test/Fail/Issue690.agda` is exactly that, and it proves `⊥`.
///
/// `polarities` is left empty.  Upstream fills it from
/// `getOccurrencesFromType`, which needs `--polarity` and a reduction; empty
/// means "every argument of this parameter is `Mixed`", which is what
/// `--polarity` off gives and is the conservative direction.
fn params_to_def_args(n_pars: u32) -> Vec<DefArgInEnv> {
    (0..n_pars)
        .rev()
        .map(|i| DefArgInEnv {
            arg_index: i,
            polarities: Vec::new(),
        })
        .collect()
}

/// One constructor of a datatype, with its argument telescope split out.
#[derive(Clone, Debug)]
pub struct ConPlan {
    pub name: QNameId,
    /// The constructor's arguments — the telescope past the datatype's
    /// parameters.  Normalised, as upstream does (`test/succeed/Bush.agda`).
    pub arguments: Telescope,
    /// The datatype's parameters, as an argument environment.
    pub parameters: Vec<DefArgInEnv>,
    /// The index arguments of the constructor's target type.
    pub target_indices: Vec<TermId>,
    /// The number of binders the target's indices sit under.
    pub locals: u32,
}

/* -------------------------------------------------------------------------- */
/* Pass 1: planning                                                           */
/* -------------------------------------------------------------------------- */

/// `preprocessMutuals`: the names of the block, mapped to the formal arity
/// beyond which an argument occurs `Mixed` in its definition.
///
/// Upstream eta-expands the clauses first, so that a function defined by
/// `f = \x -> ...` counts `x`.  This port does not have `etaExpandClause`, so
/// the arity is the minimum *pattern count*, which can be an under-estimate.
/// Under-estimating is the conservative direction — more arguments fall past
/// the arity and get `Mixed` — so it is not recorded as a gap.
#[must_use]
pub fn preprocess_mutuals(st: &TCState, qs: &[QNameId]) -> FxHashMap<QNameId, u32> {
    let mut mutuals = FxHashMap::default();
    for &q in qs {
        let Some(def) = st.def_id(q).and_then(|i| st.definition(i)) else {
            continue;
        };
        match &def.the_def {
            // Postulates and primitives are external to the block.
            Defn::Axiom { .. } | Defn::Primitive(_) => {}
            Defn::Function(f) => {
                let arity = f
                    .clauses
                    .iter()
                    .map(|c| u32::try_from(c.named_pats.len()).unwrap_or(UNBOUNDED_ARITY))
                    .min()
                    .unwrap_or(0);
                mutuals.insert(q, arity);
            }
            _ => {
                mutuals.insert(q, UNBOUNDED_ARITY);
            }
        }
    }
    mutuals
}

/// Reduce everything the traversal will need, for one mutual block.
///
/// This is the only part that touches `&mut Tc`.
pub fn plan_block(tc: &mut Tc<'_>, qs: &[QNameId]) -> TCM<Vec<(QNameId, DefPlan)>> {
    let mut out = Vec::with_capacity(qs.len());
    for &q in qs {
        out.push((q, plan_definition(tc, q)?));
    }
    Ok(out)
}

fn plan_definition(tc: &mut Tc<'_>, q: QNameId) -> TCM<DefPlan> {
    let Some(def) = tc.st.def_id(q).and_then(|i| tc.st.definition(i)) else {
        return Ok(DefPlan::Gap(Incompleteness::MissingDefinition(
            "definition in the mutual block",
        )));
    };
    let ty = def.ty.get();
    let the_def = def.the_def.clone();

    Ok(match the_def {
        Defn::Function(f) => {
            // `cs <- mapM etaExpandClause =<< instantiateFull cs`
            // (`preprocessMutuals`).  A clause the expansion cannot do exactly
            // is left as written, and [`run_plans`] gives its un-matched
            // argument positions the `Mixed` edge instead; see
            // [`eta_expand_clause`].
            let clauses = f
                .clauses
                .iter()
                .map(|c| {
                    eta_expand_clause(tc, c).unwrap_or_else(|| {
                        (
                            c.named_pats.iter().map(|p| p.thing.thing.clone()).collect(),
                            c.body,
                        )
                    })
                })
                .collect::<Vec<_>>();
            // `getDefArity`, the same number `rules::decl::set_arg_occurrences`
            // reads back the occurrences at, so that a position this analysis
            // never gave an edge to is a position that analysis reports.
            let projection_args = f
                .projection
                .as_ref()
                .map_or(0, |p| p.index.saturating_sub(1));
            let arity = def_arity(tc, ty, projection_args)?;
            DefPlan::Function { clauses, arity }
        }

        // Issue #8696: a data or record type created by a module application is
        // defined by the pattern-less clause `N.D = M.D args`, which upstream
        // eta-expands before analysing.  `etaExpandClause` is not ported, and
        // *not* eta-expanding makes the analysis see no occurrence of the
        // parameters at all — which would read as `Unused`, i.e. as a pass.
        // That is the exact failure mode this module exists to prevent.
        Defn::Datatype(d) if d.clause.is_some() => {
            DefPlan::Gap(Incompleteness::Unported("data type copy (issue #8696)"))
        }
        Defn::Record(r) if r.clause.is_some() => {
            DefPlan::Gap(Incompleteness::Unported("record type copy (issue #8696)"))
        }

        Defn::Datatype(d) => {
            if !d.path_cons.is_empty() {
                // Higher constructors need `telViewPathBoundary` for their
                // endpoints, which is not ported.
                return Ok(DefPlan::Gap(Incompleteness::Unported(
                    "higher constructor endpoints (telViewPathBoundary)",
                )));
            }
            if d.transp.is_some() {
                return Ok(DefPlan::Gap(Incompleteness::Unported(
                    "transport constructor of an indexed cubical family",
                )));
            }
            let (tel_d, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
            let n_tel = u32::try_from(tel_d.entries.len()).unwrap_or(0);
            let n_pars = d.n_pars;

            // Upstream counts a leading index of type `Size` as a parameter
            // (`isSizeType`, issue #2554).  `isSizeType` is not available here.
            // Treating such an index as an index gives it `Mixed`, which is the
            // conservative direction, so this is a note and not a gap.

            let mut constructors = Vec::new();
            for &c in d.cons.iter() {
                match plan_constructor(tc, q, c, n_pars)? {
                    Ok(plan) => constructors.push(plan),
                    Err(gap) => return Ok(DefPlan::Gap(gap)),
                }
            }

            // ---- `--cubical-compatible`'s transport constructor ------------
            //
            // `OccurrenceAnalysis.hs:734` reads `dataTranspIx` and analyses it
            // as one more constructor:
            //
            // ```haskell
            // Datatype{dataPars = np0, dataCons = cs, dataTranspIx = trx} -> ...
            //   cs <- maybe (pure cs) (\c -> pure (cs ++ [c])) trx
            // ```
            //
            // `dataTranspIx` is `Just` exactly when `checkDataDef` ran
            // `defineTranspIx` (`Rules/Data.hs:192`, `whenM
            // cubicalCompatibleOption`), and that returns `Nothing` unless the
            // family is **indexed** (`if nixs == 0 then return Nothing`).
            // So the condition below is upstream's, not an approximation of it.
            //
            // This port does not *build* `transpX-D` — see `rules::data`'s park
            // list — so without this the occurrences it carries are simply
            // absent, and absent occurrences are absent edges, which is the
            // **wrong-accept** direction.  It is not hypothetical; the witness
            // is `scripts/cubical-oracle.sh`'s `RejTranspIxPos` / `AccWithKPos`
            // pair, one file with the flag flipped, on which `agda` 2.9.0
            // itself answers `[NotStrictlyPositive]` and exit 0 respectively.
            if d.n_ixs > 0 && tc.st.pragma_options().cubical_compatible_option() {
                match plan_transp_ix(tc, q, n_pars, &tel_d, &d) {
                    Ok(plan) => constructors.push(plan),
                    Err(gap) => return Ok(DefPlan::Gap(gap)),
                }
            }

            DefPlan::Datatype {
                n_pars,
                n_tel,
                constructors,
            }
        }

        Defn::Record(r) => {
            // Upstream reads `recPars` directly.  `RecordData` has no such
            // field (see the port notes: it should gain one), so the count is
            // recovered from the invariant `recTel = parameters ++ fields`.
            // If that invariant does not hold the split is meaningless, and a
            // meaningless split is exactly how a field would go uncounted.
            let entries = r.tel.entries.clone();
            let Some(n_pars) = entries.len().checked_sub(r.fields.len()) else {
                return Ok(DefPlan::Gap(Incompleteness::MissingDefinition(
                    "record has more fields than telescope entries (no recPars to fall back on)",
                )));
            };
            let n_pars = u32::try_from(n_pars).unwrap_or(0);
            if (n_pars as usize) > entries.len() {
                return Ok(DefPlan::Gap(Incompleteness::MissingDefinition(
                    "record parameter count exceeds its telescope",
                )));
            }
            let fields = Telescope {
                entries: entries[n_pars as usize..].to_vec(),
            };
            DefPlan::Record { n_pars, fields }
        }

        Defn::AbstractDefn(_) => DefPlan::Gap(Incompleteness::Unported(
            "abstract definition (upstream __IMPOSSIBLE__)",
        )),

        Defn::Constructor(_)
        | Defn::Axiom { .. }
        | Defn::DataOrRecSig { .. }
        | Defn::Primitive(_)
        | Defn::GeneralizableVar { .. } => DefPlan::Nothing,
    })
}

/* -------------------------------------------------------------------------- */
/* etaExpandClause                                                            */
/* -------------------------------------------------------------------------- */

/// How deep a pattern [`raise_pattern`] will rebuild before giving up.
///
/// A pattern nests as deep as the source writes it, so this is user-sized
/// data and the recursion needs a bound.  Exceeding it is not a wrong answer:
/// [`eta_expand_clause`] returns the clause unexpanded, and [`run_plans`] then
/// gives every un-matched argument position the `Mixed` edge, which is the
/// refusing direction.
const MAX_PATTERN_DEPTH: u32 = 512;

/// `etaExpandClause` (`TypeChecking/Functions.hs:40`), as much of it as the
/// occurrence analysis reads: the patterns and the body.
///
/// ```haskell
/// etaExpandClause (Clause rl rf ctel ps (Just body) (Just t) …) = do
///   TelV tel0 t' <- addContext ctel $ telView $ unArg t
///   let ltel = useNames (peekLambdas body) $ telToList tel0
///       tel  = telFromList ltel
///       n    = size tel
///       ps'   = raise n ps ++! teleNamedArgs tel
///       body' = raise n body `apply` teleArgs tel
/// ```
///
/// `preprocessMutuals` runs this over every clause of every `Function` before
/// it computes occurrences, and *not* running it is unsound: a clause says
/// nothing about the arguments it did not match, so those read back `Unused`,
/// and `Unused` is a pass.  Upstream's own comment names the case — "used
/// instead of special treatment of lambdas (which was unsound: Issue #121)".
///
/// # What it returns, and the fallback
///
/// `Some((pats, body))` is the expanded clause; `None` means "not expanded",
/// and [`run_plans`] then falls back to a `Mixed` edge per un-matched
/// position.  `None` is returned whenever the expansion cannot be done
/// *exactly* — no clause type, no `Pi` to expand at, a pattern deeper than
/// [`MAX_PATTERN_DEPTH`], or a body whose head cannot be eliminated at all.
/// The two paths are opposite in precision and the same in direction: the
/// expansion is what upstream computes, the fallback is strictly worse than
/// it, and neither can attribute *less* than upstream to an argument.
///
/// # Deviations
///
/// * Upstream's `telView` reduces; [`crate::telescope::tele_view`] does not.
///   A clause type that only becomes a `Pi` after unfolding a definition is
///   therefore expanded less far here, and the residue takes the `Mixed`
///   fallback — fewer expansions, more rejection.
/// * `useNames`/`peekLambdas` only choose *names* for the inserted binders.
///   Nothing downstream of here reads a pattern variable's name (the argument
///   environment is built from de Bruijn indices in
///   `Analyser::occurrences_in_clause`), so the telescope's own names are
///   used and the lambdas are not peeked at.
fn eta_expand_clause(
    tc: &mut Tc<'_>,
    cl: &Clause,
) -> Option<(Vec<DeBruijnPattern>, Option<TermId>)> {
    let body = cl.body?;
    let ty = cl.ty.as_ref()?.thing;
    let (tel0, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    let n = u32::try_from(tel0.entries.len()).ok()?;
    if n == 0 {
        return None;
    }

    // `raise n ps`: every pattern variable is now `n` binders further out,
    // because the inserted ones sit *innermost*.
    let mut pats: Vec<DeBruijnPattern> = Vec::with_capacity(cl.named_pats.len() + n as usize);
    for p in cl.named_pats.iter() {
        pats.push(raise_pattern(tc, n, &p.thing.thing, 0)?);
    }

    // `teleNamedArgs tel`: the inserted patterns, outermost first, so entry
    // `j` of the telescope is the variable at index `n - j - 1`.  That is the
    // same numbering `crate::telescope::tele_args` gives the elims below, and
    // the two must agree or every inserted argument lands in the wrong column
    // of the argument environment.
    for (j, e) in tel0.entries.iter().enumerate() {
        let index = n - u32::try_from(j).ok()? - 1;
        pats.push(Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: e.name,
                index,
            },
        ));
    }

    // `raise n body `apply` teleArgs tel`.
    let raised = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, body);
    // `apply_elims` beta-reduces a `Lam` head and *panics* on a head that
    // cannot be eliminated at all (`Lit`, `Pi`, `Sort`, `Level`).  A
    // well-typed clause whose type has `n` more `Pi`s cannot have such a body,
    // but "cannot happen" is not a reason to be able to panic on user input,
    // so the head is checked and an unexpandable one takes the fallback.
    if matches!(
        tc.st.terms.term(raised),
        Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_)
    ) {
        return None;
    }
    let es = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel0);
    let body = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, raised, &es);

    Some((pats, Some(body)))
}

/// `raise n` on a de Bruijn pattern: every bound variable moves out by `n`,
/// and the terms a dot or path pattern carries are raised with it.
///
/// `None` past [`MAX_PATTERN_DEPTH`]; see it for why that is not a wrong
/// answer.
fn raise_pattern(
    tc: &mut Tc<'_>,
    n: u32,
    p: &DeBruijnPattern,
    depth: u32,
) -> Option<DeBruijnPattern> {
    if depth >= MAX_PATTERN_DEPTH {
        return None;
    }
    Some(match p {
        Pattern::VarP(i, v) => Pattern::VarP(
            *i,
            DBPatVar {
                name: v.name,
                index: v.index.checked_add(n)?,
            },
        ),
        Pattern::DotP(i, t) => Pattern::DotP(
            *i,
            crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, *t),
        ),
        Pattern::LitP(i, l) => Pattern::LitP(*i, *l),
        Pattern::ProjP(o, d) => Pattern::ProjP(*o, *d),
        Pattern::IApplyP(i, x, y, v) => Pattern::IApplyP(
            *i,
            crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, *x),
            crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, *y),
            DBPatVar {
                name: v.name,
                index: v.index.checked_add(n)?,
            },
        ),
        Pattern::ConP(c, ci, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for a in ps.iter() {
                let mut a2 = a.clone();
                a2.thing.thing = raise_pattern(tc, n, &a.thing.thing, depth + 1)?;
                out.push(a2);
            }
            Pattern::ConP(*c, ci.clone(), out.into_boxed_slice())
        }
        Pattern::DefP(i, d, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for a in ps.iter() {
                let mut a2 = a.clone();
                a2.thing.thing = raise_pattern(tc, n, &a.thing.thing, depth + 1)?;
                out.push(a2);
            }
            Pattern::DefP(*i, *d, out.into_boxed_slice())
        }
    })
}

/// Take a constructor's type apart into "the datatype's parameters", "the
/// constructor's own arguments" and "the indices of the target".
///
/// `d` is the datatype the constructor belongs to.  It is passed in because
/// the target's head has to be *checked* against it rather than assumed; see
/// the comment on the `indices` match below, and issue #4447.
fn plan_constructor(
    tc: &mut Tc<'_>,
    d: QNameId,
    c: QNameId,
    n_pars: u32,
) -> TCM<Result<ConPlan, Incompleteness>> {
    let Some(def) = tc.st.def_id(c).and_then(|i| tc.st.definition(i)) else {
        return Ok(Err(Incompleteness::MissingDefinition("constructor")));
    };
    let ty = def.ty.get();
    // ```haskell
    // -- Andreas, 2020-02-15, issue #4447:
    // -- Allow UnconfimedReductions here to make sure we get the constructor
    // -- type in same way as it was obtained when the data type was checked.
    // (TelV tel t, bnd) <- putAllowedReductions allReductions $
    //                        telViewPathBoundary . defType =<< getConstInfo c
    // ```
    //
    // `allReductions` is `AllowedReductions::ALL`, which carries
    // `UNCONFIRMED` — the flag that permits unfolding a function whose
    // termination has not been decided *yet*, which is every function in the
    // constructor's own mutual block.  Without it `c : (x : A) → F x` with
    // `F x = D (f x)` beside it keeps `F x` as its target and the head check
    // below refuses the whole data type.
    //
    // `telViewPathBoundary` is not ported: the path-boundary half is what
    // `plan_definition`'s `path_cons` arm already refuses outright, so the
    // telescope half is all that is reachable here.  A reduction that raises
    // falls back to the non-reducing view, whose target then fails the head
    // check — a refusal, not a guess.
    let (tel, target) = tc
        .scoped(
            |e| e.allowed_reductions = crate::monad::base::AllowedReductions::ALL,
            |tc| crate::coverage::split::pi_view(tc, ty),
        )
        .unwrap_or_else(|_| crate::telescope::tele_view(&mut tc.st.terms, ty));
    if (n_pars as usize) > tel.entries.len() {
        return Ok(Err(Incompleteness::MissingDefinition(
            "constructor telescope shorter than the datatype's parameters",
        )));
    }
    let (_tel0, tel1) = tel.entries.split_at(n_pars as usize);
    let parameters: Vec<DefArgInEnv> = params_to_def_args(n_pars);

    // Upstream normalises the constructor's argument telescope before counting
    // (`test/succeed/Bush.agda` needs it).  Without normalisation an occurrence
    // can hide behind an unreduced `Def`, which is the unsound direction, so a
    // failure here is a gap rather than a shrug.
    let mut arguments = Telescope {
        entries: tel1.to_vec(),
    };
    match normalise_telescope(tc, &mut arguments) {
        Ok(()) => {}
        Err(why) => return Ok(Err(why)),
    }

    // The indices of the target `D pars ixs`.
    //
    // # The head is checked, not assumed (issue #4447)
    //
    // Upstream's arm is `Def _ es -> …` with `__IMPOSSIBLE__` for everything
    // else, and it can afford the `_` because it reaches here with a
    // constructor type the checker has already reduced under
    // `putAllowedReductions allReductions` — precisely the reduction issue
    // #4447 added, so that "the positivity checker sees the constructor types
    // in the same way as the type checker has seen them".
    //
    // This port does not force that reduction, so
    //
    // ```agda
    // data D : Set
    // D' = (D → ⊥) → D
    // data D where abs : D'
    // ```
    //
    // arrives here with the target `Def D' []`.  That is a `Def`, so the arm
    // matched; `es` was empty, so there were no indices; `tele_view` had found
    // no `Pi`, so the argument telescope was empty too — and `D` was reported
    // **strictly positive** with not one occurrence examined.
    // `~/agda/test/Fail/Issue4447False.agda` is that file, and its last line is
    // `Omega : ⊥`.
    //
    // The head is therefore compared against `d`.  A head that is not `d` is a
    // constructor type this port has not reduced far enough to analyse, which
    // is [`Incompleteness::NotNormalised`] and a refusal — the direction that
    // costs a `Succeed` case rather than admitting a proof of `⊥`.
    //
    // It is not merely latent: it was reachable, and exactly one thing kept it
    // out of the scorecard.  The termination checker refused both
    // `Issue4447False` and `Issue121` at exit 86, because call extraction gave
    // up on a *solved* sort meta elsewhere in the file
    // (`termination::rec_check`'s `MetaS` arm).  Fixing that gap turned both
    // into exit 0, which is how this was found.
    let target_term = target.term;
    let indices = match tc.st.terms.term(target_term) {
        Term::Def(h, _) if h != d => {
            return Ok(Err(Incompleteness::NotNormalised(
                "constructor target is a definition other than the datatype \
                 (issue #4447: it needs the reduction the type checker used)",
            )))
        }
        Term::Def(_, es) => {
            let tier = Tier::of(target_term.raw());
            let es: Vec<Elim> = tc.st.terms.elims(tier, es).to_vec();
            let mut ixs = Vec::new();
            for e in es.into_iter().skip(n_pars as usize) {
                match e {
                    Elim::Apply(_, t) => ixs.push(t),
                    // `allApplyElims` returns `Nothing`, which upstream turns
                    // into `__IMPOSSIBLE__`.
                    _ => {
                        return Ok(Err(Incompleteness::Unported(
                            "non-application elimination in a constructor target",
                        )))
                    }
                }
            }
            ixs
        }
        // Upstream is `__IMPOSSIBLE__` for everything else, but issue #4447
        // records that it was reachable: the target may be something that only
        // reduces to the datatype once unconfirmed reductions are confirmed.
        _ => {
            return Ok(Err(Incompleteness::NotNormalised(
                "constructor target is not a datatype application (issue #4447)",
            )))
        }
    };

    Ok(Ok(ConPlan {
        name: c,
        arguments,
        parameters,
        target_indices: indices,
        locals: u32::try_from(tel.entries.len()).unwrap_or(0) - n_pars,
    }))
}

/// The `transpX-D` pseudo-constructor `--cubical-compatible` gives an indexed
/// family, as `Positivity/OccurrenceAnalysis.hs:734` sees it.
///
/// # What upstream analyses
///
/// `Rules/Data.hs`'s `defineTranspIx` builds, for
/// `D : (p : Γ) (x : Δ) → Set ℓ` with `Δ` non-empty,
///
/// ```text
/// transpX-D : {p : Γ} (δ : Δ^I) (φ : I) → D p (δ i0) → D p (δ i1)
/// ```
///
/// where `Δ^I` is `expTelescope I Δ`: each `(x : T)` of `Δ` becomes
/// `(x : I → T)`, and every reference to an earlier index inside a later one
/// becomes that index applied to the interval variable.  `OccurrenceAnalysis`
/// then treats this exactly like a constructor of `D`: it splits the telescope
/// at `dataPars`, normalises the tail, and collects `ConArgType` occurrences in
/// it and `IndArgType`/`Mixed` occurrences in the target's indices.
///
/// # What is built here, and why it is the same graph
///
/// This port has no interval and no `transpX-D`, so the telescope is rebuilt
/// from `D`'s own type.  Three substitutions, each of which leaves the
/// occurrence graph unchanged — *not* an over-approximation, an equality:
///
/// 1. **`Δ^I` is replaced by `Δ`.**  `occurrences` of `Pi I (Abs T)` is
///    `occurrences I` under `LeftOfArrow` plus `occurrences T` at the *same*
///    occurrence; the domain is `primIntervalType`, a `Def` of a primitive
///    that can never be in the mutual block, so its only edges leave the
///    block and are dropped.  What is left is `occurrences T`, which is what
///    `Δ` gives directly.
/// 2. **`δ i` is replaced by `δ`.**  Both are the *same* de Bruijn variable,
///    and [`Analyser::var`](crate::positivity::analysis::Analyser) records no
///    occurrence for a variable below `locals` — only its arguments, at
///    `Mixed`, and the dropped argument is the interval variable, which again
///    has no edge into the block.
/// 3. **`(φ : I)` is dropped**, by the argument in (1).
///
/// The final argument `D p (δ i0)` becomes `D` applied to its own telescope —
/// the same head, the same parameter arguments, and index arguments that are
/// local variables either way.  The target's indices (`δ i1`) are all local
/// variables, whose `IndArgType`/`Mixed` walk contributes no edge, so
/// `target_indices` is empty rather than approximated.
///
/// A gap here is an [`Incompleteness`], never a silent skip: this function
/// exists because the *missing* edges were the unsound direction.
fn plan_transp_ix(
    tc: &mut Tc<'_>,
    q: QNameId,
    n_pars: u32,
    tel_d: &Telescope,
    d: &crate::monad::state::DatatypeData,
) -> Result<ConPlan, Incompleteness> {
    let n_tel = u32::try_from(tel_d.entries.len()).unwrap_or(0);
    let Some(n_ixs) = n_tel.checked_sub(n_pars) else {
        return Err(Incompleteness::MissingDefinition(
            "datatype telescope shorter than its own parameter count",
        ));
    };
    if n_ixs == 0 {
        // `defineTranspIx` returns `Nothing`, so upstream has nothing to add.
        // Reached only if `dataIxs` and the type's telescope disagree, which
        // would mean the split below is meaningless.
        return Err(Incompleteness::MissingDefinition(
            "datatype records indices its type does not have",
        ));
    }

    // The sort of `D p x`, stated in the context `Γ` of the parameters, then
    // raised under the `n_ixs` index binders so that it is stated where the
    // synthetic domain sits.  Nothing in the analyser reads a `Dom`'s sort —
    // `Analyser::dom` walks `as_type().term` only — but `as_type` panics on a
    // `Dom` without one, and a deliberately wrong sort is the kind of value
    // that outlives the reason it was safe.
    let Some(s0) = crate::rules::data::data_sort_of(tc, d) else {
        return Err(Incompleteness::MissingDefinition(
            "datatype sort is not a sort",
        ));
    };
    let rho = crate::substitute::raise_s(&mut tc.st.terms, n_ixs);
    let sort = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s0);

    // `D` applied to its whole telescope: `teleElims` numbers from the inside,
    // so this is `D p₀ … pₙ x₀ … xₘ` under `n_tel` binders.
    let es = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, tel_d);
    let value = tc.st.terms.def(Tier::Scratch, q, &es);
    let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(sort),
            value,
        },
    );

    let mut arguments = Telescope {
        entries: tel_d.entries[n_pars as usize..].to_vec(),
    };
    arguments.entries.push(crate::syntax_internal::TeleEntry {
        name: agda_utils::Symbol::from_index(0),
        dom,
    });

    // Upstream normalises this telescope (`putAllowedReductions allReductions
    // $ telViewPathBoundary . defType`, then `normalise tel1`); an occurrence
    // hidden behind an unreduced `Def` is the unsound direction here too.
    normalise_telescope(tc, &mut arguments)?;

    Ok(ConPlan {
        // A label only: `run_plans` uses it for `Step::ConArgType` /
        // `Step::IndArgType`, which is the path a diagnostic prints.  The
        // generated name does not exist in this port's signature, so the
        // datatype's own name is the closest true thing to print.
        name: q,
        arguments,
        parameters: params_to_def_args(n_pars),
        // `δ i1`: local variables, which contribute no edge.  See the header.
        target_indices: Vec::new(),
        // **Unread as long as `target_indices` is empty**, which is the only
        // place `run_plans` consults it.  It is *not* upstream's number:
        // `transpX-D`'s own telescope is `np + n_ixs + (φ : I) + (D p (δ i0))`,
        // so `size tel - np` is `n_ixs + 2`, and the rebuilt `arguments` here
        // has `n_ixs + 1` entries because `(φ : I)` is dropped.  Filling in a
        // plausible-looking number rather than the right one is how a field
        // outlives the reason it was safe, so: if `target_indices` ever stops
        // being empty, this must become the count that matches whatever
        // telescope those terms are stated in, and neither `n_ixs` nor
        // `n_ixs + 2` is automatically it.
        locals: n_ixs,
    })
}

/// Normalise every domain of a telescope in place.
///
/// The domains are normalised *without* extending the context, which is the
/// one place this differs from upstream's `addContext tel0 $ normalise tel1`.
/// A domain with free variables therefore normalises as far as its free
/// variables allow and no further — which is exactly what `normalise` does
/// under a context of variables anyway, since a variable is already a normal
/// form.
fn normalise_telescope(tc: &mut Tc<'_>, tel: &mut Telescope) -> Result<(), Incompleteness> {
    for entry in &mut tel.entries {
        let dom = *tc.st.terms.dom(entry.dom);
        let value = match crate::reduce::normalise(tc, dom.value) {
            Ok(v) => v,
            Err(_) => {
                return Err(Incompleteness::NotNormalised(
                    "constructor argument telescope",
                ))
            }
        };
        if value != dom.value {
            let tier = Tier::of(value.raw());
            let mut d = dom;
            d.value = value;
            entry.dom = tc.st.terms.alloc_dom(tier, d);
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Pass 2: walking                                                            */
/* -------------------------------------------------------------------------- */

/// Walk the plans, building the occurrence graph.
///
/// `buildOccurrenceGraph`, minus the reduction that [`plan_block`] already did.
#[must_use]
pub fn run_plans(
    st: &TCState,
    policy: PositivityPolicy,
    inf: Option<QNameId>,
    plans: &[(QNameId, DefPlan)],
) -> OccGraph {
    let qs: Vec<QNameId> = plans.iter().map(|(q, _)| *q).collect();
    let mutuals = preprocess_mutuals(st, &qs);
    let mut a = Analyser::new(st, policy, mutuals, inf);

    for (q, plan) in plans {
        let q = *q;
        if std::env::var_os("RAGDA_POS_TRACE").is_some() {
            let kind = match plan {
                DefPlan::Nothing => "nothing",
                DefPlan::Gap(_) => "gap",
                DefPlan::Function { .. } => "function",
                _ => "other",
            };
            eprintln!("[pos] {:?} {kind}", st.terms.qname(q).name.concrete);
        }
        // Every definition's occurrences start under `InDefOf q`.
        let root = a.paths_mut().push(PathId::ROOT, Step::InDefOf(q));
        let def_occ = mutual_def_occ(st, q);

        match plan {
            DefPlan::Nothing => {}
            DefPlan::Gap(why) => a.note_gap(why.clone(), q),

            DefPlan::Function { clauses, arity } => {
                for (i, (pats, body)) in clauses.iter().enumerate() {
                    let iu = u32::try_from(i).unwrap_or(u32::MAX);
                    let path = a.paths_mut().push(root, Step::InClause(iu));
                    a.occurrences_in_clause(
                        q,
                        Node::DefNode(q),
                        path,
                        def_occ,
                        pats,
                        *body,
                    );

                    // The fallback for a clause [`eta_expand_clause`] could not
                    // expand exactly.  `pats` here is the *expanded* pattern
                    // list where the expansion succeeded, so this loop is empty
                    // for those; it covers only the residue.
                    //
                    // # Why a missing eta-expansion is the accepting direction
                    //
                    // A clause with fewer patterns than the definition's arity
                    // says nothing at all about the arguments it did not match:
                    // they never become pattern variables, so no occurrence is
                    // ever attributed to them, so `arg_occurrences` reads them
                    // back as `Unused` — and `Unused` is a *pass*.  This is the
                    // same failure mode the issue #8696 arm above refuses for
                    // data and record copies, and upstream's own comment on
                    // `etaExpandClause` names the case: "this is used instead
                    // of special treatment of lambdas (which was unsound:
                    // Issue #121)".
                    //
                    // `~/agda/test/Fail/Issue121.agda` is that file.  `F : Bool
                    // → Set → Set` is defined by `F true = bad` and `F false =
                    // λ A → A`, neither of which matches its second argument;
                    // `data D` then uses `F b D` in a constructor, and with
                    // `F`'s argument 1 reading `Unused` the occurrence of `D`
                    // inside it was never followed and `D` was reported
                    // strictly positive.  Agda rejects it `[NotStrictlyPositive]`.
                    //
                    // # What is done instead, and its direction
                    //
                    // Every argument position still unmatched gets the `Mixed`
                    // edge to the definition that `getOccurrencesFromType`
                    // returns when it cannot do better.  `Mixed` is the bottom
                    // of the occurrence lattice, so this can only make the
                    // analysis find *worse* occurrences than the expansion
                    // would: it rejects where upstream accepts, and it cannot
                    // accept anything upstream rejects.  The measurement that
                    // made this a fallback rather than the whole mechanism:
                    // with `Mixed` alone, `~/agda/test/Succeed/Issue121.agda`
                    // — the accepting twin of the `Fail` case above, whose
                    // `F true = id` *is* strictly positive once expanded —
                    // went from exit 0 to `[NotStrictlyPositive]`, and so did
                    // four more `Succeed` cases.
                    let matched = u32::try_from(pats.len()).unwrap_or(u32::MAX);
                    for j in matched..*arity {
                        a.add_plain_edge(
                            Node::ArgNode(q, j),
                            Node::DefNode(q),
                            Occurrence::Mixed,
                            path,
                        );
                    }
                }
            }

            DefPlan::Datatype {
                n_pars,
                n_tel,
                constructors,
            } => {
                // Every index of an inductive family occurs `Mixed` in the
                // family: an index is neither co- nor contravariant.
                let index_path = a.paths_mut().push(root, Step::InIndex);
                for i in *n_pars..*n_tel {
                    a.add_plain_edge(
                        Node::ArgNode(q, i),
                        Node::DefNode(q),
                        Occurrence::Mixed,
                        index_path,
                    );
                }

                for con in constructors {
                    let arg_path = a.paths_mut().push(root, Step::ConArgType(con.name));
                    a.occurrences_in_telescope(
                        Start {
                            top_def: q,
                            target: Node::DefNode(q),
                            arg_env: con.parameters.clone(),
                            path: arg_path,
                            occ: def_occ,
                            locals: 0,
                        },
                        &con.arguments,
                    );

                    // The indices the constructor's target is applied to occur
                    // `Mixed`: the family is invariant in them.
                    let ix_path = a.paths_mut().push(root, Step::IndArgType(con.name));
                    for &t in &con.target_indices {
                        a.occurrences_in_term(
                            Start {
                                top_def: q,
                                target: Node::DefNode(q),
                                arg_env: con.parameters.clone(),
                                path: ix_path,
                                occ: Occurrence::Mixed,
                                locals: con.locals,
                            },
                            t,
                        );
                    }
                }
            }

            DefPlan::Record { n_pars, fields } => {
                let parameters: Vec<DefArgInEnv> = params_to_def_args(*n_pars);
                a.occurrences_in_telescope(
                    Start {
                        top_def: q,
                        target: Node::DefNode(q),
                        arg_env: parameters,
                        path: root,
                        occ: def_occ,
                        locals: 0,
                    },
                    fields,
                );
            }
        }
    }

    a.finish()
}

/// `mutualDefOcc`, for the driver (the analyser has its own copy for the
/// `Def` case).
fn mutual_def_occ(st: &TCState, q: QNameId) -> Occurrence {
    let Some(def) = st.def_id(q).and_then(|i| st.definition(i)) else {
        return Occurrence::StrictPos;
    };
    match &def.the_def {
        Defn::Datatype(_) => Occurrence::GuardPos,
        Defn::Record(r) if !record_has_eta(r) => Occurrence::GuardPos,
        _ => Occurrence::StrictPos,
    }
}

fn record_has_eta(r: &crate::monad::state::RecordData) -> bool {
    use crate::monad::state::EtaEquality;
    matches!(
        r.eta_equality,
        EtaEquality::Specified(true) | EtaEquality::Inferred(true)
    )
}

/* -------------------------------------------------------------------------- */
/* checkStrictlyPositive                                                      */
/* -------------------------------------------------------------------------- */

/// `checkStrictlyPositive`: the verdict for every definition of a mutual
/// block.
///
/// Does *not* write to the signature.  Upstream also calls `setMutual`,
/// `setArgOccurrences` and `unguardedRecord` from here; this returns the
/// verdicts and lets the caller apply them.
///
/// # This is the convenience form; the driver does not use it
///
/// [`crate::rules::decl::check_positivity` ] is the real caller of this
/// module, and it inlines these three lines rather than calling this, because
/// it needs the [`OccGraph`] as well: the three signature writes upstream
/// makes here all read the graph, and `setArgOccurrences` in particular is
/// not optional (see the module header).  Keep the two in step — this is the
/// definition of `checkStrictlyPositive`'s *verdict*, and the driver must
/// not reach a different one.
pub fn check_strictly_positive(
    tc: &mut Tc<'_>,
    policy: PositivityPolicy,
    inf: Option<QNameId>,
    qs: &[QNameId],
) -> TCM<Vec<(QNameId, Positivity)>> {
    let plans = plan_block(tc, qs)?;
    let graph = run_plans(tc.st, policy, inf, &plans);
    Ok(qs
        .iter()
        .map(|&q| (q, decide_positivity(&graph, policy, q)))
        .collect())
}

/// `getDefArity` (`TypeChecking/Positivity.hs:220`).
///
/// ```haskell
/// getDefArity def = do
///   let go a n = (unEl <$> reduce a) >>= \case
///         Pi a b -> underAbsReduceM a b \b -> go b (n + 1)
///         _      -> pure n
///   n <- liftReduce (go (defType def) 0)
///   pure $! n - projectionArgs def
/// ```
///
/// # Why the `reduce` is load-bearing
///
/// A `telView`-style peel that does *not* reduce stops at the first `Pi` whose
/// codomain is a defined name, and therefore **undercounts the arity**.
/// Measured on `test/Fail/Issue7669Unify`:
///
/// ```agda
/// FUN : Set₁
/// FUN = Set → Set
/// ConstA : Unit → FUN
/// ```
///
/// `ConstA` has arity 2 — `agda` gives it `defArgOccurrences = [Mixed, Unused]`
/// and hence polarity `[Invariant, Nonvariant]` — but an unreducing peel sees
/// one `Pi` and stops, so the `Unused` second argument is never even asked
/// about.  A missing `Unused` is a missing `Nonvariant`, and a missing
/// `Nonvariant` is an argument that gets unified instead of skipped; see
/// [`crate::polarity`].
///
/// `projection_args` is upstream's `projectionArgs def`, subtracted by the
/// caller's own `droppedPars`-shaped bookkeeping.
pub fn def_arity(
    tc: &mut Tc<'_>,
    ty: crate::syntax_internal::Type,
    projection_args: u32,
) -> TCM<u32> {
    let mut t = ty;
    let mut n: u32 = 0;
    // `underAbsReduceM a b`: the codomain of an `Abs` is reduced *under* the
    // binder, so the context has to grow with it or a `Var` in it indexes past
    // the end of the one we have.
    let mut under = Telescope { entries: Vec::new() };
    loop {
        let red = tc.add_context_tele(&under, |tc| crate::reduce::reduce(tc, t.term))?;
        let Term::Pi(dom, cod) = tc.st.terms.term(red) else {
            break;
        };
        n = n.saturating_add(1);
        if cod.is_no_abs() {
            // `NoAbs`: the body already lives in the current context.
            t = cod.body;
        } else {
            under.extend(cod.name, dom);
            t = cod.body;
        }
    }
    Ok(n.saturating_sub(projection_args))
}

/// The argument occurrences upstream would write into
/// `Definition::arg_occurrences`.
///
/// `transitiveOccurrence g (ArgNode q i) (DefNode q)` for each argument, which
/// is `arity` closure queries and the reason the closure's cost matters.
#[must_use]
pub fn arg_occurrences(g: &OccGraph, q: QNameId, arity: u32) -> Vec<Occurrence> {
    (0..arity)
        .map(|i| g.transitive_occurrence(Node::ArgNode(q, i), Node::DefNode(q)))
        .collect()
}

/// `mergeOccs`: the user's explicit polarities win over the inferred ones,
/// except that `Mixed` means "not annotated" and defers to the analysis.
///
/// Upstream's comment is worth keeping: "Alas, this is hard to enforce given
/// that non-annotated variables are always annotated with Mixed polarity."
#[must_use]
pub fn merge_occurrences(inferred: &[Occurrence], given: &[Occurrence]) -> Vec<Occurrence> {
    let n = inferred.len().max(given.len());
    (0..n)
        .map(|i| match (inferred.get(i), given.get(i)) {
            (Some(&a), Some(&b)) => {
                if b == Occurrence::Mixed {
                    a
                } else {
                    b
                }
            }
            (Some(&a), None) => a,
            (None, Some(&b)) => b,
            (None, None) => unreachable!("i < max of the two lengths"),
        })
        .collect()
}

#[cfg(test)]
mod tests;
