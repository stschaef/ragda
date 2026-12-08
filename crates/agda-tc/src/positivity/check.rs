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
    /// `Function{}` under `--no-occurrence-analysis`: the clauses are not
    /// analysed, and each of the first `n_args` arguments is `Matched`.
    FunctionUnanalysed { n_args: u32 },
    /// `Datatype{dataClause = Just c}` / `Record{recClause = Just c}`: a data
    /// or record type created by a module application, analysed through its
    /// eta-expanded defining clause (issue #8696).
    Copy {
        pats: Vec<DeBruijnPattern>,
        body: Option<TermId>,
        /// `getDefArity` of the copy, for the un-expanded residue; see
        /// [`run_plans`].
        arity: u32,
    },
    /// `Datatype{}`.
    Datatype {
        /// `dataPars`.
        n_pars: u32,
        /// The length of the type's full telescope: parameters *and* indices.
        n_tel: u32,
        constructors: Vec<ConPlan>,
        /// `sizeIndex == 1`: the first index has type `Size` and is counted
        /// in `n_pars`.
        size_index: bool,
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
    /// A path constructor's boundary terms (`telViewPathBoundary`'s `bnd`),
    /// stated under the same `locals` binders as the target's indices.
    /// Empty for a point constructor.
    pub endpoints: Vec<TermId>,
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
        // `computeDefOccurrences q clauses = inConcreteOrAbstractMode q \def -> …`
        // (`Positivity/OccurrenceAnalysis.hs:682`): the reductions a plan does
        // see through exactly what `q`'s own body may see through.
        let plan = match tc.st.def_id(q) {
            Some(did) => crate::opacity::in_concrete_or_abstract_mode(tc, did, |tc| {
                plan_definition(tc, q, qs)
            })?,
            None => plan_definition(tc, q, qs)?,
        };
        out.push((q, plan));
    }
    Ok(out)
}

/// For each definition of the block, the [`crate::monad::base::RedEnv`]
/// `inConcreteOrAbstractMode` enters for it, for the analyser's
/// `getConstInfo`s.
#[must_use]
pub fn red_envs(
    tc: &Tc<'_>,
    qs: &[QNameId],
) -> FxHashMap<QNameId, crate::monad::base::RedEnv> {
    qs.iter()
        .filter_map(|&q| {
            let def = tc.st.def_id(q).and_then(|i| tc.st.definition(i))?;
            Some((q, crate::opacity::red_env_for_def(&tc.env, def)))
        })
        .collect()
}

fn plan_definition(tc: &mut Tc<'_>, q: QNameId, block: &[QNameId]) -> TCM<DefPlan> {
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
            //
            // The `instantiateFull` half matters: a clause body keeps the
            // metas elaboration inserted and then solved, e.g. the implicit
            // argument in `f ∘ g = λ x → f (g x)` against
            // `f : ∀ {x} (y : B x) → C y`.  A `MetaV` is analysed as
            // `MetaArg Mixed` over its whole spine, so left uninstantiated it
            // turned every argument of `_∘_` `Mixed` (`Succeed/Issue1544`).
            // `Succeed/Issue44`'s unused `where` parameters came out `Mixed` the
            // same way.
            //
            // A clause with a `DefP` pattern (a generated `hcomp`/`transpX`
            // clause) is passed through untouched: the analysis drops it
            // unread (`hasDefP ps`, `OccurrenceAnalysis.hs:580`, see
            // `Analyser::occurrences_in_clause`), and neither step can turn
            // its `DefP` into something else.  Upstream's `instantiateFull`
            // of it is a thunk nothing forces; here it was a full walk of a
            // body that can run to thousands of nodes.
            let mut inst: Vec<crate::syntax_internal::Clause> = Vec::with_capacity(f.clauses.len());
            for c in f.clauses.iter() {
                let mut c = c.clone();
                if crate::iapply_confluence::has_def_p(&c.named_pats) {
                    inst.push(c);
                    continue;
                }
                if let Some(b) = c.body {
                    c.body = Some(crate::meta_vars::instantiate_full::instantiate_full(tc, b)?);
                }
                if let Some(t) = c.ty.as_mut() {
                    t.thing = crate::meta_vars::instantiate_full::instantiate_full_type(tc, t.thing)?;
                }
                inst.push(c);
            }
            let clauses = inst
                .iter()
                .map(|c| {
                    let eta = if crate::iapply_confluence::has_def_p(&c.named_pats) {
                        None
                    } else {
                        eta_expand_clause(tc, c)
                    };
                    eta.unwrap_or_else(|| {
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
            // A record projection is registered without its defining clause
            // (`rules::record`, "The projection's defining clause is
            // deliberately not built").  Upstream's clause is
            // `p (c x₀ … xₙ) = xᵢ`, eta-expanded by `etaExpandClause` to
            // `p (c x₀ … xₙ) y₁ … yₘ = xᵢ y₁ … yₘ`: the record argument occurs
            // strictly positively, and every further argument is an argument
            // of the pattern variable `xᵢ`, i.e. `Mixed` (`agda -v
            // tc.pos.args:10` on a record with a binary field prints
            // `[++, *, *]`).  With no clause at all this analysis found no
            // occurrence of those arguments and reported them `Unused`, whose
            // polarity `Nonvariant` makes `compareElims` skip them: a function
            // `n × x` defined through a field `_∙_` then had `x` Nonvariant,
            // and `m × a ≡ m × b` was accepted by `refl` (a wrong accept;
            // stdlib's Algebra.Properties.Monoid.Mult).  So stand in the
            // clause `p r = r`: `r` occurs strictly positively, and the
            // un-matched positions after it get [`run_plans`]' `Mixed` edges,
            // which is exactly upstream's result.
            let clauses = if f.projection.is_some() && clauses.is_empty() && arity >= 1 {
                let name = agda_utils::intern("r");
                let pat = crate::syntax_internal::Pattern::VarP(
                    crate::syntax_internal::PatternInfoId(0),
                    crate::syntax_internal::DBPatVar { name, index: 0 },
                );
                let body = tc.st.terms.var(Tier::Scratch, 0, &[]);
                vec![(vec![pat], Some(body))]
            } else {
                clauses
            };
            // "Perform automated occurrence analysis for functions?"
            // (upstream a21561873c, `Positivity.hs` `computeOccurrences'`;
            // now `Positivity/OccurrenceAnalysis.hs:708-724`):
            //
            // ```haskell
            // performAnalysis <- optOccurrence <$> pragmaOptions
            // if performAnalysis then … else
            //   return $ case cs of
            //     []     -> __IMPOSSIBLE__
            //     cl : _ -> Concat
            //       [ OccursAs Matched (OccursHere (AnArg i []))
            //       | (i, _) <- zip [0..] (namedClausePats cl) ]
            // ```
            //
            // `cs` is the eta-expanded clause list.  Where the expansion was
            // not exact the count is topped up to `arity`, as [`run_plans`]
            // does for an analysed function: more `Mixed` positions, never
            // fewer.
            if !tc.st.pragma_options().occurrence_analysis {
                let first = clauses
                    .first()
                    .map_or(0, |(ps, _)| u32::try_from(ps.len()).unwrap_or(UNBOUNDED_ARITY));
                return Ok(DefPlan::FunctionUnanalysed {
                    n_args: first.max(arity),
                });
            }
            DefPlan::Function { clauses, arity }
        }

        // Issue #8696 (`Positivity/OccurrenceAnalysis.hs:726`):
        //
        // ```haskell
        // -- A data or record type created by a module application (a /copy/) is
        // -- defined by the pattern-less clause  @N.D = M.D args@.  As for function
        // -- clauses (see 'preprocessMutuals') we have to eta-expand it, otherwise
        // -- the analysis sees no occurrence of the parameters and indices of @N.D@
        // -- and wrongly concludes that they are all 'Unused'.
        // Datatype{dataClause = Just c} -> ret $ occurrences =<< lift (etaExpandCopyClause c)
        // Record{recClause = Just c} -> ret do
        //   occurrences =<< lift (etaExpandCopyClause c)
        // ```
        //
        // `etaExpandCopyClause c = snd <$> (etaExpandClause =<< instantiateFull c)`
        // (`:834`).  The reference `agda` 2.9.0 binary predates this fix and
        // accepts `test/Fail/Issue8696*.agda`, which prove `⊥`; this port
        // follows the fix (rejecting is the sound side of that disagreement).
        //
        // Where [`eta_expand_clause`] cannot expand exactly (its `tele_view`
        // does not reduce), [`run_plans`] gives every argument position past
        // the clause's patterns, up to the reducing [`def_arity`], a `Mixed`
        // edge: the same fallback, in the same direction, as for a `Function`.
        Defn::Datatype(ref d) if d.clause.is_some() => copy_plan(tc, ty, d.clause.as_ref())?,
        Defn::Record(ref r) if r.clause.is_some() => copy_plan(tc, ty, r.clause.as_ref())?,

        Defn::Datatype(d) => {
            // A higher inductive type is planned like any other: its path
            // constructors' boundaries are collected by [`plan_constructor`]
            // and analysed under `ConEndpoint` (`OccurrenceAnalysis.hs:783`).
            if d.transp.is_some() {
                return Ok(DefPlan::Gap(Incompleteness::Unported(
                    "transport constructor of an indexed cubical family",
                )));
            }
            let (tel_d, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
            let n_tel = u32::try_from(tel_d.entries.len()).unwrap_or(0);
            // "Andreas, 2017-04-26, issue #2554: count first index as
            // parameter if it has type Size" (`OccurrenceAnalysis.hs:737-748`):
            // `sizeIndex` is 1 then, the constructors are analysed past it,
            // and it gets one edge at the ambient occurrence instead of the
            // indices' `Mixed`.
            let size_index = d.n_ixs > 0
                && (d.n_pars as usize) < tel_d.entries.len()
                && {
                    let a = tc.st.terms.dom(tel_d.entries[d.n_pars as usize].dom).as_type();
                    crate::sized_types::is_size_type(tc, a).is_some()
                };
            let n_pars = d.n_pars + u32::from(size_index);

            let mut constructors = Vec::new();
            for &c in d.cons.iter() {
                match plan_constructor(tc, q, c, n_pars, size_index, block)? {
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
            // `rules::data_comp::define_transp_ix` builds `transpX-D` only
            // when every index is in `Type _` (its one other reader, the
            // transport, needs nothing else), so `DatatypeData::transp_ix`
            // is not upstream's `dataTranspIx` for every family and is not
            // read here; the occurrences are rebuilt from `D`'s type for
            // every indexed family instead.  Dropping them would drop edges,
            // which is the
            // **wrong-accept** direction.  It is not hypothetical; the witness
            // is `scripts/cubical-oracle.sh`'s `RejTranspIxPos` / `AccWithKPos`
            // pair, one file with the flag flipped, on which `agda` 2.9.0
            // itself answers `[NotStrictlyPositive]` and exit 0 respectively.
            if d.n_ixs > 0 && tc.st.pragma_options().cubical_compatible_option() {
                // With a size index, `np = np0 + sizeIndex` splits the
                // transport constructor's telescope as it splits every other
                // constructor's (`OccurrenceAnalysis.hs:744, 762-769`): the
                // size index's line goes with the parameters, so
                // `plan_transp_ix` is given the same `n_pars`, and a family
                // whose only index is the size has no index lines left.
                match plan_transp_ix(tc, q, n_pars, size_index, &tel_d, &d, block) {
                    Ok(plan) => constructors.push(plan),
                    Err(gap) => return Ok(DefPlan::Gap(gap)),
                }
            }

            DefPlan::Datatype {
                n_pars,
                n_tel,
                constructors,
                size_index,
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
            let mut fields = Telescope {
                entries: entries[n_pars as usize..].to_vec(),
            };
            // `occurrences =<< liftTCM (addContext tel0 (normalise tel1))`
            // -- "Andreas, 2017-01-01, issue #1899, treat like data types"
            // (`Positivity/OccurrenceAnalysis.hs:817`): the field types are
            // normalised under the parameters, as a constructor's argument
            // telescope is, so `field f : (B ^ 3) A` shows its `B`s
            // (`Succeed/Bush`).  As there, a failure to normalise is a gap.
            if let Err(why) = normalise_telescope(tc, &entries[..n_pars as usize], &mut fields, block) {
                return Ok(DefPlan::Gap(why));
            }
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

/// The [`DefPlan::Copy`] of a data or record type copy: `etaExpandCopyClause`
/// (`Positivity/OccurrenceAnalysis.hs:834`).
fn copy_plan(
    tc: &mut Tc<'_>,
    ty: crate::syntax_internal::Type,
    c: Option<&Clause>,
) -> TCM<DefPlan> {
    let Some(c) = c else {
        return Ok(DefPlan::Gap(Incompleteness::MissingDefinition("copy clause")));
    };
    let (pats, body) = eta_expand_clause(tc, c).unwrap_or_else(|| {
        (
            c.named_pats.iter().map(|p| p.thing.thing.clone()).collect(),
            c.body,
        )
    });
    let arity = def_arity(tc, ty, 0)?;
    Ok(DefPlan::Copy { pats, body, arity })
}

/* -------------------------------------------------------------------------- */
/* etaExpandClause                                                            */
/* -------------------------------------------------------------------------- */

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
/// *exactly* — no clause type, no `Pi` to expand at, or a body whose head
/// cannot be eliminated at all.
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
        pats.push(raise_pattern(tc, n, &p.thing.thing)?);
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
        tc.st.terms.view(raised),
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
/// `None` only if an index overflows `u32`.
///
/// A pattern nests as deep as the source writes it, which is user-sized, so
/// the recursion grows its stack on demand
/// (`agda_utils::stack::ensure_sufficient_stack`).  It used to stop at a
/// depth bound (512) and fall back to `Mixed` edges, which upstream does not
/// have and which could surface as `[NotStrictlyPositive]` where agda accepts.
fn raise_pattern(tc: &mut Tc<'_>, n: u32, p: &DeBruijnPattern) -> Option<DeBruijnPattern> {
    agda_utils::stack::ensure_sufficient_stack(|| raise_pattern_(tc, n, p))
}

fn raise_pattern_(tc: &mut Tc<'_>, n: u32, p: &DeBruijnPattern) -> Option<DeBruijnPattern> {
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
                a2.thing.thing = raise_pattern(tc, n, &a.thing.thing)?;
                out.push(a2);
            }
            Pattern::ConP(*c, ci.clone(), out.into_boxed_slice())
        }
        Pattern::DefP(i, d, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for a in ps.iter() {
                let mut a2 = a.clone();
                a2.thing.thing = raise_pattern(tc, n, &a.thing.thing)?;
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
    size_index: bool,
    block: &[QNameId],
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
    // `telViewPathBoundary` is `rules::lhs::tel_view_up_to_path_boundary`
    // with no bound: a path constructor's `PathP` layers become interval
    // binders, and `bnd` -- their endpoints, under the whole telescope -- is
    // analysed below under `ConEndpoint`.  A reduction that raises falls back
    // to the non-reducing, path-blind view, whose target then fails the head
    // check for a path constructor -- a refusal, not a guess.
    let (tel, target, bnd) = match tc.scoped(
        |e| e.allowed_reductions = crate::monad::base::AllowedReductions::ALL,
        |tc| crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, ty),
    ) {
        Ok(r) => r,
        Err(_) => {
            let (tel, t) = crate::telescope::tele_view(&mut tc.st.terms, ty);
            (tel, t, Vec::new())
        }
    };
    let endpoints: Vec<TermId> = bnd.iter().flat_map(|(_, x, y)| [*x, *y]).collect();
    // With a size index counted as a parameter, a constructor that binds no
    // size of its own (`zero : N {∞}`) has fewer entries than `np`:
    // `splitTelescopeAt np tel` then takes them all, and `paramsToDefArgs
    // tel0` covers only those.
    let n_split = if size_index {
        n_pars.min(u32::try_from(tel.entries.len()).unwrap_or(u32::MAX))
    } else {
        n_pars
    };
    if (n_split as usize) > tel.entries.len() {
        return Ok(Err(Incompleteness::MissingDefinition(
            "constructor telescope shorter than the datatype's parameters",
        )));
    }
    let (tel0, tel1) = tel.entries.split_at(n_split as usize);
    let parameters: Vec<DefArgInEnv> = params_to_def_args(n_split);

    // Upstream normalises the constructor's argument telescope before counting
    // (`test/succeed/Bush.agda` needs it).  Without normalisation an occurrence
    // can hide behind an unreduced `Def`, which is the unsound direction, so a
    // failure here is a gap rather than a shrug.
    let mut arguments = Telescope {
        entries: tel1.to_vec(),
    };
    match normalise_telescope(tc, tel0, &mut arguments, block) {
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
    let indices = match tc.st.terms.view(target_term) {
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

    // A constructor whose type was not checked against its data type's
    // parameters (it failed, and the declaration is being rolled back) can
    // have fewer binders than the data type has parameters.
    let Some(locals) = u32::try_from(tel.entries.len()).ok().and_then(|n| n.checked_sub(n_pars)) else {
        return Ok(Err(Incompleteness::NotNormalised(
            "constructor telescope shorter than the data type's parameters",
        )));
    };
    Ok(Ok(ConPlan {
        name: c,
        arguments,
        parameters,
        target_indices: indices,
        locals,
        endpoints,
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
/// The telescope is rebuilt from `D`'s own type rather than read off the
/// generated `transpX-D`, which exists only for families whose indices are
/// all in `Type _` (see the call site).  Three substitutions, each of which leaves the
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
    size_index: bool,
    tel_d: &Telescope,
    d: &crate::monad::state::DatatypeData,
    block: &[QNameId],
) -> Result<ConPlan, Incompleteness> {
    let n_tel = u32::try_from(tel_d.entries.len()).unwrap_or(0);
    let Some(n_ixs) = n_tel.checked_sub(n_pars) else {
        return Err(Incompleteness::MissingDefinition(
            "datatype telescope shorter than its own parameter count",
        ));
    };
    if n_ixs == 0 && !size_index {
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
    // Under all of the type's own indices: with a size index counted as a
    // parameter, that is one more than `n_ixs`.
    let rho = crate::substitute::raise_s(&mut tc.st.terms, n_tel - d.n_pars.min(n_tel));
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
    normalise_telescope(tc, &tel_d.entries[..n_pars as usize], &mut arguments, block)?;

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
        endpoints: Vec::new(),
    })
}

/// Normalise every domain of a telescope in place:
/// `addContext tel0 $ normalise tel1` (`Positivity/OccurrenceAnalysis.hs:780`).
///
/// Domain `i` is normalised under `tel0` and the domains before it, as the
/// `Telescope` instance of `normalise` does (`ExtendTel a b` normalises `b`
/// `underAbstraction`).  This used to normalise in the outer context; no
/// corpus case is known to depend on the difference, but a reduction that
/// consults the context would read past its end there.
///
/// A failure is a refusal ([`Incompleteness::NotNormalised`]).  The one
/// recurring cause was `mutual_checks` not dropping `UnconfirmedReductions`
/// around the positivity check, so `A = P B` (`Fail/Issue653`) unfolded
/// forever; see there.  `Succeed/Issue4122` still refuses here: its loop is
/// a `{-# TERMINATING #-}` function into `Prop`, which upstream does not
/// unfold (`unfoldDefinitionStep`'s `prp == Right True`, and `checkExpr`'s
/// `irrelevantIfProp`), and neither is ported.
///
/// # Only what the walk reads is normalised
///
/// Upstream's `normalise tel1` is lazy, and `occurrences` never forces an
/// argument it skips: an `Unused` argument of a definition outside the block
/// (`occurrencesInDefArg`, `OccurrenceAnalysis.hs:391`).  So those arguments
/// are left as they stand ([`crate::reduce::normalise_demanded`] with
/// [`walk_skips_arg`]): the identity type's endpoints in a record field such
/// as `first-axiom : εF N∘ Fη ＝ id-natural-transformation F` (TypeTopology's
/// `Categories.Adjoint`) are never normalised by agda, and normalising them
/// here ran out of memory.  The walk reads exactly the same terms as before.
fn normalise_telescope(
    tc: &mut Tc<'_>,
    tel0: &[crate::syntax_internal::TeleEntry],
    tel: &mut Telescope,
    block: &[QNameId],
) -> Result<(), Incompleteness> {
    let mut ctx = Telescope {
        entries: tel0.to_vec(),
    };
    let inf = crate::monad::builtin::get_builtin_name(
        tc,
        agda_syntax::builtin::BuiltinId::BuiltinInf,
    );
    let mut forced = |tc: &Tc<'_>, f: QNameId, i: usize| !walk_skips_arg(tc.st, block, inf, f, i);
    for entry in &mut tel.entries {
        let dom = *tc.st.terms.dom(entry.dom);
        let value = match tc.add_context_tele(&ctx, |tc| {
            crate::reduce::normalise_demanded(tc, dom.value, &mut forced)
        }) {
            Ok(v) => v,
            Err(e) => {
                if std::env::var_os("RAGDA_POSITIVITY_DEBUG").is_some() {
                    eprintln!("positivity: normalise_telescope: {e:?}");
                }
                return Err(Incompleteness::NotNormalised(
                    "constructor argument telescope",
                ))
            }
        };
        if value != dom.value {
            // The new domain is persistent only if every child is: a
            // normalised value can come back persistent under a domain whose
            // sort is still in the scratch tier (a record field `A : IUniv`
            // whose `fitsIn` warned and went on, `Fail/IUnivNotFibrant`).
            let persistent = |raw: u32| Tier::of(raw) == Tier::Persistent;
            let tier = if persistent(value.raw())
                && dom.sort.is_none_or(|s| persistent(s.raw()))
                && dom.tactic.is_none_or(|t| persistent(t.raw()))
            {
                Tier::Persistent
            } else {
                Tier::Scratch
            };
            let mut d = dom;
            d.value = value;
            entry.dom = tc.st.terms.alloc_dom(tier, d);
        }
        ctx.entries.push(entry.clone());
    }
    Ok(())
}

/// Whether [`run_plans`]' walk certainly skips argument `i` of `Def f` (a
/// spine without projections): `f` is outside the block and not `∞`, a plain
/// (neither `abstract` nor `opaque`) non-constructor, and its
/// `defArgOccurrences` say `Unused` there.  That is
/// [`crate::positivity::analysis::Analyser`]'s `def_external` skip, for the
/// definitions it reads the same way in every reducibility environment; for
/// everything else this answers "no", and the argument is normalised as
/// before.
fn walk_skips_arg(
    st: &TCState,
    block: &[QNameId],
    inf: Option<QNameId>,
    f: QNameId,
    i: usize,
) -> bool {
    if block.contains(&f) || inf == Some(f) {
        return false;
    }
    let Some(def) = st.def_id(f).and_then(|d| st.definition(d)) else {
        return false;
    };
    if matches!(def.the_def, Defn::Constructor(_))
        || crate::opacity::def_abstract(def) != crate::monad::state::IsAbstract::ConcreteDef
        || crate::opacity::def_opaque(def) != crate::monad::state::IsOpaque::TransparentDef
    {
        return false;
    }
    def.arg_occurrences.get(i) == Some(&Occurrence::Unused)
}

/* -------------------------------------------------------------------------- */
/* Pass 2: walking                                                            */
/* -------------------------------------------------------------------------- */

/// Force every deferred node the plans reach, so that [`run_plans`] can walk
/// them over `&TCState` (a no-op unless
/// `RAGDA_SUBST=lazy`).  Telescope domains are strict already.
pub fn force_plans(terms: &mut crate::syntax_internal::Terms, plans: &[(QNameId, DefPlan)]) {
    for (_, p) in plans {
        match p {
            DefPlan::Function { clauses, .. } => {
                for (_, b) in clauses {
                    if let Some(b) = b {
                        terms.force_deep(*b);
                    }
                }
            }
            DefPlan::Copy { body: Some(b), .. } => terms.force_deep(*b),
            DefPlan::Datatype { constructors, .. } => {
                for c in constructors {
                    for &t in c.target_indices.iter().chain(&c.endpoints) {
                        terms.force_deep(t);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Walk the plans, building the occurrence graph.
///
/// `buildOccurrenceGraph`, minus the reduction that [`plan_block`] already did.
#[must_use]
pub fn run_plans(
    st: &TCState,
    policy: PositivityPolicy,
    inf: Option<QNameId>,
    plans: &[(QNameId, DefPlan)],
    reds: FxHashMap<QNameId, crate::monad::base::RedEnv>,
) -> OccGraph {
    let qs: Vec<QNameId> = plans.iter().map(|(q, _)| *q).collect();
    let mut mutuals = preprocess_mutuals(st, &qs);
    // `preprocessMutuals`' arity is that of the *eta-expanded* clauses:
    //
    // ```haskell
    // cs <- mapM etaExpandClause =<< instantiateFull cs
    // let !arity = case cs of [] -> 0
    //                         (c,_):cs -> foldl' (\acc (arity, _) -> min acc arity) c cs
    // ```
    //
    // `preprocess_mutuals` only sees the un-expanded pattern counts, so `G =
    // M.Pair ⊤` had arity 0 and every use `G D` read `D` as `Mixed`.  The
    // planned clauses are the expanded ones (or the un-expanded ones where
    // [`eta_expand_clause`] gave up, whose count is then the smaller, refusing
    // one), so their minimum is upstream's number or below it.
    for (q, plan) in plans {
        if let DefPlan::Function { clauses, .. } = plan {
            let arity = clauses
                .iter()
                .map(|(ps, _)| u32::try_from(ps.len()).unwrap_or(UNBOUNDED_ARITY))
                .min()
                .unwrap_or(0);
            mutuals.insert(*q, arity);
        }
    }
    let mut a = Analyser::new(st, policy, mutuals, inf);
    a.set_red_envs(reds);

    for (q, plan) in plans {
        let q = *q;
        // Every definition's occurrences start under `InDefOf q`.
        let root = a.paths_mut().push(PathId::ROOT, Step::InDefOf(q));
        let def_occ = mutual_def_occ(st, q);

        match plan {
            DefPlan::Nothing => {}
            DefPlan::Gap(why) => a.note_gap(why.clone(), q),

            // `OccursAs Matched (OccursHere (AnArg i []))` for each matched
            // argument: an edge to the definition at `Matched`'s occurrence,
            // `Mixed`.  See [`plan_definition`].
            DefPlan::FunctionUnanalysed { n_args } => {
                let path = a.paths_mut().push(root, Step::Matched);
                for j in 0..*n_args {
                    a.add_plain_edge(
                        Node::ArgNode(q, j),
                        Node::DefNode(q),
                        Occurrence::Mixed,
                        path,
                    );
                }
            }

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

            // `occurrences =<< lift (etaExpandCopyClause c)`, directly under
            // `InDefOf q` (no `InClause`), plus the un-expanded residue's
            // `Mixed` edges exactly as for a `Function` above.
            DefPlan::Copy { pats, body, arity } => {
                a.occurrences_in_clause(q, Node::DefNode(q), root, def_occ, pats, *body);
                let matched = u32::try_from(pats.len()).unwrap_or(u32::MAX);
                for j in matched..*arity {
                    a.add_plain_edge(
                        Node::ArgNode(q, j),
                        Node::DefNode(q),
                        Occurrence::Mixed,
                        root,
                    );
                }
            }

            DefPlan::Datatype {
                n_pars,
                n_tel,
                constructors,
                size_index,
            } => {
                // "add edge for size index, if it exists": `addEdge noRange
                // (ArgNode q np0)` at the ambient occurrence.
                if *size_index {
                    a.add_plain_edge(Node::ArgNode(q, *n_pars - 1), Node::DefNode(q), def_occ, root);
                }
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

                    // ```haskell
                    // local (\env -> env {locals = size tel - np}) do
                    //   -- edges in path boundary
                    //   underPath (`ConEndpoint` c) $ occurrences bnd
                    // ```
                    //
                    // (`OccurrenceAnalysis.hs:782`).  `underPath` extends the
                    // path and keeps the ambient occurrence, so the endpoints
                    // are analysed at `def_occ`, under the constructor's own
                    // binders.
                    if !con.endpoints.is_empty() {
                        let ep_path = a.paths_mut().push(root, Step::ConEndpoint(con.name));
                        for &t in &con.endpoints {
                            a.occurrences_in_term(
                                Start {
                                    top_def: q,
                                    target: Node::DefNode(q),
                                    arg_env: con.parameters.clone(),
                                    path: ep_path,
                                    occ: def_occ,
                                    locals: con.locals,
                                },
                                t,
                            );
                        }
                    }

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
    force_plans(&mut tc.st.terms, &plans);
    let graph = run_plans(tc.st, policy, inf, &plans, red_envs(tc, qs));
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
        let Term::Pi(dom, cod) = tc.st.terms.view(red) else {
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
