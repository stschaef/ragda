//! `Agda.TypeChecking.InstanceArguments`: instance search.
//!
//! The entry point is [`find_instance`], reached from
//! `constraints::solve_constraint`'s `FindInstance` arm.  The constraint
//! itself is filed by [`crate::meta_vars::new_instance_meta`], which is
//! upstream's `newInstanceMetaCtx`: an instance meta is created with
//! `MetaKind::Instance` and an **awake** `FindInstance` constraint on
//! `alwaysUnblock`, so the next `solveAwakeConstraints` runs the search.
//!
//! # The shape of the search
//!
//! ```text
//! findInstance m            -- InstanceArguments.hs:385
//!   getMetaTypeInContext m
//!   insidePi                -- peel the goal's Pis, extending the context
//!   initialInstanceCandidates   -- :76  context variables ++ signature instances
//!   checkCandidates         -- :901  try each one …
//!     filterResettingState  -- :529  … rolling the state back between them
//!   exactly one survivor -> equalTerm t (MetaV m ctxArgs) v
//!   none                 -> InstanceNoCandidate
//!   more than one        -> re-park on neverUnblock
//! ```
//!
//! # Fail-closed, and the one way "fewer candidates" is *not* safe
//!
//! Everything below is **fail-closed**: where this module is less complete
//! than upstream it produces *fewer* candidates or *no* answer, never a
//! different one.  That is the only direction that is safe, because instance
//! search resolving to the wrong candidate is a wrong accept — the solution
//! term ends up in the program and nothing downstream re-checks which
//! instance it came from.
//!
//! But "fewer candidates" is only safe when it makes a search *fail*.  A goal
//! upstream calls **ambiguous** — two applicable candidates, reported, no
//! solution — is one this port will happily *resolve* if it never saw the
//! second candidate.  That is a wrong accept with no symptom, and it is not
//! hypothetical: `test/Fail/Issue1913.agda` (a `private` instance, which
//! `candidate`'s `isNameInScope` filter would have excluded) and
//! `test/Fail/Issue7486.agda`/`Issue7486b.agda` (an instance whose head type
//! *reduces*, which upstream's discrimination tree offers at every goal) both
//! reached **exit 0** the first time instance search was switched on here.
//! Both are refused outright now — see [`add_typed_instance`] — because a
//! table that cannot represent a candidate must not pretend the candidate does
//! not exist.
//!
//! The sharper statement, which `test/Fail/Issue8215` forced and which
//! generalises past instances: **a lost alternative is not automatically a
//! stricter checker.**  It is stricter only when the alternative would have
//! been *chosen*.  When it would have *blocked* the choice — an ambiguity, or
//! a candidate that stalls — losing it converts a refusal into a decision,
//! and the decision is silent.  "Dropping something can only make us
//! stricter" is the assumption this project has now been wrong about twice in
//! this module alone.
//!
//! The registration sites this port does *not* have are therefore listed
//! rather than waved at.  Upstream calls `addTypedInstance` from four places;
//! [`crate::rules::decl::check_axiom`] is the one that is ported.  Missing:
//!
//! * `Rules/Record.hs:635` — an `instance` **field** makes its projection a
//!   global instance.  ~~`scripts/instance-oracle.sh`'s `AccFieldInstance`
//!   pins what `agda` 2.9.0 actually does with one of these against a
//!   competing plain instance: it resolves, and to the plain one, which is
//!   what this port does too.~~  `AccFieldInstance` pins one *shape* of that
//!   question and it is the benign one — a field written `{{fld}} : Cls Bool`,
//!   i.e. instance-*hidden* rather than carrying the `instance` keyword.
//!   Measured, `agda` 2.9.0 accepts `test/Fail/Issue8215` rewritten with
//!   `{{a}} : A X` in place of `instance a : A X`, so the two forms do not
//!   behave alike and the hiding form is not the one that stalls.
//!   `test/Fail/Issue8215` itself is the other
//!   shape, and it is the `instance` **keyword** form: the field's own
//!   instance argument cannot be solved, so upstream's candidate **stalls**,
//!   a stalled candidate stops `checkCandidates` committing, and the golden
//!   is `[UnsolvedConstraints]` naming both candidates and "(stuck)".
//!   Without the field in the table the plain instance is *unique* and the
//!   file is accepted — measured at exit 0 here the moment `open R {{…}}`
//!   became checkable.  So the gap is not a false reject waiting to be fixed;
//!   it was a live wrong accept, and
//!   `rules::record::check_record_projections` now **refuses** a field
//!   carrying the `instance` keyword (`DefInfo::is_instance`, the flag that
//!   survives to `A.Field`).  `AccFieldInstance` still passes, because the
//!   `{{…}}` hiding form is a different flag and is not refused;
//!   `scripts/recmod-instance-oracle.sh`'s `AccSuperclassField` is the row
//!   that reads OVER-REJECT and turns green when the registration lands.
//! * ~~`Rules/Record.hs:285` and `Rules/Data.hs:356` — an `instance` record or
//!   data **constructor**.~~  Both register now (`rules::record`,
//!   `rules::data::check_constructor_go`).  The data half was missing until
//!   2026-10-29, and it was not only a false reject
//!   (`ConstructorsInstance`): a missing constructor candidate can leave a
//!   competing instance unique where upstream reports ambiguity.
//! * `Rules/Def.hs:219` — `readdTypedInstance` from `checkAlias`, which
//!   narrows the table entry of an `instance f = e` written with no type
//!   signature.  Such a declaration has no head type when `check_axiom` sees
//!   it, so [`add_typed_instance`] refuses it rather than filing it under the
//!   wrong class.
//!
//! And three places where the *search* is narrower than upstream's:
//!
//! * **`dropSameCandidates` does not first `reduce` the leading solution in
//!   its own candidate's state.**  It compares with `pureBlockOrEqualTerm`
//!   (as upstream), but the state the winner's check left behind has been
//!   rolled back, so `localTCState (putTC st >> reduce v)` has no state to
//!   put.  A solution that only loses its fresh metas by that reduction is
//!   therefore kept apart, which reports ambiguity where upstream might have
//!   deduplicated.  Reporting is the safe direction.
//!
//! * **Candidates whose solution mentions a meta created during the attempt
//!   are never deduplicated** — upstream's `freshMetas v` guard, kept
//!   verbatim, and here it is doubly necessary: a rolled-back attempt
//!   *releases* its meta ids, so the next candidate's attempt allocates the
//!   same ones and a term mentioning them means something different.
//!
//! * ~~`instanceFields` and `let`-bound instances are not ported.~~  Both are
//!   ported now ([`instance_fields`], [`let_candidates`]), and the comment
//!   that stood here — "both only *add* candidates, so omitting them turns a
//!   success into an `InstanceNoCandidate`" — was wrong in exactly the way
//!   the paragraph above warns about: each omission was a live wrong accept
//!   (`RejLetAmbig`, `RejFieldAmbig`, `RejSelfFieldAmbig` in
//!   `scripts/instance-oracle.sh`).  So was the missing `isNameInScope`
//!   filter in [`candidate`] (`RejOutOfScope`) and the missing
//!   non-backtracking rule ([`can_drop_recursive_instance`],
//!   `RejNoBacktrack`).
//!
//! # Deviation from the Haskell original
//!
//! * **The discrimination tree is not merged.**  Upstream 2.9.0 indexes the
//!   signature's instances by the shape of their head
//!   (`TypeChecking/DiscrimTree.hs`) and `getScopeDefs` queries it.  Here
//!   the class's instances are kept in `sigInstances` (a map from the class
//!   name to the instances declared at it, which
//!   [`crate::monad::state::TCState::add_instance`] maintains and journals),
//!   each with its own path, and [`scope_defs`] looks the goal up against
//!   each path ([`crate::discrim_tree`] explains why the union of those
//!   answers is `lookupDT`'s).  Only the instances the lookup returns are
//!   candidates, as upstream: offering every instance of the class instead
//!   checked 8-16x upstream's candidates on 1lab.
//!
//!   The lookup's *blocker* is ported too
//!   ([`crate::discrim_tree`], [`should_block_overlap`]): under
//!   `--experimental-lazy-instances` a goal whose lookup is blocked on metas
//!   with more than one candidate waits for them.  Tried early instead, the
//!   goal stores the candidates that survived the overlap rules, and one an
//!   `OVERLAPPING` instance discarded is gone when the meta is solved to a
//!   type only it fits (1lab's `hlevel 2` against `H-Level-projection`;
//!   `scripts/lazy-instances-oracle.sh`'s `AccLazyOverlap`).
//!
//! * **`filterResettingState` re-runs the winner instead of restoring its
//!   state.**  Upstream saves a whole `TCState` per candidate
//!   (`localTCStateSaving`) and `putTCPreservingStats`es the winner's back.
//!   This port's state is a journal with undo records, so "the state after
//!   candidate *i*" is not a value that can be held across candidate *i+1*.
//!   Instead every candidate is checked under
//!   [`crate::monad::state::TCState::undo_mark`] and rolled back
//!   unconditionally, and the unique survivor is then checked **again**,
//!   committed.  Equivalent because the check is deterministic and starts
//!   from the same state both times.  The one state that *can* be kept is
//!   the last candidate's: when it is the only `Yes`, its state is still in
//!   place once the others are known to have failed, and it is committed
//!   instead of re-run.  That covers the common case of one candidate (the
//!   re-run doubled every nested search, compounding with depth); a winner
//!   followed by failing candidates is still re-run.
//!
//! * **The refined candidate list is carried only when the goal is not a
//!   `Pi`.**  Upstream re-files `FindInstance r m (Just cands)` so a woken
//!   search resumes from the candidates that survived the last round, reduced
//!   by `addConstraint`.  This port does the same, except when [`inside_pi`]
//!   peeled binders off the goal: its candidates then live in a context the
//!   constraint is not filed in, and the search parks without a list and
//!   recomputes it (see [`find_instance_`]).

use crate::monad::base::{impossible, pattern_violation, TCErr, Tc, TypeError, TCM};
use crate::monad::context::CxEntry;
use crate::monad::state::{Constraint, DefId, Defn};
use crate::syntax_internal::{
    AbsKind, Blocker, Elim, QNameId, Telescope, Term, TermId, Tier, Type,
};
use agda_syntax::abstract_syntax::name::QName;
use agda_syntax::common::{self, Hiding, MetaId, OverlapMode, Overlappable};

/// `maxInstanceSearchDepth = optInstanceSearchDepth <$> pragmaOptions`
/// (`Monad/Options.hs:474-475`), default 500, set by
/// `--instance-search-depth=N`.
///
/// Instance recursion goes through `Tc::trace_call` at every level, which
/// grows the stack on demand, so a deep search costs memory, never a stack
/// overflow.
fn max_instance_search_depth(tc: &Tc<'_>) -> u32 {
    tc.st.pragma_options().instance_search_depth
}

/// How many bytes of scratch one instance search may allocate before it is
/// declared a runaway.
///
/// [`max_instance_search_depth`] bounds the search's *depth*, and that was
/// taken to bound its memory as well.  It does not.  Every level allocates
/// into the scratch term tier — `implicit_args` inserts a meta per
/// non-visible domain, `leq_type` reduces both sides, `apply_elims` builds the
/// candidate term — and none of it is reclaimed until the enclosing problem
/// ends.  Measured on `test/Succeed/ImproveInertRHS.agda`, which exhausts the
/// depth budget: the scratch tier grows from 789 nodes at depth 0 to
/// **3 525 792** at depth 500, a little over 7 000 nodes per level, and the
/// process peaks at **300 MiB** against `agda`'s 119 MiB
/// for the same file.  A five-hundred-level depth budget is therefore a
/// *280 MiB* memory budget, and nobody chose it.
///
/// "Bound the peak, not just the total" and "fail gracefully rather than
/// being OOM-killed" both ask for the budget to be on
/// the resource that actually runs out, so here it is, in bytes.  This is the
/// same construction `reduce::LiveHeapGuard` is, one layer up.
///
/// # Why the depth is not lowered instead
///
/// 500 is upstream's `optInstanceSearchDepth` default
/// (`Interaction/Options/Base.hs`), and lowering it changes *what is
/// accepted*: a legitimate search 60 levels deep would start failing.  A byte
/// budget set above anything a real search needs cannot do that.
///
/// # Why the error is a refusal
///
/// This budget is the port's, not upstream's, so passing it is not a verdict
/// agda would give: it is `NotImplemented` (exit 86).  It used to be reported
/// as `InstanceSearchDepthExhausted` (exit 42), and at 16 MiB it fired at
/// depth 1 on 1lab `Realisability.Base`, which agda accepts: a wrong reject
/// dressed as upstream's error.  The depth budget, which *is* upstream's,
/// still answers `InstanceSearchDepthExhausted`.
///
/// # A stand-in
///
/// Upstream has no such budget; this one stands in for the scratch tier
/// not being reclaimed between candidates (and between levels) of one
/// search, and goes away when it is.  The memory gap it papers over is
/// recorded for the perf work: 1lab `Realisability.Base` peaks at 1.08 GB
/// here against agda's 506 MB.
///
/// # Choosing the number
///
/// 256 MiB.  The first value, 16 MiB, rested on a full corpus sweep that was
/// byte-identical with the budget and without it; 1lab `Realisability.Base`
/// (one search, many candidates, scratch not reclaimed between them) needs
/// more, and checks at 256 MiB with a 1.08 GB peak (agda: 506 MB).
/// `test/Succeed/ImproveInertRHS` reaches the depth budget first at the
/// measured ~7 000 nodes per level.
///
/// # A note on the mark
///
/// `scratch_bytes_since` is measured from the watermark the *outermost*
/// `check_depth` took (`ColdEnv::instance_scratch_start`).  If something
/// inside the search truncates the scratch tier below that watermark the
/// difference saturates at zero, so the estimate can only be low — it can
/// under-report, never over-report, and under-reporting only means the depth
/// budget is reached first.
///
/// # Since 2026-11-26: the process's own limit
///
/// The fixed 256 MiB is gone (user decision): the search's scratch is judged
/// against the process's memory limit ([`crate::mem_guard`]), and with no
/// limit there is no guard, as in `agda`.
const _MAX_INSTANCE_SEARCH_BYTES_HISTORY: () = ();

/* -------------------------------------------------------------------------- */
/* getOutputTypeName                                                          */
/* -------------------------------------------------------------------------- */

/// `OutputTypeName` (`InstanceArguments.hs:1093`).
#[derive(Clone, Debug)]
pub enum OutputTypeName {
    /// `OutputTypeName QName`: the head is a defined name, which is the class.
    Name(QNameId),
    /// `OutputTypeVar`: the head is a variable.
    Var,
    /// `OutputTypeVisiblePi`: there is a *visible* argument left, so the type
    /// is not a legal instance head.
    VisiblePi,
    /// `OutputTypeNameNotYetKnown`: blocked; ask again when the blocker fires.
    NotYetKnown(Blocker),
    /// `NoOutputTypeName`: a sort, which is never a class.
    None_,
}

/// `telViewUpTo' (-1) notVisible`, with the `reduce` upstream does at each
/// step.
///
/// [`crate::telescope::tele_view_up_to`] is the *syntactic* view — it does not
/// reduce and it has no predicate — so it cannot be reused here: an instance
/// goal is very often a `Def` that unfolds to a `Pi`.
fn tele_view_up_to_not_visible(tc: &mut Tc<'_>, t: Type) -> TCM<(Telescope, Type)> {
    tele_view_reducing(tc, t, true)
}

/// `telViewUpTo' (-1) p`, reducing at each step: with `stop_at_visible` it is
/// `p = notVisible`, without it `telView`.
fn tele_view_reducing(
    tc: &mut Tc<'_>,
    mut t: Type,
    stop_at_visible: bool,
) -> TCM<(Telescope, Type)> {
    let mut tel = Telescope::empty();
    loop {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok((tel, Type { sort: t.sort, term: head }));
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if stop_at_visible && common::visible(&h) {
            return Ok((tel, Type { sort: t.sort, term: head }));
        }
        tel.extend(cod.name, dom);
        t = match cod.kind {
            AbsKind::Abs => cod.body,
            AbsKind::NoAbs => {
                let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                crate::substitute::apply_subst_type(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    rho,
                    cod.body,
                )
            }
        };
    }
}

/// `getOutputTypeName` (`InstanceArguments.hs:1102`).
///
/// Upstream wraps the whole thing in `ignoreAbstractMode` (issue #6941) so
/// that an `abstract` instance still gets a head; so does this.
pub fn get_output_type_name(
    tc: &mut Tc<'_>,
    t: Type,
) -> TCM<(Telescope, OutputTypeName)> {
    crate::opacity::ignore_abstract_mode(tc, |tc| get_output_type_name_(tc, t))
}

fn get_output_type_name_(
    tc: &mut Tc<'_>,
    t: Type,
) -> TCM<(Telescope, OutputTypeName)> {
    let (tel, t2) = tele_view_up_to_not_visible(tc, t)?;
    let b = crate::reduce::whnf(tc, t2.term)?;
    let blocker = b.blocker();
    let v = b.ignore();
    if !blocker.is_never() && !blocker.is_always() {
        return Ok((tel, OutputTypeName::NotYetKnown(blocker)));
    }
    let out = match tc.st.terms.view(v) {
        Term::Def(n, _) => OutputTypeName::Name(n),
        Term::Sort(_) => OutputTypeName::None_,
        Term::Var(..) => OutputTypeName::Var,
        Term::Pi(..) => OutputTypeName::VisiblePi,
        // Upstream marks every other constructor `__IMPOSSIBLE__`.  A
        // `MetaV` that `whnf` did not report as blocked is the one shape that
        // can get here in this port without being a port bug, and it is
        // exactly "not yet known".
        Term::MetaV(m, _) => OutputTypeName::NotYetKnown(Blocker::UnblockOnMeta(m)),
        _ => return impossible(),
    };
    Ok((tel, out))
}

/* -------------------------------------------------------------------------- */
/* addTypedInstance                                                           */
/* -------------------------------------------------------------------------- */

/// `addTypedInstance` (`InstanceArguments.hs:1126`): register `q`, whose type
/// is `t`, as an instance of whatever class `t`'s head names.
///
/// Returns `Ok(true)` if the instance went into the table.  The three
/// ill-formed cases (`NoOutputTypeName`, `OutputTypeVar`,
/// `OutputTypeVisiblePi`) are upstream *warnings* and the instance is simply
/// not added, which is reproduced here.  `WrongInstanceDeclaration` is
/// emitted at `range` (upstream's `setCurrentRange x` in `checkAxiom`,
/// `Rules/Decl.hs:733`), and so is `InstanceWithExplicitArg`
/// (`crate::warning_pretty::instance_with_explicit_arg`).
///
/// `OutputTypeNameNotYetKnown` is upstream's `ResolveInstanceHead` constraint
/// — the instance is remembered as *pending* and re-added when the head type
/// becomes known.  That machinery is not ported, and dropping the instance
/// instead is **not** safe in the one direction that matters: a goal upstream
/// calls ambiguous could resolve here because the second candidate never made
/// it into the table.  So it refuses.
///
/// # Errors
///
/// Only what the head computation raises.  `OutputTypeNameNotYetKnown` is
/// ported now: see [`add_typed_instance_`].
pub fn add_typed_instance(
    tc: &mut Tc<'_>,
    q: QNameId,
    d: DefId,
    t: Type,
    access: &agda_syntax::common::Access,
    range: crate::monad::base::RangeId,
) -> TCM<bool> {
    // `addTypedInstance = addTypedInstance' True False Nothing`.
    add_typed_instance_(tc, true, false, q, d, t, access, range)
}

/// `readdTypedInstance = addTypedInstance' True True Nothing`
/// (`InstanceArguments.hs:1141`): as [`add_typed_instance`], but first take
/// `q` out of the table, so that the narrowed head replaces the old entry
/// rather than sitting beside it.  Called by `checkAlias`
/// (`Rules/Def.hs:219`).
pub fn readd_typed_instance(
    tc: &mut Tc<'_>,
    q: QNameId,
    d: DefId,
    t: Type,
    range: crate::monad::base::RangeId,
) -> TCM<bool> {
    add_typed_instance_(tc, true, true, q, d, t, &agda_syntax::common::Access::PublicAccess, range)
}

/// `resolveInstanceHead kwr q` (`InstanceArguments.hs:1214`), the solver of
/// [`Constraint::ResolveInstanceHead`]:
///
/// ```haskell
/// resolveInstanceHead kwr q = do
///   clearUnknownInstance q
///   -- Andreas, 2022-12-04, issue #6380:
///   -- Do not warn about unusable instances here.
///   addTypedInstance' False True Nothing kwr q =<< typeOfConst q
/// ```
pub fn resolve_instance_head(
    tc: &mut Tc<'_>,
    q: QNameId,
    range: crate::monad::base::RangeId,
) -> TCM<()> {
    tc.st.clear_pending_instance(q);
    let Some(d) = tc.st.def_id(q) else {
        return impossible();
    };
    // `typeOfConst q`: the definition's type at the current module's
    // parameters, as `candidate` reads it (`freeVarsToApply`).
    let Some(ty) = tc.st.definition(d).map(|def| def.ty.get()) else {
        return impossible();
    };
    let qname: QName = tc.st.terms.qname(q).clone();
    let args = crate::rules::decl::free_vars_to_apply(tc, &qname)?;
    let arg_terms: Vec<TermId> = args
        .iter()
        .map(|e| match e {
            Elim::Apply(_, t) => *t,
            _ => unreachable!("module parameters are always Apply elims"),
        })
        .collect();
    let Some(ty) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ty, &arg_terms)
    else {
        return impossible();
    };
    add_typed_instance_(
        tc,
        false,
        true,
        q,
        d,
        ty,
        &agda_syntax::common::Access::PublicAccess,
        range,
    )?;
    Ok(())
}

/// `getInstanceDefs` (`InstanceArguments.hs:1225`):
///
/// ```haskell
/// getInstanceDefs = do
///   (table, pending) <- getAllInstanceDefs
///   unless (null pending) $ do
///     patternViolation alwaysUnblock  -- TODO: more refined unblocking
///   return table
/// ```
///
/// Only the guard: the table itself is read by [`scope_defs`].  Not an
/// optimisation — an instance whose class is not known yet is missing from
/// the table, and searching without it can resolve a goal upstream would
/// call ambiguous.
fn check_no_pending_instances(tc: &mut Tc<'_>) -> TCM<()> {
    if tc.st.pending_instances().is_empty() {
        Ok(())
    } else {
        pattern_violation(Blocker::always())
    }
}

/// `addTypedInstance' w readd Nothing kwr inst t`
/// (`InstanceArguments.hs:1152`).
#[allow(clippy::too_many_arguments)]
fn add_typed_instance_(
    tc: &mut Tc<'_>,
    w: bool,
    readd: bool,
    q: QNameId,
    d: DefId,
    t: Type,
    access: &agda_syntax::common::Access,
    range: crate::monad::base::RangeId,
) -> TCM<bool> {
    // `InstanceArguments.hs:1210-1211`:
    //
    //     NoOutputTypeName    -> when w $ warning $ WrongInstanceDeclaration kwr
    //     OutputTypeVar       -> when w $ warning $ WrongInstanceDeclaration kwr
    //
    // Decided *before* the private-instance refusal below: an instance that
    // never enters the table cannot be a candidate anywhere, so whether it is
    // private does not matter, and upstream warns about it either way.
    // `w` is `False` only for `resolveInstanceHead` (issue #6380: do not
    // warn about unusable instances there).
    let (_, otn) = get_output_type_name(tc, t)?;
    match otn {
        OutputTypeName::None_ | OutputTypeName::Var => {
            if w {
                // `Pretty/Warning.hs:304-306`, word for word.
                tc.st.warn(crate::monad::state::TCWarning {
                    deferred: false,
                    terms: crate::monad::state::PrintedTerms::No,
                    context: None,
                    name: "WrongInstanceDeclaration",
                    range,
                    message: "Instances should be of type {Γ} → C, where C evaluates to a \
                              postulated name or the name of a data or record type, so \
                              `instance' is ignored here."
                        .into(),
                });
            }
            return Ok(false);
        }
        // `OutputTypeVisiblePi -> when w $ warning $ InstanceWithExplicitArg kwr inst`
        // (`InstanceArguments.hs:1212`).
        OutputTypeName::VisiblePi => {
            if w {
                crate::warning_pretty::instance_with_explicit_arg(tc, q, range);
            }
            return Ok(false);
        }
        OutputTypeName::Name(_) | OutputTypeName::NotYetKnown(_) => {}
    }
    // ~~A private instance is refused.~~  It was, while `candidate` had no
    // scope to ask: `test/Fail/Issue1913`, a `private instance` used from
    // outside its module, reached exit 0 without the refusal.  `candidate`
    // now runs upstream's `isNameInScope` filter against the scope installed
    // by `setScope` ([`crate::monad::state::TCState::scope_in_scope`]), which
    // is exactly what makes a private instance a candidate inside its module
    // and nowhere else — so, like upstream's `addTypedInstance`, this
    // registers it whatever its access.  `scripts/instance-oracle.sh`'s
    // `RejPrivate` (used from outside), `AccPrivateInside`, `AccWhereInstance`
    // and `RejWhereInstanceOutside` pin both sides.
    let _ = access;
    match otn {
        OutputTypeName::Name(n) => {
            // A **reducible** head is not a class.
            //
            // `i : {d : D} → F d` with `F con = A` looks like an instance of
            // class `F`, and `sigInstances` would file it there. Upstream's
            // discrimination tree does not: it records that the head is
            // reducible, and `lookupDT` then offers `i` as a candidate for
            // *any* goal, because the conversion checker can invert `F` (it
            // has a proper match and returns a rigid thing) at the use site.
            // `test/Fail/Issue7486.agda` and `Issue7486b.agda` are that case,
            // and `agda` 2.9.0 rejects both with `[UnsolvedConstraints]`:
            // `a : A` and `i : {d : D} → F d` are *both* candidates for `A`
            // and the goal is ambiguous.
            //
            // Filing `i` under `F` makes it invisible at goal `A`, so this
            // port saw one candidate where upstream sees two and both files
            // reached **exit 0**. Reproducing the tree's answer needs
            // injectivity inversion driving candidate *selection*, which is a
            // pass of its own; refusing the declaration is the fail-closed
            // stand-in, and it is the honest one — the instance table this
            // module has cannot represent what upstream records.
            //
            // Now ported for the case that tree answers with: an instance
            // whose path starts with `FlexK` (`splitTermKey`'s last arm for a
            // `Def` that is not `ReallyNotBlocked`, `DiscrimTree.hs:118-197`)
            // is filed under its head as before, and [`scope_defs`] offers it
            // for every goal, as `lookupDT` does.  Any other reducible head
            // (no definition, or a path that is not `FlexK`) is still refused.
            if head_is_reducible(tc, n) && !flex_instance_head(tc, n, t)? {
                return Err(TCErr::NotImplemented(
                    "an instance whose head type reduces (InstanceArguments.hs \
                     getScopeDefs; upstream's DiscrimTree makes such an \
                     instance a candidate for every goal and this port's \
                     sigInstances cannot)",
                ));
            }
            debug_assert_eq!(
                tc.st.definition(d).map(|def| def.name),
                Some(q),
                "add_typed_instance: the DefId and the QName must name the \
                 same definition"
            );
            // `tree' | readd = deleteFromDT (Set.singleton inst) tree`: the
            // narrowed key replaces the old one rather than sitting beside it
            // (a second entry would be a duplicate candidate).
            //
            // Upstream's tree holds `QName`s.  This table holds `DefId`s, and
            // `checkAlias` gives `instance _ = e` a second `DefId` for the
            // one name, so the old entry is found by name: removing `d` alone
            // left the signature's entry beside the alias's, and the search
            // saw the instance twice (Fail/Issue4924: two failed candidates
            // are `InstanceNoCandidate`, one is its own error).
            if readd {
                tc.st.remove_instance_named(q);
                tc.st.remove_instance(d);
            }
            tc.st.add_instance(n, d);
            // `modifyGlobalDefinition x $ \ d -> d { defInstance = Just
            // (InstanceInfo n DefaultOverlap) }`.  This was missing, and
            // `copyDef`'s "the copy of an instance is an instance" read
            // `defInstance` and found nothing: a module application's copies
            // were never candidates.  With the `isNameInScope` filter that is
            // a lost candidate whenever only the copy is in scope
            // (`test/Succeed/Issue7250`).
            tc.st.patch_defn(d, crate::monad::state::DefnPatch::DefInstance(Some(n)));
            // `tree' <- insertDT (length tele) hdt inst $! tree'`
            // (`InstanceArguments.hs:1180`): the instance's path in the
            // discrimination tree, kept with the definition
            // ([`crate::discrim_tree`]).
            let path = crate::discrim_tree::instance_path(tc, t)?;
            tc.st.patch_defn(
                d,
                crate::monad::state::DefnPatch::DefInstanceKey(Some(path.into())),
            );
            Ok(true)
        }
        // ```haskell
        // OutputTypeNameNotYetKnown b -> do
        //   addUnknownInstance inst
        //   addConstraint b $ ResolveInstanceHead kwr inst
        // ```
        // (`InstanceArguments.hs:1206-1208`).  While `q` is pending, every
        // instance search postpones ([`check_no_pending_instances`]).
        OutputTypeName::NotYetKnown(b) => {
            tc.st.add_pending_instance(q);
            crate::constraints::add_constraint(
                tc,
                b,
                Constraint::ResolveInstanceHead { q, range },
            )?;
            Ok(false)
        }
        // Answered, and returned from, before the private-instance refusal.
        OutputTypeName::None_ | OutputTypeName::Var | OutputTypeName::VisiblePi => impossible(),
    }
}

/// Is an instance of type `t`, whose head `n` reduces, one the discrimination
/// tree files under `FlexK` (`insertDT`'s path starts with it), so that
/// `lookupDT` returns it for every goal?  Only for a head the signature has
/// as a `Function`: the other reducible kinds stay refused.
fn flex_instance_head(tc: &mut Tc<'_>, n: QNameId, t: Type) -> TCM<bool> {
    let is_function = tc
        .st
        .def_id(n)
        .and_then(|d| tc.st.definition(d))
        .is_some_and(|def| matches!(def.the_def, Defn::Function(_)));
    if !is_function {
        return Ok(false);
    }
    let path = crate::discrim_tree::instance_path(tc, t)?;
    Ok(path.first() == Some(&crate::discrim_tree::Key::Flex))
}

/// The instances filed under a reducible head whose path is `FlexK`
/// ([`flex_instance_head`]): `lookupDT` returns them for any goal.
fn flex_instances(tc: &Tc<'_>, except: QNameId) -> TCM<Vec<DefId>> {
    let mut out = Vec::new();
    for c in tc.st.instance_classes() {
        if c == except || !head_is_reducible(tc, c) {
            continue;
        }
        for &d in tc.st.instances(c) {
            let key = tc.st.definition(d).and_then(|def| def.instance_key.clone());
            match key {
                Some(k) if k.first() == Some(&crate::discrim_tree::Key::Flex) => out.push(d),
                // Filed under a reducible head with another path, or with
                // none recorded: `add_typed_instance_` refuses those, so an
                // image or an older state put it here.  Not this port's
                // tree; refuse.
                _ => {
                    return Err(TCErr::NotImplemented(
                        "an instance filed under a reducible head whose discrimination-tree \
                         path is not FlexK",
                    ))
                }
            }
        }
    }
    Ok(out)
}

/// Can `n`, as the head of a type, *reduce*?
///
/// The question upstream's discrimination tree answers with its `isReducible`
/// flag.  A `data`, `record`, `postulate` or constructor head is rigid and
/// names a class; a `Function` (or a `Primitive`, or an `AbstractDefn` whose
/// body is one) can unfold, so its "class" is not stable.  A definition the
/// signature does not have is treated as reducible — the conservative answer,
/// since it is the one that refuses.
fn head_is_reducible(tc: &Tc<'_>, n: QNameId) -> bool {
    fn reducible(d: &Defn) -> bool {
        match d {
            Defn::Function(_) => true,
            Defn::AbstractDefn(inner) => reducible(inner),
            Defn::Axiom { .. }
            | Defn::DataOrRecSig { .. }
            | Defn::GeneralizableVar { .. }
            | Defn::Datatype(_)
            | Defn::Record(_)
            | Defn::Constructor(_) => false,
            // Anything a later wave adds: refuse rather than assume rigid.
            _ => true,
        }
    }
    match tc.st.def_id(n).and_then(|d| tc.st.definition(d)) {
        Some(def) => reducible(&def.the_def),
        None => true,
    }
}

/* -------------------------------------------------------------------------- */
/* Candidates                                                                 */
/* -------------------------------------------------------------------------- */

/// `CandidateKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CandidateKind {
    LocalCandidate,
    GlobalCandidate(QNameId),
}

/// `Candidate` (`Monad/Base.hs`).
#[derive(Clone, Debug)]
pub struct Candidate {
    pub kind: CandidateKind,
    /// `candidateTerm`.
    pub term: TermId,
    /// `candidateType`.
    pub ty: Type,
    /// `candidateOverlap`.
    pub overlap: OverlapMode,
}

/// `initialInstanceCandidates` (`InstanceArguments.hs:76`).
///
/// `Err(blocker)` is upstream's `Left blocker`: the goal's head is not known
/// yet, so there is nothing to search.  A *type error* is upstream's
/// `typeError $ InvalidInstanceHeadType`, and it is raised here for the same
/// two shapes upstream raises it for.
pub fn initial_instance_candidates(
    tc: &mut Tc<'_>,
    block_overlap: bool,
    inst_ty: Type,
) -> TCM<Result<Vec<Candidate>, Blocker>> {
    let (_, otn) = get_output_type_name(tc, inst_ty)?;
    match otn {
        OutputTypeName::None_ | OutputTypeName::VisiblePi => {
            let p = tc.st.terms.promote_ty(inst_ty);
            crate::rules::type_error(tc, TypeError::InvalidInstanceHeadType(p))
        }
        OutputTypeName::NotYetKnown(b) => Ok(Err(b)),
        OutputTypeName::Var => match context_candidates(tc, None) {
            Ok(v) => Ok(Ok(v)),
            Err(TCErr::PatternErr(b)) => Ok(Err(b)),
            Err(e) => Err(e),
        },
        OutputTypeName::Name(n) => {
            let local = match context_candidates(tc, Some(n)) {
                Ok(v) => v,
                Err(TCErr::PatternErr(b)) => return Ok(Err(b)),
                Err(e) => return Err(e),
            };
            let global = match scope_defs(tc, n, block_overlap, inst_ty) {
                Ok(v) => v,
                Err(TCErr::PatternErr(b)) => return Ok(Err(b)),
                Err(e) => return Err(e),
            };
            let mut out = local;
            out.extend(global);
            Ok(Ok(out))
        }
    }
}

/// `getContextCands`: the instance variables in scope.
///
/// ```haskell
/// let varsAndRaisedTypes = reverse $ zip' (contextTerms ctx) (flattenTel (contextToTel ctx))
///     vars = [ Candidate LocalCandidate x t (infoOverlapMode (dom ^. dInfo))
///            | (x, dom@(unDom -> t)) <- varsAndRaisedTypes, isInstance (dom ^. dInfo) ]
/// ```
///
/// The `reverse` matters: the list is innermost-variable-first, and "leftmost
/// wins" tie-breaks (the incoherent and record-field overlap rules) read it in
/// that order.
///
/// `instanceFields` and the `let`-binding candidates are not here; see the
/// module header.
fn context_candidates(tc: &mut Tc<'_>, cls: Option<QNameId>) -> TCM<Vec<Candidate>> {
    let tel = tc.context_telescope();
    let n = tel.len();
    if n == 0 {
        // No context variables — but a top-level `let` can still bind an
        // instance.
        return let_candidates(tc, cls);
    }
    let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel);
    let mut out = Vec::new();
    // Innermost first: entry `j` of an outermost-first telescope is `var (n-1-j)`.
    for j in (0..n).rev() {
        let dom = doms[j];
        let info = tc.st.terms.dom(dom).info;
        let ai = tc.st.terms.arg_info(info).clone();
        if !matches!(ai.hiding, Hiding::Instance(_)) {
            continue;
        }
        let ty = crate::rules::term::dom_type(tc, dom);
        if !same_head(tc, cls, ty)? {
            continue;
        }
        let x = tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]);
        out.push(Candidate {
            kind: CandidateKind::LocalCandidate,
            term: x,
            ty,
            overlap: if matches!(ai.hiding, Hiding::Instance(Overlappable::YesOverlap)) {
                OverlapMode::FieldOverlap
            } else {
                OverlapMode::DefaultOverlap
            },
        });
    }
    // `fields <- concat <$> mapM instanceFields (reverse cxtAndTypes)`:
    // `cxtAndTypes` is innermost first, so the `reverse` walks the context
    // *outermost* first.
    //
    // ```haskell
    // cxtAndTypes = [ (LocalCandidate, x, t)
    //               | (x, dom@(unDom -> t)) <- varsAndRaisedTypes
    //               , isInstance (dom ^. dInfo) || argInfoOrigin (dom ^. dInfo) == RecordSelf ]
    // ```
    for j in 0..n {
        let dom = doms[j];
        let info = tc.st.terms.dom(dom).info;
        let ai = tc.st.terms.arg_info(info).clone();
        if !(matches!(ai.hiding, Hiding::Instance(_))
            || matches!(ai.origin, common::Origin::RecordSelf))
        {
            continue;
        }
        let ty = crate::rules::term::dom_type(tc, dom);
        let x = tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]);
        for c in instance_fields(tc, x, ty)? {
            if same_head(tc, cls, c.ty)? {
                out.push(c);
            }
        }
    }
    out.extend(let_candidates(tc, cls)?);
    Ok(out)
}

/// `instanceFields = instanceFields' True` (`InstanceArguments.hs:209`): the
/// `{{…}}` fields of an instance variable (or of the record module's `self`),
/// found by eta-expanding it, and recursively theirs.
///
/// ```haskell
/// instanceFields' etaOnce (q, v, t) = do
///   TelV piTel t' <- lift $ telViewUpTo' (-1) notVisible t
///   ifBlocked t' (\ m _ -> patternViolation m) $ \ _ t' -> do
///   let n = size piTel
///   addContext piTel $ caseMaybeM (etaExpand etaOnce t') (return []) $ \ (r, pars) -> do
///     let v' = raise n v `apply` teleArgs piTel
///     mtelargs <- lift $ forceEtaExpandRecord r pars v'
///     case mtelargs of
///       Nothing -> return []
///       Just (tel, args) -> do
///         let types = map' unDom $ applySubst (parallelS $ reverse $ map' unArg args) (flattenTel tel)
///         fmap concat $ forM (zip' args types) $ \ (arg, t) -> do
///           let absArg = abstract piTel (unArg arg)
///               absTy  = telePi piTel t
///           ([ Candidate LocalCandidate absArg absTy (infoOverlapMode arg) | isInstance arg ] ++) <$>
///            instanceFields' False (LocalCandidate, absArg, absTy)
/// ```
///
/// The recursion is a worklist (the nesting is user-sized); pushing children
/// in reverse keeps upstream's pre-order, which the `FieldOverlap` "leftmost
/// wins" rule reads.  The `sameHead` filter is the caller's, as upstream
/// applies it to the concatenated list.
fn instance_fields(tc: &mut Tc<'_>, v0: TermId, t0: Type) -> TCM<Vec<Candidate>> {
    // (term, type, etaOnce, the candidate's overlap mode if it is one)
    let mut stack: Vec<(TermId, Type, bool, Option<OverlapMode>)> = vec![(v0, t0, true, None)];
    let mut out = Vec::new();
    while let Some((v, t, eta_once, cand)) = stack.pop() {
        if let Some(overlap) = cand {
            out.push(Candidate {
                kind: CandidateKind::LocalCandidate,
                term: v,
                ty: t,
                overlap,
            });
        }
        let (pi_tel, t1) = tele_view_up_to_not_visible(tc, t)?;
        let n = pi_tel.len() as u32;
        let children = tc.add_context_tele(&pi_tel.clone(), |tc| -> TCM<_> {
            // `ifBlocked t' (\ m _ -> patternViolation m)`.
            let b = crate::reduce::whnf(tc, t1.term)?;
            let blocker = b.blocker();
            if !blocker.is_never() && !blocker.is_always() {
                return pattern_violation(blocker);
            }
            let t1 = Type { sort: t1.sort, term: b.ignore() };
            let Some((r, pars)) = eta_expand_for_fields(tc, eta_once, t1)? else {
                return Ok(Vec::new());
            };
            // `v' = raise n v `apply` teleArgs piTel`.
            let rv = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, v);
            let targs = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &pi_tel);
            let v1 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, rv, &targs);
            // `forceEtaExpandRecord r pars v'`; `Nothing` is issue #8636.
            let Some((tel, args)) = crate::conversion::atom::eta_expand_record(tc, r, &pars, v1)?
            else {
                return Ok(Vec::new());
            };
            let rev: Vec<TermId> = args.iter().rev().map(|(_, a)| *a).collect();
            let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
            let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel);
            let mut kids = Vec::with_capacity(args.len());
            for ((info, a), d) in args.iter().zip(doms) {
                let ft = crate::rules::term::dom_type(tc, d);
                let ft = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ft);
                let ai = tc.st.terms.arg_info(*info).clone();
                let overlap = match ai.hiding {
                    Hiding::Instance(Overlappable::YesOverlap) => Some(OverlapMode::FieldOverlap),
                    Hiding::Instance(Overlappable::NoOverlap) => Some(OverlapMode::DefaultOverlap),
                    _ => None,
                };
                kids.push((*a, ft, overlap));
            }
            Ok(kids)
        })?;
        // `absArg = abstract piTel arg`, `absTy = telePi piTel t`, back in the
        // outer context.
        for (a, ft, overlap) in children.into_iter().rev() {
            let abs_arg = crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &pi_tel, a);
            let abs_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &pi_tel, ft);
            stack.push((abs_arg, abs_ty, false, overlap));
        }
    }
    Ok(out)
}

/// `etaExpand etaOnce t` (`InstanceArguments.hs:192`).
///
/// ```haskell
/// etaExpand etaOnce t =
///   isEtaRecordType t >>= \case
///     Nothing | etaOnce -> do
///       isRecordType t >>= \case
///         Nothing         -> return Nothing
///         Just (r, vs, _) -> do
///           m <- currentModule
///           -- Are we inside the record module? If so it's safe and desirable
///           -- to eta-expand once (issue #2320).
///           if qnameToList0 r `List.isPrefixOf` mnameToList m
///             then return (Just (r, vs))
///             else return Nothing
///     r -> return r
/// ```
///
/// `t` is already in weak-head normal form.  With no current module (this
/// port's `seed_decls` path for an imported module) the prefix test cannot be
/// answered, and answering "no" drops candidates — the unsafe direction — so
/// that case refuses.
fn eta_expand_for_fields(
    tc: &mut Tc<'_>,
    eta_once: bool,
    t: Type,
) -> TCM<Option<(QNameId, Vec<Elim>)>> {
    let Term::Def(r, _) = tc.st.terms.view(t.term) else {
        return Ok(None);
    };
    let is_record = matches!(
        tc.st.def_id(r).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def),
        Some(Defn::Record(_))
    );
    if !is_record {
        return Ok(None);
    }
    let pars: Vec<Elim> = tc.st.terms.spine(t.term).to_vec();
    if crate::conversion::all_apply_elims(&pars).is_none() {
        return Ok(None);
    }
    if crate::conversion::is_eta_record(tc, r) {
        return Ok(Some((r, pars)));
    }
    if !eta_once {
        return Ok(None);
    }
    let Some(m) = tc.env.cold.current_module else {
        return Err(TCErr::NotImplemented(
            "an instance variable of a no-eta record type with no current module \
             (InstanceArguments.hs etaExpand's record-module test, issue #2320)",
        ));
    };
    let cur = tc.st.side.module(m).clone();
    let rq = tc.st.terms.qname(r).clone();
    let inside = cur.to_list().starts_with(&rq.to_list0());
    Ok(inside.then_some((r, pars)))
}

/// The `lets` of `getContextCands` (`InstanceArguments.hs:165`):
///
/// ```haskell
/// env <- viewTC eLetBindings
/// env <- mapM (traverse getOpen) $ Map.toList env
/// let lets = [ Candidate LocalCandidate v t DefaultOverlap
///            | (_, LetBinding _isAxiom _origin v dom@(unDom -> t)) <- env
///            , isInstance (dom ^. dInfo)
///            , usableModality (dom ^. dInfo)
///            ]
/// ```
///
/// `envLetBindings` is the `Let` entries of [`TCEnv::vars`]
/// (`crate::monad::base::TCEnv`), and `getOpen` is the checkpoint
/// substitution from the checkpoint the binding was made at.
///
/// # Order
///
/// Upstream lists them in `Map.toList` order, i.e. by `Name`; here they come
/// innermost first.  Every `let` candidate is `DefaultOverlap`, so the order
/// is read only by `dropSameCandidates`, which keeps the *first* of a run of
/// equal solutions — the same term whichever comes first — and by the
/// `InstanceNoCandidate` message, which names only global candidates.
///
/// # Refusals
///
/// A checkpoint that is not an ancestor of the current one is upstream's
/// `__IMPOSSIBLE__` in `checkpointSubstitution`.  Here it would mean the name
/// stack and the context have drifted apart, and *dropping* the candidate is
/// the one unsafe answer (it can turn an ambiguity into a choice), so it is a
/// refusal.
fn let_candidates(tc: &mut Tc<'_>, cls: Option<QNameId>) -> TCM<Vec<Candidate>> {
    let mut out = Vec::new();
    let mut cur = tc.env.vars.clone();
    while let Some(node) = cur {
        if let crate::rules::VarEntry::Let {
            value,
            ty,
            modality,
            instance: Some(cp),
            ..
        } = &node.entry
        {
            // `usableModality (dom ^. dInfo)`: the entry's modality is the
            // divided one, as upstream's `Dom` in `envLetBindings` is.
            if common::usable_modality(modality) {
                let Some(sub) = tc.checkpoint_substitution_opt(*cp) else {
                    return Err(TCErr::NotImplemented(
                        "a `let instance` whose checkpoint is not in scope at the \
                         instance goal (InstanceArguments.hs getContextCands' \
                         getOpen)",
                    ));
                };
                let v = crate::substitute::apply_subst_term(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    sub,
                    value.get(),
                );
                let t = crate::substitute::apply_subst_type(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    sub,
                    ty.get(),
                );
                if same_head(tc, cls, t)? {
                    out.push(Candidate {
                        kind: CandidateKind::LocalCandidate,
                        term: v,
                        ty: t,
                        overlap: OverlapMode::DefaultOverlap,
                    });
                }
            }
        }
        cur = node.parent.clone();
    }
    Ok(out)
}

/// `sameHead`.
fn same_head(tc: &mut Tc<'_>, cls: Option<QNameId>, t: Type) -> TCM<bool> {
    let Some(cls) = cls else { return Ok(true) };
    match get_output_type_name(tc, t)?.1 {
        OutputTypeName::Name(n) => Ok(n == cls),
        OutputTypeName::NotYetKnown(b) => pattern_violation(b),
        _ => Ok(false),
    }
}

/// `getScopeDefs n` + `candidate rel q` (`InstanceArguments.hs:273-310`):
/// the instances of the class whose discrimination-tree path the goal
/// reaches.
fn scope_defs(
    tc: &mut Tc<'_>,
    n: QNameId,
    block_overlap: bool,
    inst_ty: Type,
) -> TCM<Vec<Candidate>> {
    // `InstanceTable tree counts <- lift getInstanceDefs`.
    check_no_pending_instances(tc)?;
    let mut ids: Vec<DefId> = tc.st.instances(n).to_vec();
    // `lookupDT` also returns every instance filed under `FlexK`
    // ([`flex_instances`]); `out` is sorted into upstream's order below.
    for d in flex_instances(tc, n)? {
        if !ids.contains(&d) {
            ids.push(d);
        }
    }
    // ```haskell
    // QueryResult qs blocker <- lift $ lookupDT (unEl instTy) tree
    // cands <- catMaybes <$> mapM (lift . candidate rel) (toList qs)
    // should <- lift (shouldBlockOverlap blocker qs)
    // when (length cands > 1 && should) do … patternViolation blocker
    // ```
    // (`InstanceArguments.hs:273-289`).  `lookupDT` over the merged tree is
    // the union of the lookups over each instance's own path (see
    // [`crate::discrim_tree`]), values and blocker alike, so `qs` is the
    // instances whose path the goal reaches, and only those are candidates.
    let mut blocker = Blocker::never();
    let mut qs: Vec<QNameId> = Vec::new();
    let mut hits: Vec<DefId> = Vec::with_capacity(ids.len());
    for d in &ids {
        let Some((q, key, ty)) = tc
            .st
            .definition(*d)
            .map(|def| (def.name, def.instance_key.clone(), def.ty.get()))
        else {
            continue;
        };
        // As in [`candidate`]: the definition as it is now.
        let (key, ty) = match tc.st.def_id(q).and_then(|d2| tc.st.definition(d2)) {
            Some(def) => (def.instance_key.clone().or(key), def.ty.get()),
            None => (key, ty),
        };
        let key = match key {
            Some(k) => k,
            // Registered without a path: the one its type gives now.
            None => crate::discrim_tree::instance_path(tc, ty)?.into(),
        };
        let (hit, b) = crate::discrim_tree::lookup_path(tc, inst_ty.term, &key)?;
        blocker = blocker.either(b);
        if hit {
            hits.push(*d);
            if !qs.contains(&q) {
                qs.push(q);
            }
        }
    }
    // `tickN "instances discarded early" diff`.
    crate::stats::add(crate::stats::Counter::InstancesDiscardedEarly, (ids.len() - hits.len()) as u64);
    let mut out = Vec::with_capacity(hits.len());
    for d in &hits {
        if let Some(c) = candidate(tc, *d)? {
            out.push(c);
        }
    }
    if out.len() > 1
        && should_block_overlap_pre(tc, block_overlap)
        && should_block_overlap(tc, &blocker, &qs)
    {
        // "Postponing because of discrimination tree overlap."
        if instance_debug() {
            eprintln!("[instance]   postponing: discrimination tree overlap");
        }
        return pattern_violation(blocker);
    }
    // The *order*.  Upstream's `QueryResult` holds a `Set QName` and
    // `candidate` is mapped over `toList qs`, so global candidates come in
    // `QName` order — `NameId` order, the per-module counter first and the
    // module hash second — not in the order they were declared or imported.
    // The order is observable: "all candidates incoherent, choose the
    // leftmost" (`resolveInstanceOverlap`) picks by it.
    out.sort_by_key(|c| match c.kind {
        CandidateKind::GlobalCandidate(q) => Some(tc.st.terms.qname(q).name.id),
        CandidateKind::LocalCandidate => None,
    });
    Ok(out)
}

/// The conjuncts of `shouldBlockOverlap` (`InstanceArguments.hs:206`) that do
/// not read the discrimination tree's answer:
///
/// ```haskell
/// andM [ pure blockOverlap   -- not for the getInstances reflection primitive
///      , enabled             -- --experimental-lazy-instances
///      , …
///      , not <$> hack        -- stInstanceHack
///      , …
///      , not <$> recursive   -- stConsideringInstance
///      ]
/// ```
fn should_block_overlap_pre(tc: &Tc<'_>, block_overlap: bool) -> bool {
    use crate::monad::state::StateFlag;
    block_overlap
        && tc.st.pragma_options().experimental_lazy_instances
        && !tc.st.flag(StateFlag::InstanceHack)
        && !tc.st.flag(StateFlag::ConsideringInstance)
}

/// The rest of `shouldBlockOverlap bs cands`:
///
/// ```haskell
/// , pure $ not $ Set.null $ allBlockingMetas bs  -- no metas to block on
/// , pure $ natSize cands > 1
/// , mutual <&> (`Set.disjoint` cands)            -- #7186
/// ```
///
/// `mutual` is `mutualNames <$> lookupMutualBlock mb` for `eMutualBlock`, and
/// empty outside a mutual block.
fn should_block_overlap(tc: &Tc<'_>, bs: &Blocker, qs: &[QNameId]) -> bool {
    let mut metas = Vec::new();
    bs.blocking_metas(&mut metas);
    if metas.is_empty() || qs.len() <= 1 {
        return false;
    }
    match tc.env.cold.mutual_block {
        Some(mb) => {
            let names = tc.st.mutual_block(mb);
            !qs.iter().any(|q| names.contains(q))
        }
        None => true,
    }
}

/// `locallyTCState stInstanceHack (const True)` (`Rules/Decl.hs:231`, `:553`,
/// `:1073`; `flushInstanceConstraints`, `InstanceArguments.hs:1056`).
pub fn with_instance_hack<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    use crate::monad::state::StateFlag;
    let old = tc.st.flag(StateFlag::InstanceHack);
    tc.st.set_flag(StateFlag::InstanceHack, true);
    let r = k(tc);
    tc.st.set_flag(StateFlag::InstanceHack, old);
    r
}

/// `candidate rel q` (`InstanceArguments.hs:310`).
///
/// # `filterQualified`
///
/// Under `--no-qualified-instances` upstream drops a candidate that is only in
/// scope under a *qualified* name.  It is ported below, against the full scope
/// `setScope` keeps under that flag
/// ([`crate::monad::state::TCState::scope_qualified`]).  The filter only ever
/// *removes* candidates, so omitting it is a wrong accept whenever the kept
/// candidate is the only one: `test/Fail/NoQualifiedInstances.agda`, and
/// `scripts/instance-options-oracle.sh`'s `RejNoQualified*` rows.
fn candidate(tc: &mut Tc<'_>, d: DefId) -> TCM<Option<Candidate>> {
    // `sigInstances` holds the `DefId` current when the instance was
    // registered; upstream's holds the *name*, and `getConstInfo q` reads the
    // definition as it is now.  `checkFunDef` re-adds an instance function
    // under a fresh `DefId` after `checkAxiom` registered it, so go through
    // the name.
    let Some(q) = tc.st.definition(d).map(|def| def.name) else {
        return Ok(None);
    };
    let d = tc.st.def_id(q).unwrap_or(d);
    let Some(def) = tc.st.definition(d) else {
        return Ok(None);
    };
    // `ifNotM (isNameInScope q <$> getScope) (return Nothing)`: an instance
    // the current scope cannot spell — not even qualified — is not a
    // candidate.  Without this, an instance re-exported through a `using`
    // list that leaves it out was still found by a module importing only the
    // re-exporter: a wrong accept (`scripts/instance-oracle.sh`'s
    // `RejOutOfScope`).
    match &tc.st.scope_in_scope {
        Some(s) => {
            if !s.contains(tc.st.terms.qname(q)) {
                return Ok(None);
            }
        }
        // No `setScope` has run: neither answer is safe.
        None => {
            return Err(TCErr::NotImplemented(
                "instance search with no scope installed (InstanceArguments.hs \
                 candidate's isNameInScope filter; the declaration did not come \
                 through an A.ScopedDecl)",
            ))
        }
    }
    // `filterQualified` (`InstanceArguments.hs:365`):
    //
    // ```haskell
    // filterQualified m = ifM (optQualifiedInstances <$> pragmaOptions) m $ do
    //   qc <- inverseScopeLookupName' AmbiguousAnything q <$> getScope
    //   let isQual = maybe True isQualified $ listToMaybe qc
    //   if isQual then return Nothing else m
    // ```
    //
    // `inverseScopeLookupName'` sorts the least-qualified spelling first, so
    // this keeps `q` iff some spelling of it in the current scope is
    // unqualified.  The full scope is kept only under the flag
    // ([`crate::monad::state::TCState::scope_qualified`]); a missing one is
    // refused, never read as "keep" (keeping is the wrong-accept direction).
    if !tc.st.pragma_options().qualified_instances {
        let Some(scope) = tc.st.scope_qualified.clone() else {
            return Err(TCErr::NotImplemented(
                "--no-qualified-instances with no full scope installed \
                 (InstanceArguments.hs filterQualified; the search did not run \
                 under a setScope that recorded the scope)",
            ));
        };
        let qc = scope.inverse_scope_lookup_name_(
            agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousAnything,
            tc.st.terms.qname(q),
        );
        let is_qual = qc.first().is_none_or(|c| c.is_qualified());        if is_qual {
            return Ok(None);
        }
    }
    let ty = def.ty.get();
    let is_con = matches!(def.the_def, Defn::Constructor { .. });
    // `mode = case defInstance def of Just i -> instanceOverlap i; Nothing ->
    // DefaultOverlap`.
    let mode = if def.instance.is_some() { def.instance_overlap } else { OverlapMode::DefaultOverlap };
    let is_proj = matches!(&def.the_def, Defn::Function(f) if f.projection.is_some());
    let def_rel = def.modality.relevance.clone();
    // `if not (getRelevance def `moreRelevant` rel) then return Nothing`.
    //
    // Not an optimisation: an *irrelevant* instance is not usable at a
    // relevant goal, and keeping it would let the search solve a relevant
    // argument with a term the modality checker would reject at any other use
    // site — and would never see here, because the term is synthesised rather
    // than written.
    if !common::more_relevant(&def_rel, &tc.env.cold.modality.relevance) {
        return Ok(None);
    }
    let qname: QName = tc.st.terms.qname(q).clone();
    // `args <- freeVarsToApply q`.
    let args = crate::rules::decl::free_vars_to_apply(tc, &qname)?;
    let arg_terms: Vec<TermId> = args
        .iter()
        .map(|e| match e {
            Elim::Apply(_, t) => *t,
            _ => unreachable!("module parameters are always Apply elims"),
        })
        .collect();
    let Some(ty) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ty, &arg_terms)
    else {
        return impossible();
    };
    // `Constructor{ conSrcCon = c } -> Con c ConOSystem []`: the constructor
    // unapplied, its type at the module parameters; the parameters the search
    // then supplies as implicit arguments are dropped again by
    // [`apply_dropping_parameters`].  Reached from `Rules/Record.hs`'s
    // `instance constructor` (`record ⊤ … instance constructor tt`).
    let con_term = if is_con {
        let Some(Defn::Constructor(cd)) = tc.st.definition(d).map(|d| &d.the_def) else {
            return impossible();
        };
        let src = cd.src_con;
        Some(tc.st.terms.con(
            Tier::Scratch,
            src,
            crate::syntax_internal::ConInfo::ConOSystem,
            &[],
        ))
    } else {
        None
    };
    // `Function{funProjection = Right p} -> projDropParsApply p ProjSystem rel
    // args`, for a proper projection (an `instance` record field,
    // `Rules/Record.hs:635`, or a copy of one) and a projection-*like*
    // function alike: `proj_drop_pars_apply` dispatches on `projProper`.
    let like_proj = match tc.st.definition(d).map(|d| &d.the_def) {
        Some(Defn::Function(f)) => f.projection.as_deref().cloned(),
        _ => None,
    };
    let like_term = match like_proj {
        Some(p) => Some(crate::rules::application::proj_drop_pars_apply(
            tc,
            &p,
            common::ProjOrigin::ProjSystem,
            common::is_irrelevant(&def_rel),
            ty,
            &args,
        )?),
        None => None,
    };
    debug_assert!(!is_proj || like_term.is_some());
    let v = match (con_term, like_term) {
        (Some(c), _) => c,
        (None, Some(t)) => t,
        (None, None) => tc.st.terms.def(Tier::Scratch, q, &args),
    };
    // `TelV tele _ <- telView t; guard (all (not . visible) tele)`: an
    // instance whose type still has a visible quantifier in *this* context is
    // not applicable.  Amy, 2025-04-10.
    let (tele, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    for e in &tele.entries {
        let info = tc.st.terms.dom(e.dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if common::visible(&h) {
            return Ok(None);
        }
    }
    Ok(Some(Candidate {
        kind: CandidateKind::GlobalCandidate(q),
        term: v,
        ty,
        // `instanceOverlap` of the `InstanceInfo`: `DefaultOverlap` from
        // `addTypedInstance'`, or what an `OVERLAP*`/`INCOHERENT` pragma set
        // (`rules::decl::check_pragma`).
        overlap: mode,
    }))
}

/* -------------------------------------------------------------------------- */
/* findInstance                                                               */
/* -------------------------------------------------------------------------- */

/// `findInstance m Nothing` (`InstanceArguments.hs:386`).
///
/// Note what this does *before* anything else: it computes the goal's type and
/// its candidates.  It does **not** first ask whether `m` has already been
/// solved, and that is load-bearing — `test/Fail/Issue1003.agda`'s instance
/// argument is solvable by unification, and Agda rejects the file anyway,
/// with `[InvalidInstanceHeadType]` raised from
/// `initialInstanceCandidates`.  An early `isInstantiatedMeta` return would
/// accept it.
///
/// # `catchConstraint` is the dispatcher's job here, not this function's
///
/// Upstream wraps the body in `catchConstraint (FindInstance r m Nothing)`,
/// which re-files the constraint on whatever blocker was thrown.  In this port
/// `constraints::with_constraint_once` already does exactly that for every arm
/// of `solve_constraint`: a `PatternErr(b)` out of here puts the *same* arena
/// slot back to sleep on `b` ([`crate::monad::state::TCState::resleep_constraint`]),
/// which is upstream's `addConstraint` without the second record.  So
/// everything below signals "postpone" by throwing, never by adding a
/// constraint — adding one would leave the original slot live *and*
/// unreferenced.
pub fn find_instance(
    tc: &mut Tc<'_>,
    m: MetaId,
    stored: Option<StoredCandidates>,
) -> TCM<()> {
    // `setCurrentRange mv` (`InstanceArguments.hs:394`, `:419`, `:536`):
    // "New metas should be created with range of the current instance meta".
    let r = tc.call_range_of(tc.st.meta(m).info.range);
    tc.trace_range(r, |tc| find_instance_(tc, m, stored))
}

/// The candidate list a parked `FindInstance` carries: upstream's `Maybe
/// [Candidate]` in `FindInstance r m (Just cands)` (`Monad/Base.hs`).
pub type StoredCandidates = std::rc::Rc<[StoredCandidate]>;

/// A [`Candidate`] parked on a constraint: its term and type promoted out of
/// the scratch tier, which the constraint outlives.
#[derive(Clone, PartialEq, Debug)]
pub struct StoredCandidate {
    pub kind: CandidateKind,
    pub term: crate::syntax_internal::Persistent<TermId>,
    pub ty: crate::syntax_internal::Persistent<Type>,
    pub overlap: OverlapMode,
}

/// What one round of [`find_instance_at`] decided.
enum Outcome {
    /// Solved (or rejected by an error, which is `Err`).
    Done,
    /// `findInstance'`'s `Just (cands, neverUnblock)`: re-park on
    /// `neverUnblock` with these candidates.
    Park(Vec<Candidate>),
}

fn find_instance_(tc: &mut Tc<'_>, m: MetaId, stored: Option<StoredCandidates>) -> TCM<()> {
    // `findInstance m Nothing`'s first line (`InstanceArguments.hs:388`):
    // `ifM canDropRecursiveInstance (addConstraint neverUnblock (FindInstance
    // r m Nothing))` — before any candidate is computed.  Re-sleeping this
    // slot on `never` is that `addConstraint` (see the dispatcher note above).
    //
    // With candidates already stored, upstream goes straight to
    // `findInstance'`, whose `shouldPostponeInstanceSearch` (which includes
    // `canDropRecursiveInstance`) re-parks them below.
    if instance_debug() {
        eprintln!("[instance] enter findInstance _{} (stored: {})", m.id, stored.is_some());
    }
    if stored.is_none() && can_drop_recursive_instance(tc) {
        if instance_debug() {
            eprintln!("[instance]   _{}: canDropRecursiveInstance, re-parked on never", m.id);
        }
        return pattern_violation(Blocker::never());
    }
    let t = meta_type_in_context(tc, m)?;
    // Upstream runs *two different* peels, at two different points:
    //
    //   * `findInstance m Nothing` (`InstanceArguments.hs:402`) —
    //     `telViewUpTo' (-1) notVisible t`, which stops at the first
    //     **visible** `Pi`, and then `addContext tel $
    //     initialInstanceCandidates True t`;
    //   * `findInstance' m cands` (`:546`) — `insidePi t $ \t -> …` around
    //     `checkCandidates`, which peels every `Pi`.
    //
    // This port fuses them into the single `inside_pi` below.  **That is not
    // a subsumption, and a comment here used to claim it was.**  Peeling more
    // is a behavioural change in two places:
    //
    //   * the context `initial_instance_candidates` reads is larger, so
    //     `context_candidates` can offer a binder upstream would not have in
    //     scope at that point;
    //   * a goal whose head is a visible `Pi` can no longer be seen as one,
    //     so `OutputTypeName::VisiblePi` — and with it the
    //     `[InvalidInstanceHeadType]` that `initial_instance_candidates`
    //     raises for it — is unreachable from here.  `test/Fail/Issue1322`
    //     answers `[InstanceNoCandidate]` instead.
    //
    // It is left as it is on purpose.  Splitting the peel changes the
    // candidate set for **every** instance goal in the corpus, and the
    // direction an over-large candidate set errs in is *acceptance*.  The
    // change wants its own pass with a before/after on both sweeps, not a
    // drive-by.  What is fixed here is only the comment, which asserted the
    // two peels were interchangeable.
    //
    // # Stored candidates
    //
    // `findInstance m (Just cands)` (`InstanceArguments.hs:410`): a search
    // that cannot decide yet re-files `FindInstance r m (Just cands)`, and
    // `addConstraint` stores it as `reduce =<< instantiateFull c`
    // (`Constraints.hs:85`; `instance Reduce Candidate`, `Reduce.hs:1108`).
    // The retry therefore sees the candidates *reduced*: 1lab's
    // `instance ShowL = mk go` is offered as `λ … → mk go`, the solution is
    // `mk go`, and the termination checker sees no call to `ShowL` (the #7186
    // comment at `InstanceArguments.hs:250`).  Recomputing the candidates on
    // the retry offered `ShowL` again, and reported `[TerminationIssue]`.
    //
    // Upstream's candidates live in the context extended by the goal's
    // telescope, and the constraint is filed outside it.  This port's
    // [`inside_pi`] peels every `Pi` (see above), so a stored list is only
    // filed, and only used, when the peel added no binders: then the
    // constraint's context *is* the candidates' context.  Otherwise the
    // search parks without a list and recomputes it, as it always did.
    //
    // # The visible `Pi` head (2026-11-12)
    //
    // The two peels differ in exactly one case.  After the non-visible peel
    // the head is either not a `Pi`, and then `insidePi` peels the same
    // telescope, or a visible `Pi`, and then `initialInstanceCandidates`
    // raises `InvalidInstanceHeadType instTy ImproperInstTele`
    // (`InstanceArguments.hs:81`) before `insidePi` is reached.  So that case
    // is decided here, on the first peel's view, and the fused peel below is
    // the same as upstream's two for every goal that gets past it
    // (Fail/Issue1322).  `findInstance m (Just cands)` does not ask again.
    if stored.is_none() {
        let (_, otn) = get_output_type_name(tc, t)?;
        if matches!(otn, OutputTypeName::VisiblePi) {
            let (tel2, t2) = tele_view_up_to_not_visible(tc, t)?;
            return tc.add_context_tele(&tel2, |tc| {
                let p = tc.st.terms.promote_ty(t2);
                crate::rules::type_error(tc, TypeError::InvalidInstanceHeadType(p))
            });
        }
    }
    let mut peeled_none = false;
    let outcome = {
        let stored = stored.clone();
        let base = tc.env.context.len();
        inside_pi(tc, t, |tc, t| {
            peeled_none = tc.env.context.len() == base;
            let stored = if peeled_none { stored } else { None };
            find_instance_at(tc, m, t, stored.as_deref())
        })?
    };
    match outcome {
        Outcome::Done => Ok(()),
        Outcome::Park(cands) if peeled_none => {
            // `addConstraint b $ FindInstance r m $ Just cands`, and the old
            // constraint retires (`Ok`).
            let cands: StoredCandidates = cands
                .into_iter()
                .map(|c| StoredCandidate {
                    kind: c.kind,
                    term: tc.st.terms.promote(c.term),
                    ty: tc.st.terms.promote_ty(c.ty),
                    overlap: c.overlap,
                })
                .collect();
            crate::constraints::add_constraint(
                tc,
                Blocker::never(),
                Constraint::FindInstance {
                    meta: m,
                    candidates: Some(cands),
                    vars: crate::monad::state::SavedVars(tc.env.vars.clone()),
                    scope: tc.st.saved_scope(),
                },
            )
        }
        Outcome::Park(_) => pattern_violation(Blocker::never()),
    }
}

/// `RAGDA_INSTANCE_DEBUG`: trace each search's goal, candidates and verdicts
/// on stderr (roughly upstream's `-v tc.instance:20`).  Triage only.
fn instance_debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RAGDA_INSTANCE_DEBUG").is_some())
}

fn debug_term(tc: &mut Tc<'_>, t: TermId) -> String {
    let t = crate::generalize::instantiate_full(tc, t).unwrap_or(t);
    tc.st.terms.force_deep(t);
    agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
}

fn debug_candidate(tc: &Tc<'_>, c: &Candidate) -> String {
    match c.kind {
        CandidateKind::GlobalCandidate(q) => tc.st.terms.qname(q).to_string(),
        CandidateKind::LocalCandidate => "<local>".to_string(),
    }
}

fn debug_err(e: &TCErr) -> String {
    match e {
        TCErr::TypeError(d) => format!("{:?}", d.kind).chars().take(300).collect(),
        TCErr::PatternErr(_) => "PatternErr".to_string(),
        TCErr::NotImplemented(s) => format!("NotImplemented {s}"),
        _ => "other".to_string(),
    }
}

/// `getInstanceCandidates` (`InstanceArguments.hs:415`), for reflection's
/// `getInstances`:
///
/// ```haskell
/// getInstanceCandidates m = wrapper where
///   wrapper = do
///     mv <- lookupLocalMeta m
///     setCurrentRange mv $ do
///       t <- instantiate =<< getMetaTypeInContext m
///       TelV tel t' <- telViewUpTo' (-1) notVisible t
///       addContext tel $ runExceptT (worker t')
///   insertCandidate x []     = pure [x]
///   insertCandidate x (y:xs) = doesCandidateSpecialise x y >>= \case
///     True  -> pure (x:y:xs)
///     False -> (y:) <$> insertCandidate x xs
///   worker t' = do
///     cands <- ExceptT (initialInstanceCandidates False t')
///     cands <- lift (checkCandidates m t' cands) <&> \case
///       Nothing         -> cands
///       Just (_, cands) -> fst <$> cands
///     lift (foldrM insertCandidate [] cands)
/// ```
///
/// `checkCandidates`' `Nothing` is its first line, `anyM (isMetaV .
/// candidateType)`, which [`check_candidates`] answers with `None` too.
pub fn get_instance_candidates(
    tc: &mut Tc<'_>,
    m: MetaId,
) -> TCM<Result<Vec<Candidate>, Blocker>> {
    let t = meta_type_in_context(tc, m)?;
    let t = Type { sort: t.sort, term: crate::reduce::instantiate(tc, t.term)? };
    let (tel, t2) = tele_view_up_to_not_visible(tc, t)?;
    tc.add_context_tele(&tel, |tc| {
        let cands = match initial_instance_candidates(tc, false, t2)? {
            Ok(cs) => cs,
            Err(b) => return Ok(Err(b)),
        };
        // Every candidate's state is rolled back here (`keep_unique` off):
        // only the list is wanted.
        let cands: Vec<Candidate> = match check_candidates(tc, m, t2, &cands, false)? {
            None => cands,
            Some(((_, good), _)) => good.into_iter().map(|(c, _)| c).collect(),
        };
        // `foldrM insertCandidate [] cands`.
        let mut sorted: Vec<Candidate> = Vec::with_capacity(cands.len());
        for x in cands.into_iter().rev() {
            let mut at = sorted.len();
            for (i, y) in sorted.iter().enumerate() {
                if does_candidate_specialise(tc, &x, y)? {
                    at = i;
                    break;
                }
            }
            sorted.insert(at, x);
        }
        Ok(Ok(sorted))
    })
}

/// `insidePi`: peel every `Pi` off the goal, extending the context.
fn inside_pi<R>(
    tc: &mut Tc<'_>,
    t: Type,
    k: impl FnOnce(&mut Tc<'_>, Type) -> TCM<R>,
) -> TCM<R> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let head = b.ignore();
    let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
        return k(tc, Type { sort: t.sort, term: head });
    };
    let body = match cod.kind {
        AbsKind::Abs => cod.body,
        AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        }
    };
    let e = CxEntry {
        name: cod.name,
        dom,
    };
    // `addContext (absName b, a)`: upstream's context entry carries the
    // binder's name, which `getContextNames'` (reflection's `toAbstract`, run
    // by a tactic argument of a candidate) reads.  Here the names live on the
    // variable stack, so the binder goes there too (unnamed in the source).
    crate::rules::add_context_var(tc, None, e, |tc| inside_pi(tc, body, k))
}

/// The body of the search, with the goal type `t` already under `insidePi`:
/// `findInstance m Nothing`'s candidate computation, then `findInstance'`
/// (`InstanceArguments.hs:508`).
fn find_instance_at(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    stored: Option<&[StoredCandidate]>,
) -> TCM<Outcome> {
    use crate::monad::base::Frozen;
    let cands: Vec<Candidate> = match stored {
        Some(s) => s
            .iter()
            .map(|c| Candidate {
                kind: c.kind,
                term: c.term.get(),
                ty: c.ty.get(),
                overlap: c.overlap,
            })
            .collect(),
        None => match initial_instance_candidates(tc, true, t)? {
            Ok(cs) => cs,
            // "Can't figure out target of instance goal. Postponing
            // constraint."
            Err(unblock) => {
                if instance_debug() {
                    eprintln!(
                        "[instance] findInstance _{} : {}\n[instance]   no target yet, postponing on {unblock:?}",
                        m.id,
                        debug_term(tc, t.term)
                    );
                }
                return pattern_violation(unblock);
            }
        },
    };
    if instance_debug() {
        let names: Vec<String> = cands.iter().map(|c| debug_candidate(tc, c)).collect();
        eprintln!(
            "[instance] findInstance _{} : {}\n[instance]   candidates {names:?}\n[instance]   postpone={} considering={} hack={} stored={}",
            m.id,
            debug_term(tc, t.term),
            tc.st.flag(crate::monad::state::StateFlag::PostponeInstanceSearch),
            tc.st.flag(crate::monad::state::StateFlag::ConsideringInstance),
            tc.st.flag(crate::monad::state::StateFlag::InstanceHack),
            stored.is_some()
        );
    }
    // `ifM (isFrozen m) frozen`: "Refusing to solve frozen instance meta."
    // `ifM shouldPostponeInstanceSearch recursive`: "Postponing possibly
    // recursive instance search."  Both return `Just (cands,
    // neverUnblock)`, and [`postpone_instance_constraints`] is what wakes
    // them again — nothing else can.
    crate::stats::bump(crate::stats::Counter::FindInstance);
    if tc.st.meta(m).frozen == Frozen::Frozen
        || !tc.env.flags.assign_metas()
        || should_postpone_instance_search(tc)
    {
        crate::stats::bump(crate::stats::Counter::FindInstancePostponed);
        return Ok(Outcome::Park(cands));
    }
    // ```haskell
    // mcands <-
    //   -- Temporarily remove other instance constraints to avoid
    //   -- redundant solution attempts
    //   holdConstraints (const isInstanceProblemConstraint) $
    //   checkCandidates m t cands
    // ```
    //
    // Not only redundant: a candidate's check drains the awake queue
    // (`solveAwakeConstraints' True`), and an instance constraint it took
    // there was parked again and, after the rollback, stood in a different
    // place in the queues.  The goals of one application were then retried
    // in another order than upstream's, and one was narrowed by the overlap
    // rules before the `Number` instance its type waited for was solved
    // (1lab `Data.Partial.Total`; `scripts/lazy-instances-oracle.sh`'s
    // `AccHoldOrder`).  The winner's re-run stands for the state upstream
    // keeps from inside the hold, so it runs inside it too.
    let held = tc.st.hold_constraints_where(is_instance_constraint);
    let checked = (|| -> TCM<Option<(Checked, Option<YesNo>)>> {
        // `checkCandidates`' `Nothing`: "keep the current candidates if
        // Nothing".
        let Some(((errs, good), committed)) = check_candidates(tc, m, t, &cands, true)? else {
            return Ok(None);
        };
        // The unique survivor.  Its state is in place when it was the last
        // candidate checked (`committed`); otherwise re-run its check for
        // real — see the module header on `filterResettingState`.
        let rerun = match &good[..] {
            [(_, v)] if committed => Some(YesNo::Yes(*v, true)),
            [(c, _)] => Some(check_candidate_for_meta(tc, m, t, c)?),
            _ => None,
        };
        Ok(Some(((errs, good), rerun)))
    })();
    tc.st.release_held_constraints(held);
    let Some(((errs, good), rerun)) = checked? else {
        return Ok(Outcome::Park(cands));
    };
    match good.len() {
        0 => {
            // `Just ([(_, err)], [])` -> rethrow the only viable candidate's
            // error; `Just (errs, [])` -> `InstanceNoCandidate`.
            if errs.len() == 1 {
                return Err(errs.into_iter().next().unwrap().1);
            }
            let names: Box<[QNameId]> = cands
                .iter()
                .filter_map(|c| match c.kind {
                    CandidateKind::GlobalCandidate(q) => Some(q),
                    CandidateKind::LocalCandidate => None,
                })
                .collect();
            let a = tc.st.terms.promote_ty(t);
            // ```haskell
            // -- #3676: Sort the candidates based on the size of the range for the errors and
            // --        set the range of the full error to the range of the most precise candidate
            // --        error.
            // let sortedErrs = List.sortBy (compare `on` precision) errs
            //       where precision (_, err) = maybe infinity iLength $ rangeToInterval $ getRange err
            // setCurrentRange (take' 1 $ map' snd sortedErrs) $ typeError $ InstanceNoCandidate …
            // ```
            let ranges: Vec<agda_syntax::position::Range> =
                errs.iter().map(|(_, e)| tc_err_range(tc, e)).collect();
            let best = ranges
                .iter()
                .min_by_key(|r| r.to_interval().map_or(u32::MAX, |i| i.length()))
                .cloned()
                .unwrap_or(agda_syntax::position::Range::None);
            let no_errs = errs.is_empty();
            tc.trace_range(crate::monad::base::CallRange::of(best), |tc| {
                // The type, for the message; recorded only when there is no
                // ruled-out candidate to print (`prCand`, not rendered).
                let site = if no_errs { crate::error_pretty::record_error_site(tc, &[t.term]) } else { 0 };
                crate::error_pretty::with_site(
                    crate::rules::type_error(tc, TypeError::InstanceNoCandidate(a, names)),
                    site,
                )
            })
        }
        1 => {
            // The unique survivor, re-run above: solve.
            let v = match rerun {
                Some(YesNo::Yes(v, _)) => v,
                Some(YesNo::NoBecause(e) | YesNo::HellNo(e)) => return Err(e),
                // The same check from the same state answered `Yes` a moment
                // ago.
                Some(YesNo::No) | None => return impossible(),
            };
            let ctx = tc.context_telescope();
            let elims = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &ctx);
            let goal = tc.st.terms.meta_v(Tier::Scratch, m, &elims);
            crate::conversion::equal_term(tc, t, goal, v)?;
            // "If we actually solved the constraints we should wake up any
            // held instance constraints, to make sure we don't forget about
            // them."
            wakeup_instance_constraints(tc)?;
            Ok(Outcome::Done)
        }
        // More than one survivor: upstream re-parks on `neverUnblock` with
        // the refined list (`cs = maybe cands (map fst . snd) mcands`), and
        // the module-level `checkSolvedMetas` reports it if nothing narrows
        // it.  **Not** "pick the first": two applicable candidates is an
        // ambiguity upstream reports, and choosing one is a wrong accept.
        _ => Ok(Outcome::Park(good.into_iter().map(|(c, _)| c).collect())),
    }
}

/// `getMetaTypeInContext m`.
///
/// The meta's [`crate::telescope::Teletype`] telescope *is* the context it was
/// created in ([`crate::meta_vars::new_instance_meta`]), and
/// `constraints::with_constraint_once` restores that context before the
/// constraint re-runs, so in the common case the answer is the teletype's body
/// and no `Pi`s need building.  The general path is upstream's: force the
/// type and apply it to the context arguments.
/// `getMetaTypeInContext m` for the printer of an unsolved `FindInstance`
/// (`Pretty/Constraint.hs`), in the constraint's context.  Only the case
/// where that context is the meta's own (the constraint was filed where the
/// instance meta was made, `newInstanceMetaCtx`) is answered; otherwise
/// [`meta_type_in_context`]'s application to the context is not vouched for
/// at printing.
pub(crate) fn meta_type_in_constraint_context(tc: &mut Tc<'_>, m: MetaId) -> TCM<Type> {
    let tt = crate::meta_vars::meta_teletype(tc, m);
    if tt.tel.len() != tc.env.context.len() as usize {
        return Err(TCErr::NotImplemented(
            "printing an instance constraint outside its meta's context",
        ));
    }
    Ok(tt.ty)
}

fn meta_type_in_context(tc: &mut Tc<'_>, m: MetaId) -> TCM<Type> {
    let tt = crate::meta_vars::meta_teletype(tc, m);
    let n = tc.env.context.len() as usize;
    if tt.tel.len() == n {
        return Ok(tt.ty);
    }
    let t = tt.force(&mut tc.st.terms, Tier::Scratch);
    let ctx = tc.context_telescope();
    let elims = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &ctx);
    let args: Vec<TermId> = elims
        .iter()
        .map(|e| match e {
            Elim::Apply(_, v) => *v,
            _ => unreachable!(),
        })
        .collect();
    match crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, t, &args) {
        Some(t) => Ok(t),
        None => impossible(),
    }
}

/* -------------------------------------------------------------------------- */
/* checkCandidates / filterResettingState                                     */
/* -------------------------------------------------------------------------- */

/// `YesNo`.
enum YesNo {
    /// `Yes Term Bool`.  The `Bool` is upstream's `overlapOk`, which
    /// `resolveInstanceOverlap`'s `OVERLAP*`-pragma rules read.
    Yes(TermId, bool),
    /// `No`: the candidate's head does not fit (`implicitArgs`/`leqType`
    /// failed).  Carries no error, and is not reported.
    No,
    /// `NoBecause err`: the head fits but the constraints it raised do not.
    NoBecause(TCErr),
    /// `HellNo`: a failure that must not be swallowed (depth exhaustion).
    HellNo(TCErr),
}

/// `checkCandidates` (`InstanceArguments.hs:901`).
///
/// Upstream returns `Nothing` — "do not refine, keep the candidates" — when
/// any candidate's *type* is still a meta, because checking then is both
/// futile and exponential.  That is `None` here too: the caller re-parks
/// the candidates unrefined.
type Checked = (Vec<(Candidate, TCErr)>, Vec<(Candidate, TermId)>);

/// `getRange err` of a candidate's error: a type error's `envRange` where it
/// was raised (its own range when set, else its call chain's), `noRange`
/// for anything else or a chain whose range this port does not compute.
fn tc_err_range(tc: &Tc<'_>, e: &TCErr) -> agda_syntax::position::Range {
    match e {
        TCErr::TypeError(d) => {
            let own = tc.st.side.range(d.range);
            if !matches!(own, agda_syntax::position::Range::None) {
                return own.clone();
            }
            crate::monad::base::call_chain_range(tc.st, d.call.as_deref())
                .unwrap_or(agda_syntax::position::Range::None)
        }
        _ => agda_syntax::position::Range::None,
    }
}

fn check_candidates(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    cands: &[Candidate],
    keep_unique: bool,
) -> TCM<Option<(Checked, bool)>> {
    // `ifM (anyM (isMetaV . candidateType) cands) (return Nothing)`.
    for c in cands {
        let u = crate::reduce::instantiate(tc, c.ty.term)?;
        if matches!(tc.st.terms.view(u), Term::MetaV(..)) {
            return Ok(None);
        }
    }
    filter_resetting_state(tc, m, t, cands, keep_unique).map(Some)
}

/// `filterResettingState` (`InstanceArguments.hs:529`).
///
/// **This is the function the soundness of the whole module rests on.**
/// Checking a candidate assigns metas, adds and solves constraints and can
/// leave the *goal* meta solved; upstream runs each candidate under
/// `localTCStateSaving`, which restores the whole `TCState` afterwards.  Here
/// that is [`crate::monad::state::TCState::undo_mark`] plus an unconditional
/// `rollback`.
///
/// The rollback must be unconditional — including on success — because a
/// candidate that succeeds is not necessarily the one that will be used, and
/// its assignments must not be visible to the next candidate's check.
fn filter_resetting_state(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    cands: &[Candidate],
    keep_unique: bool,
) -> TCM<(Checked, bool)> {
    let mut results: Vec<(Candidate, YesNo, u64)> = Vec::with_capacity(cands.len());
    // `dropSameCandidates` reduces the winning solution "in the new TC
    // state" (`localTCState $ putTC st >> reduce v`, issue #8215) before
    // asking whether it mentions fresh metas.  That state is the candidate's
    // own, which is rolled back below, so the reduct is taken here, while it
    // still exists, and handed on keyed by the solution.
    let mut reducts: rustc_hash::FxHashMap<TermId, TermId> = Default::default();
    // The last candidate's state, still in place: see below.
    let mut pending: Option<crate::monad::state::UndoMark> = None;
    let n = cands.len();
    for (i, c) in cands.iter().enumerate() {
        let next_meta = tc.st.meta_count() as u64;
        let mark = tc.st.undo_mark();
        let r = run_candidate_check(tc, m, t, c);
        if instance_debug() {
            let what = match &r {
                YesNo::Yes(_, ok) => format!("Yes (overlapOk {ok})"),
                YesNo::No => "No".to_string(),
                YesNo::NoBecause(e) => format!("NoBecause {}", debug_err(e)),
                YesNo::HellNo(e) => format!("HellNo {}", debug_err(e)),
            };
            eprintln!("[instance]   _{} {}: {what}", m.id, debug_candidate(tc, c));
        }
        if let YesNo::Yes(v, _) = &r {
            if let Ok(rv) = crate::reduce::reduce(tc, *v) {
                reducts.insert(*v, rv);
            }
        }
        // `localTCStateSaving`: the state goes back whatever happened —
        // except that upstream then `putTCPreservingStats`es the state of a
        // unique survivor.  Only the *last* candidate's state can still be
        // in place when the survivors are known, so when it said `Yes` and
        // every earlier one said `No`/`NoBecause` (it is then the only `Yes`,
        // hence the only survivor), its state is left standing and committed
        // below, instead of being rolled back and re-run by the caller.
        let last_alone = keep_unique
            && i + 1 == n
            && matches!(r, YesNo::Yes(..))
            && results.iter().all(|(_, r, _)| matches!(r, YesNo::No | YesNo::NoBecause(_)));
        if last_alone {
            pending = Some(mark);
        } else {
            tc.st.rollback(mark);
        }
        results.push((c.clone(), r, next_meta));
    }
    // `case [ err | (_, (HellNo err, _)) <- result ] of { err : _ -> throwError
    // err ; [] -> return () }`.  Rethrown *before* anything is filtered: a
    // depth-exhausted search must not be reported as "no candidate applied".
    // (No `HellNo` when a state is pending: every result is `No`, `NoBecause`
    // or the last one's `Yes`.)
    if let Some((_, r, _)) = results
        .iter()
        .find(|(_, r, _)| matches!(r, YesNo::HellNo(_)))
    {
        let YesNo::HellNo(e) = r else { unreachable!() };
        return Err(e.clone());
    }
    let bad: Vec<(Candidate, TCErr)> = results
        .iter()
        .filter_map(|(c, r, _)| match r {
            YesNo::NoBecause(e) => Some((c.clone(), e.clone())),
            _ => None,
        })
        .collect();
    // `overlap = flip all result \(c, (r, s)) -> case r of Yes _ False ->
    // False; _ -> True`.
    let overlap_ok = results
        .iter()
        .all(|(_, r, _)| !matches!(r, YesNo::Yes(_, false)));
    let yes: Vec<(Candidate, TermId, u64)> = results
        .into_iter()
        .filter_map(|(c, r, nm)| match r {
            YesNo::Yes(v, _) => Some((c, v, nm)),
            _ => None,
        })
        .collect();
    let kept = match drop_same_candidates(tc, m, t, overlap_ok, yes, &reducts) {
        Ok(k) => k,
        Err(e) => {
            if let Some(mark) = pending {
                tc.st.rollback(mark);
            }
            return Err(e);
        }
    };
    // `[(c, v, s)] -> ([], [(c, v)]) <$ putTCPreservingStats s`: a unique
    // survivor is reported with *no* bad candidates.
    if kept.len() == 1 {
        let (c, v, _) = kept.into_iter().next().unwrap();
        let committed = match pending {
            Some(mark) => {
                tc.st.commit(mark);
                true
            }
            None => false,
        };
        return Ok(((Vec::new(), vec![(c, v)]), committed));
    }
    if let Some(mark) = pending {
        tc.st.rollback(mark);
    }
    let good: Vec<(Candidate, TermId)> = kept.into_iter().map(|(c, v, _)| (c, v)).collect();
    Ok(((bad, good), false))
}

/// `dropSameCandidates` (`InstanceArguments.hs:774`): resolve overlap, then
/// drop every candidate after the first whose solution is judgmentally equal
/// to the first one's.
///
/// `t` is the goal type, upstream's `a <- uncurry piApplyM =<< ((,) <$>
/// getMetaType m <*> getContextArgs)` — the meta's type at the current
/// context, which under `insidePi` is the peeled goal.
fn drop_same_candidates(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    overlap_ok: bool,
    cands: Vec<(Candidate, TermId, u64)>,
    reducts: &rustc_hash::FxHashMap<TermId, TermId>,
) -> TCM<Vec<(Candidate, TermId, u64)>> {
    // `rel <- getRelevance <$> lookupMetaModality m`.
    let irrelevant = common::is_irrelevant(&tc.st.meta(m).info.modality.relevance);
    // `cands <- resolveInstanceOverlap overlapOk rel fst3 cands0`.
    let cands = resolve_instance_overlap(tc, overlap_ok, cands)?;
    if cands.len() <= 1 {
        return Ok(cands);
    }
    // `cvd : _ | isIrrelevant rel -> return [cvd]`: "Meta is irrelevant so
    // any candidate will do."
    if irrelevant {
        return Ok(cands.into_iter().take(1).collect());
    }
    let mut it = cands.into_iter();
    let first = it.next().unwrap();
    // ```haskell
    // v <- localTCState do { putTC st ; reduce v }
    // if | freshMetas v -> return (cvd : vas)
    //    | otherwise    -> (cvd :) <$> dropWhileM equal vas
    // ```
    //
    // The reduct was taken in the winner's own state, before its rollback
    // (see [`filter_resetting_state`]).  Using the unreduced solution instead
    // kept candidates upstream drops: stdlib's `coerce` at
    // `Coercible (IO (Maybe String)) (IO (Maybe String))` has `coerce-IO
    // {{_inst}}` and `coerce-refl`, both `TrustMe`; the first mentions the
    // fresh instance meta only until it is reduced (System.Environment).
    // Without a reduct (its `reduce` failed) the unreduced term is used,
    // which mentions at least the fresh metas the reduct would.
    let v = reducts.get(&first.1).copied().unwrap_or(first.1);
    if has_fresh_metas(tc, v, first.2) {
        let mut out = vec![first];
        out.extend(it);
        return Ok(out);
    }
    // `dropWhileM equal`: stop at the first candidate that is *not* the same.
    //
    // ```haskell
    // equal (c, v', _)
    //     | isIncoherent c = return True   -- See 'sinkIncoherent'
    //     | freshMetas v'  = return False
    //     | otherwise      = pureBlockOrEqualTerm a v v' …
    // ```
    //
    // `pureBlockOrEqualTerm a v v'`, `Right True` only: a blocked comparison,
    // a rigid mismatch, and one that only succeeds by solving a meta or
    // adding a constraint (this port's `Pure::WouldBlock`, which upstream's
    // `ePureConversion` turns into a block) all keep the candidate.  Keeping
    // one is the safe direction — it can only leave an ambiguity reported.
    // `equal` compares the *reduced* winner against each other solution.
    let first_v = v;
    let mut out = vec![first.clone()];
    let mut dropping = true;
    for (c, v, nm) in it {
        if dropping {
            let equal = c.overlap == OverlapMode::Incoherent
                || (!has_fresh_metas(tc, v, nm)
                    && (v == first.1
                        || matches!(
                            crate::rules::lhs::unify::pure_block_or_equal_term(tc, t, first_v, v)?,
                            crate::rules::lhs::unify::Pure::Equal
                        )));
            if equal {
                continue;
            }
        }
        dropping = false;
        out.push((c, v, nm));
    }
    Ok(out)
}

/// `resolveInstanceOverlap` (`InstanceArguments.hs:634`): apply the overlap
/// rules to the candidates that survived checking.
///
/// ```haskell
/// wrapper
///   | all (isIncoherent . candidateOverlap . itemC) cands, (c:_) <- cands = pure [c]
///   | all ((== FieldOverlap) . candidateOverlap . itemC) cands, (c:_) <- cands = pure [c]
///   | all ((DefaultOverlap ==) . candidateOverlap . itemC) cands = pure cands
///   | not overlapOk = pure cands
///   | otherwise = sinkIncoherent . survivingCands <$> foldrM insert (OverlapState [] []) cands
/// ```
///
/// `insertNew` recurses over the old candidates and post-processes on the
/// way out; here it is a loop that records what each frame would prepend.
/// Every rule only ever *removes* candidates, and each removal is decided by
/// [`does_candidate_overlap`], which is the conversion checker on the two
/// candidates' types — so this is faithful exactly as far as `leq_type` is.
fn resolve_instance_overlap(
    tc: &mut Tc<'_>,
    overlap_ok: bool,
    cands: Vec<(Candidate, TermId, u64)>,
) -> TCM<Vec<(Candidate, TermId, u64)>> {
    if cands.is_empty() {
        return Ok(cands);
    }
    let all = |p: &dyn Fn(OverlapMode) -> bool| cands.iter().all(|(c, _, _)| p(c.overlap));
    if all(&|o| o == OverlapMode::FieldOverlap) {
        return Ok(cands.into_iter().take(1).collect());
    }
    if all(&|o| o == OverlapMode::Incoherent) {
        // "Choose the leftmost", where leftmost among global candidates is
        // `NameId` order ([`scope_defs`]): the module's name counter first,
        // the module hash second.  Within one module that is declaration
        // order here and upstream alike.  Across modules it compares two
        // modules' counters, which are upstream's own for a scope checker's
        // name (`primitive::reflection::upstream_name_id`, what
        // `primQNameLess` answers from) and this port's allocation order for
        // a type checker's.  A different answer is a different instance
        // chosen, silently, so the choice is refused when a candidate from
        // another module has a name whose `NameId` is not upstream's.
        if matches!(cands[0].0.kind, CandidateKind::GlobalCandidate(_)) {
            let ids: Vec<Option<common::NameId>> = cands
                .iter()
                .filter_map(|(c, _, _)| match c.kind {
                    CandidateKind::GlobalCandidate(q) => Some(
                        crate::primitive::reflection::upstream_name_id(tc.st.terms.qname(q)),
                    ),
                    CandidateKind::LocalCandidate => None,
                })
                .collect();
            let one_module = {
                let hs: Vec<_> = cands
                    .iter()
                    .filter_map(|(c, _, _)| match c.kind {
                        CandidateKind::GlobalCandidate(q) => Some(tc.st.terms.qname(q).name.id.1),
                        CandidateKind::LocalCandidate => None,
                    })
                    .collect();
                hs.iter().all(|h| *h == hs[0])
            };
            if !one_module && ids.iter().any(Option::is_none) {
                return Err(TCErr::NotImplemented(
                    "choosing the leftmost of several INCOHERENT instances from \
                     different modules, one of them named by the type checker \
                     (InstanceArguments.hs resolveInstanceOverlap; the order is \
                     upstream's NameId order, which this port reproduces for \
                     scope-checker names only)",
                ));
            }
        }
        return Ok(cands.into_iter().take(1).collect());
    }
    if all(&|o| o == OverlapMode::DefaultOverlap) || !overlap_ok {
        return Ok(cands);
    }
    // `foldrM insert (OverlapState [] []) cands`: the *last* candidate is
    // inserted first.
    type Item = (Candidate, TermId, u64);
    let mut surviving: Vec<Item> = Vec::new();
    let mut guards: Vec<Candidate> = Vec::new();
    for new_item in cands.into_iter().rev() {
        let new = new_item.0.clone();
        // `insert`: "If the new candidate is overridden by any of the guards,
        // we can ditch it immediately."
        let mut guarded = false;
        for g in &guards {
            if does_candidate_overlap(tc, g, &new)? {
                guarded = true;
                break;
            }
        }
        if guarded {
            continue;
        }
        // `insertNew oldState newItem oldItems`, unrolled.
        let olds = std::mem::take(&mut surviving);
        let mut kept_prefix: Vec<Item> = Vec::new();
        let mut extra_guards: Vec<Candidate> = Vec::new();
        let mut tail: Option<(Vec<Item>, Vec<Candidate>)> = None;
        for i in 0..olds.len() {
            let old = olds[i].0.clone();
            if does_candidate_overlap(tc, &new, &old)? {
                // `newold`: the new candidate overrides the old one, which is
                // dropped — and kept as a guard unless it was overlapping and
                // the new one is not.
                if !(!common::is_overlapping(&new.overlap) && common::is_overlapping(&old.overlap)) {
                    extra_guards.push(old);
                }
            } else if does_candidate_overlap(tc, &old, &new)? {
                // `oldnew`: the old candidate overrides the new one; stop.
                if common::is_overlapping(&old.overlap) || !common::is_overlapping(&new.overlap) {
                    tail = Some((olds[i..].to_vec(), guards.clone()));
                } else {
                    let mut alive = Vec::new();
                    for it in &olds[i..] {
                        if !does_candidate_overlap(tc, &new, &it.0)? {
                            alive.push(it.clone());
                        }
                    }
                    let mut g = vec![new.clone()];
                    g.extend(guards.iter().cloned());
                    tail = Some((alive, g));
                }
                break;
            } else {
                // `neither`: keep both.
                kept_prefix.push(olds[i].clone());
            }
        }
        // The base case: `insertNew oldState new [] = pure oldState{
        // survivingCands = [new] }`.
        let (tail_items, tail_guards) =
            tail.unwrap_or_else(|| (vec![new_item.clone()], guards.clone()));
        kept_prefix.extend(tail_items);
        extra_guards.extend(tail_guards);
        surviving = kept_prefix;
        guards = extra_guards;
    }
    // `sinkIncoherent`.
    let is_global = |c: &Candidate| matches!(c.kind, CandidateKind::GlobalCandidate(_));
    let (incoh, rest): (Vec<Item>, Vec<Item>) = surviving
        .iter()
        .cloned()
        .partition(|(c, _, _)| c.overlap == OverlapMode::Incoherent);
    if incoh.iter().all(|(c, _, _)| is_global(c)) {
        if rest.len() == 1 {
            return Ok(rest);
        }
        let mut out = rest;
        out.extend(incoh);
        return Ok(out);
    }
    Ok(surviving)
}

/// `doesCandidateOverlap new old` (`InstanceArguments.hs:494`).
///
/// ```haskell
/// doesCandidateOverlap new old = if isOverlapping new || isOverlappable old
///   then andM [ doesCandidateSpecialise new old
///             , fmap not (doesCandidateSpecialise old new) ]
///   else pure False
/// ```
fn does_candidate_overlap(tc: &mut Tc<'_>, new: &Candidate, old: &Candidate) -> TCM<bool> {
    if !(common::is_overlapping(&new.overlap) || common::is_overlappable(&old.overlap)) {
        return Ok(false);
    }
    Ok(does_candidate_specialise(tc, new, old)? && !does_candidate_specialise(tc, old, new)?)
}

/// `doesCandidateSpecialise c1 c2` (`InstanceArguments.hs:443`): is `c2`'s
/// type a substitution instance of `c1`'s?
///
/// ```haskell
/// wrap = flip catchError handle . localTCState
///      . locallyTCState stPostponeInstanceSearch (const True) . nowConsideringInstance
/// TelV tel t1 <- telView t1
/// addContext tel $ wrap $ do
///   (args, t2) <- implicitArgs (-1) (\h -> notVisible h) (raise (length tel) t2)
///   leqType t2 t1
///   pure True
/// ```
///
/// Any error is `False`.  `localTCState` is an unconditional rollback.
fn does_candidate_specialise(tc: &mut Tc<'_>, c1: &Candidate, c2: &Candidate) -> TCM<bool> {
    crate::stats::bump(crate::stats::Counter::CandidateSpecialise);
    let (tel, t1) = tele_view_reducing(tc, c1.ty, false)?;
    let n = tel.len() as u32;
    tc.add_context_tele(&tel.clone(), |tc| {
        let mark = tc.st.undo_mark();
        let r = with_postpone_instance_search(tc, |tc| {
            now_considering_instance(tc, |tc| -> TCM<()> {
                let rho = crate::substitute::raise_s(&mut tc.st.terms, n);
                let t2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, c2.ty);
                let (_, t2) = implicit_args(tc, t2)?;
                crate::conversion::leq_type(tc, t2, t1)
            })
        });
        tc.st.rollback(mark);
        match r {
            Ok(()) => Ok(true),
            // `hardFailure` is not consulted here upstream either: `handle`
            // turns every error into `False`.  Resource exhaustion is the
            // exception this port makes — it is not a verdict on the types,
            // and reading it as "not a specialisation" would keep a candidate
            // only by accident.  Keeping one is the safe direction anyway,
            // but the budget error is the more honest report.
            Err(e) if e.is_refusal() => Err(e),
            Err(_) => Ok(false),
        }
    })
}

/// `freshMetas`: does `v` mention a meta that did not exist before the
/// candidate check started?
fn has_fresh_metas(tc: &mut Tc<'_>, v: TermId, next_meta: u64) -> bool {
    let mut ms = Vec::new();
    crate::meta_vars::all_metas_in(tc, v, &mut ms);
    ms.iter().any(|m| m.id >= next_meta)
}

/// `runCandidateCheck` around `checkCandidateForMeta`, as the filter sees it.
///
/// `checkDepth` sits *outside* `runCandidateCheck` upstream, so a depth error
/// raised at this level escapes `mapM` in `filterResettingState` and aborts
/// the whole search; it is reported as `HellNo`, which the caller rethrows
/// before filtering — the same outcome.
fn run_candidate_check(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    c: &Candidate,
) -> YesNo {
    match check_candidate_for_meta(tc, m, t, c) {
        Ok(r) => r,
        Err(e) => YesNo::HellNo(e),
    }
}

/// `applyDroppingParameters` (`InstanceArguments.hs:1066`).
///
/// ```haskell
/// case t of
///   Con c ci [] -> do
///     Constructor {conPars = n, conData = d} <- theDef <$> getConInfo c
///     fv <- getDefFreeVars d
///     return $ Con c ci $ map Apply $ drop (n - fv) vs
///   _ -> fallback   -- t `apply` vs
/// ```
///
/// "To preserve the invariant that a constructor is not applied to its
/// parameter arguments": a constructor candidate's type quantifies over the
/// data type's own parameters, which `implicitArgs` fills, and which a
/// constructor term must not carry.
fn apply_dropping_parameters(tc: &mut Tc<'_>, t: TermId, vs: &[Elim]) -> TCM<TermId> {
    if let Term::Con(ch, ci, es) = tc.st.terms.view(t) {
        if tc.st.terms.elims(Tier::of(t.raw()), es).is_empty() {
            let c = tc.st.terms.con_head(ch).name;
            let Some(Defn::Constructor(cd)) = tc
                .st
                .def_id(c)
                .and_then(|i| tc.st.definition(i))
                .map(|d| d.the_def.clone())
            else {
                return impossible();
            };
            let data: QName = tc.st.terms.qname(cd.data_name).clone();
            let fv = crate::rules::decl::free_vars_to_apply(tc, &data)?.len() as u32;
            let drop = cd.n_pars.saturating_sub(fv) as usize;
            let rest: Vec<Elim> = vs.iter().skip(drop).copied().collect();
            return Ok(tc.st.terms.con(Tier::Scratch, ch, ci, &rest));
        }
    }
    Ok(crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, t, vs))
}

/// `hardFailure`: `InstanceSearchDepthExhausted` — plus the three errors that
/// are not *verdicts* at all and that upstream's `catchError` would never
/// see: this port's `__IMPOSSIBLE__` (a Haskell exception upstream, not a
/// `TCErr`), a refusal (`NotImplemented`), and resource exhaustion.
///
/// Swallowing any of them as "this candidate does not fit" turns a port gap
/// into a decision: with one other candidate it *resolves* the goal, and with
/// none it reports `[InstanceNoCandidate]` for a program `agda` accepts.  Both
/// were measured — an `Impossible` from a woken `UnBlock` during a candidate's
/// constraint pass read as `NoBecause`, and a correct program exited 42.
fn hard_failure(e: &TCErr) -> bool {
    match e {
        TCErr::TypeError(d) => matches!(
            d.kind,
            TypeError::InstanceSearchDepthExhausted | TypeError::Impossible(_)
        ),
        // A block is upstream's `patternViolation`, which `catchError` does
        // catch: the candidate is `No`.
        TCErr::PatternErr(_) => false,
        // Refusals, budgets, and the exception constructors.
        _ => true,
    }
}

/// `checkCandidateForMeta` (`InstanceArguments.hs:927`).
///
/// ```haskell
/// (args, t'') <- implicitArgs (-1) (\h -> notVisible h) t'
/// leqType t'' t
/// solveAwakeConstraints' True
/// v <- instantiateFull =<< (term `applyDroppingParameters` args)
/// ```
///
/// and its error classification (`runCandidateCheck = flip catchError handle .
/// nowConsideringInstance`):
///
/// * an error from `implicitArgs` or `leqType` — the candidate's head does
///   not fit — is upstream's plain `No`, which carries no error and is *not*
///   among the `bad` candidates `InstanceNoCandidate` reports;
/// * an error from the constraint pass or the instantiation is `NoBecause`
///   (the inner `flip catchError (return . NoBecause)`), and a goal whose only
///   non-`No` candidate failed that way rethrows its error;
/// * `InstanceSearchDepthExhausted` from either half is `HellNo`.
///
/// # Non-backtracking
///
/// The whole check runs under [`now_considering_instance`], so the
/// `FindInstance` constraints `implicitArgs` files for the candidate's own
/// `{{…}}` arguments are *not* searched by the `solveAwakeConstraints' True`
/// below: [`find_instance`] parks them on `neverUnblock`
/// (`canDropRecursiveInstance`), and they are woken only once the outer goal
/// has committed to a candidate (`wakeupInstanceConstraints`).  A candidate is
/// therefore accepted on its head alone, and one whose inner instance has no
/// solution still counts — which is what makes a goal with a second fitting
/// candidate *ambiguous* upstream rather than resolved.
///
/// # `overlapOk`
///
/// Upstream runs `leqType` in a fresh problem and calls the candidate safe for
/// overlap if no constraint left in it is blocked on a meta of the goal type.
/// Here it is safe only if `leqType` left no live constraint at all: a subset
/// of upstream's `True`s.  `overlapOk = False` only stops `OVERLAP*` pragmas
/// from discarding candidates, so the imprecision can only keep a candidate
/// upstream would have dropped — an ambiguity reported, never a choice made.
fn check_candidate_for_meta(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    c: &Candidate,
) -> TCM<YesNo> {
    let _ = m;
    check_depth(tc, |tc| {
        crate::stats::bump(crate::stats::Counter::CheckCandidate);
        Ok(now_considering_instance(tc, |tc| {
            let classify = |e: TCErr| if hard_failure(&e) { YesNo::HellNo(e) } else { YesNo::No };
            // `implicitArgs (-1) notVisible t'`.
            let (args, t2) = match implicit_args(tc, c.ty) {
                Ok(x) => x,
                Err(e) => return classify(e),
            };
            // `ifNoConstraints_`'s `newProblem` draws a problem id from
            // upstream's supply; this port tracks the comparison's
            // constraints by watermark instead, but draws the id all the
            // same, so that later problems number as upstream's
            // (`TCState::problem_number`).
            let _ = crate::constraints::fresh_problem(tc);
            let before = tc.st.constraint_watermark();
            if let Err(e) = crate::conversion::leq_type(tc, t2, t) {
                return classify(e);
            }
            let after = tc.st.constraint_watermark();
            // ```haskell
            // (cons, overlapOk) <- ifNoConstraints_ (leqType t'' t) (pure ([], True)) \pid -> do
            //   cons <- getConstraintsForProblem pid
            //   stealConstraints pid
            //   let blocking = foldMap (allBlockingMetas . constraintUnblocker) cons
            //       !ok = getAll $! allMetas (All . not . flip Set.member blocking) t
            //   pure (cons, ok)
            // ```
            //
            // The constraints `leqType` left are the live ones it added (ids
            // `before..after`); the goal is "safe for overlap" if none of them
            // is blocked on a meta of the goal type.
            let mut blocking: Vec<MetaId> = Vec::new();
            for i in before..after {
                let id = crate::monad::state::ConstraintId(i);
                if tc.st.constraint_is_live(id) {
                    tc.st.constraint(id).unblocker.blocking_metas(&mut blocking);
                }
            }
            let overlap_ok = if blocking.is_empty() {
                true
            } else {
                let tf = match crate::generalize::instantiate_full_ty(tc, t) {
                    Ok(x) => x,
                    Err(e) => return classify(e),
                };
                let mut goal_metas = Vec::new();
                tc.st.terms.force_deep(tf.term);
                crate::meta_vars::all_metas_in_ty(tc, tf, &mut goal_metas);
                !goal_metas.iter().any(|x| blocking.contains(x))
            };
            // `flip catchError (return . NoBecause) $ do …`.
            let inner = (|| -> TCM<TermId> {
                // "make a pass over constraints, to detect cases where some
                // are made unsolvable by the type comparison, but don't do
                // this for FindInstance's to prevent loops."
                crate::constraints::solve_awake_constraints(tc, true)?;
                let v = apply_dropping_parameters(tc, c.term, &args)?;
                // "We need instantiateFull here to remove 'local' metas": a
                // candidate's implicit arguments are metas this attempt created
                // and (usually) solved, and `dropSameCandidates`' `freshMetas`
                // guard refuses to compare a solution that still mentions one.
                // Without the full instantiation `foo {?ℓ}` with `?ℓ := lzero`
                // could never be recognised as the same as another candidate's
                // `foo {lzero}` (`test/Succeed/OverlapDupe`).  The solution
                // that is *committed* is still the winner's re-run.
                crate::generalize::instantiate_full(tc, v)
            })();
            match inner {
                Ok(v) => {
                    crate::stats::bump(crate::stats::Counter::CheckCandidateYes);
                    YesNo::Yes(v, overlap_ok)
                }
                Err(e) if hard_failure(&e) => YesNo::HellNo(e),
                Err(e) => YesNo::NoBecause(e),
            }
        }))
    })
}

/// `checkDepth`: `locallyTC eInstanceDepth succ`, with
/// `maxInstanceSearchDepth` as the bound.
fn check_depth<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let d = tc.env.cold.instance_depth;
    // `locallyTC eInstanceDepth succ`, then `when (d > maxDepth)`
    // (`InstanceArguments.hs:927-930`): the depth entered is `d + 1`.
    if d >= max_instance_search_depth(tc) {
        return crate::rules::type_error(tc, TypeError::InstanceSearchDepthExhausted);
    }
    // The other half of the budget: bytes.  `start` is the scratch watermark
    // the *outermost* search took, inherited down the nesting through
    // `ColdEnv`, so what is measured is the whole search's allocation and not
    // one level's.  See [`_MAX_INSTANCE_SEARCH_BYTES_HISTORY`].
    let start = match tc.env.cold.instance_scratch_start {
        Some(m) => m,
        None => tc.st.terms.scratch_mark(),
    };
    let held = tc.st.terms.scratch_bytes_since(start);
    if crate::mem_guard::Guard::new().exceeded(held, held) {
        // A budget upstream does not have: refused, not reported as
        // upstream's `InstanceSearchDepthExhausted` (see the constant).
        return Err(TCErr::NotImplemented(
            "an instance search near this process's memory limit \
             (the process memory limit; upstream bounds only the depth)",
        ));
    }
    tc.scoped(
        |e| {
            let c = std::rc::Rc::make_mut(&mut e.cold);
            c.instance_depth = d + 1;
            c.instance_scratch_start = Some(start);
        },
        k,
    )
}

/// `implicitArgs (-1) notVisible t` (`TypeChecking/Implicit.hs`): insert a
/// meta for every leading non-visible domain.
///
/// The *kind* of meta follows `newMetaArg`: an `Instance{}` domain gets an
/// instance meta (and therefore its own `FindInstance` constraint), everything
/// else a unification meta.  That is what makes recursive instances work, and
/// it is the same dispatch `rules::application`'s `inserted_meta` does.
pub(crate) fn implicit_args(tc: &mut Tc<'_>, mut t: Type) -> TCM<(Vec<Elim>, Type)> {
    let mut out = Vec::new();
    loop {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok((out, Type { sort: t.sort, term: head }));
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if common::visible(&h) {
            return Ok((out, Type { sort: t.sort, term: head }));
        }
        crate::rules::application::refuse_lock_dom(tc, dom)?;
        let a = crate::rules::term::dom_type(tc, dom);
        let (_, u) = crate::rules::application::inserted_meta(tc, dom, a, cod.name)?;
        out.push(Elim::Apply(info, u));
        t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u);
    }
}

/* -------------------------------------------------------------------------- */
/* isInstanceConstraint                                                       */
/* -------------------------------------------------------------------------- */

/// `isInstanceProblemConstraint` (`InstanceArguments.hs:1035`).
///
/// Upstream's comment: "Rather than just the instance constraints, these are
/// the constraints which could be suspended by being under
/// `nowConsideringInstances`, which also includes unquote constraints."
#[must_use]
pub fn is_instance_constraint(c: &Constraint) -> bool {
    matches!(
        c,
        Constraint::FindInstance { .. } | Constraint::UnquoteTactic { .. }
    )
}

/// `canDropRecursiveInstance` (`Monad/Constraints.hs:290`).
///
/// ```haskell
/// canDropRecursiveInstance =
///   and2M ((^. stConsideringInstance) <$> getTCState)
///         (not . optBacktrackingInstances <$> pragmaOptions)
/// ```
///
/// The second conjunct is [`PragmaOptions::backtracking_instances`]
/// (`--backtracking-instance-search`, alias `--overlapping-instances`).  With
/// it on, checking a candidate runs the nested searches its `{{…}}`
/// arguments file, and a candidate whose inner search fails is ruled out —
/// which is sound only because every candidate check runs under
/// [`filter_resetting_state`]'s unconditional rollback, so what one
/// candidate's nested search solved is never seen by the next.
/// `scripts/instance-options-oracle.sh` pins both sides of the flag
/// (`AccBacktrack` is `RejNoBacktrack` with the flag on).
///
/// [`PragmaOptions::backtracking_instances`]: crate::monad::options::PragmaOptions::backtracking_instances
///
/// **This is what makes instance search non-backtracking**, and it was
/// missing: without it, checking a candidate ran the nested instance searches
/// its `{{…}}` arguments file (`solveAwakeConstraints' True` in
/// `checkCandidateForMeta`), so a candidate whose *inner* instance has no
/// solution was ruled out — and a goal upstream calls ambiguous (two
/// candidates whose heads both fit, "(stuck)") was resolved to the other one.
/// `scripts/instance-oracle.sh`'s `RejNoBacktrack` is that program; it exited
/// 0 here.
fn can_drop_recursive_instance(tc: &Tc<'_>) -> bool {
    tc.st.flag(crate::monad::state::StateFlag::ConsideringInstance)
        && !tc.st.pragma_options().backtracking_instances
}

/// `shouldPostponeInstanceSearch` (`Monad/Constraints.hs:295`):
/// `canDropRecursiveInstance `or2M` stPostponeInstanceSearch`.
///
/// `stPostponeInstanceSearch` is *state* (`Monad/Base.hs`), here
/// [`StateFlag::PostponeInstanceSearch`], and it has to be.  It was an
/// environment flag, and an environment is replaced wherever a closure is
/// re-entered: an application checked there ended its own region with the
/// flag off, while the application around it was still being checked, and
/// flushed that one's held instance goals (1lab `Data.Partial.Total`,
/// `H-Level-↯⁺`: `hlevel 1` and `hlevel (2 + n)` were tried, and their
/// candidates narrowed by the overlap rules, before their types were known).
///
/// [`StateFlag::PostponeInstanceSearch`]: crate::monad::state::StateFlag::PostponeInstanceSearch
fn should_postpone_instance_search(tc: &Tc<'_>) -> bool {
    can_drop_recursive_instance(tc)
        || tc.st.flag(crate::monad::state::StateFlag::PostponeInstanceSearch)
}

/// `locallyTCState stPostponeInstanceSearch (const True)`.  Restored on
/// every exit, as [`now_considering_instance`] is.
fn with_postpone_instance_search<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    use crate::monad::state::StateFlag;
    let old = tc.st.flag(StateFlag::PostponeInstanceSearch);
    tc.st.set_flag(StateFlag::PostponeInstanceSearch, true);
    let r = k(tc);
    tc.st.set_flag(StateFlag::PostponeInstanceSearch, old);
    r
}

/// `nowConsideringInstance = locallyTCState stConsideringInstance (const
/// True)` (`InstanceArguments.hs:1027`).
///
/// Restored explicitly on every exit: `set_flag` is journalled, but this
/// bracket also runs around the *committed* re-check of the winner, whose
/// journal is kept.
fn now_considering_instance<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    use crate::monad::state::StateFlag;
    let old = tc.st.flag(StateFlag::ConsideringInstance);
    tc.st.set_flag(StateFlag::ConsideringInstance, true);
    let r = k(tc);
    tc.st.set_flag(StateFlag::ConsideringInstance, old);
    r
}

/// `postponeInstanceConstraints` (`InstanceArguments.hs:1055`).
///
/// ```haskell
/// postponeInstanceConstraints m =
///   locallyTCState stPostponeInstanceSearch (const True) m <* wakeupInstanceConstraints
/// ```
///
/// **This is not an optimisation.**  Without it an instance meta is searched
/// for the instant *any* meta in the same application is assigned — `assign`
/// calls `wakeupConstraints`, which drains the awake queue, and the
/// `FindInstance` filed by `newInstanceMetaCtx` is on that queue from birth.
/// The goal type is then still `Cls ?A` with `?A` unsolved, every instance of
/// `Cls` unifies with it, and the search parks on a spurious ambiguity that
/// nothing can ever resolve.  Wrapping the application is what makes
/// `w = meth (cons true nil)` work.
///
/// Note the `<*`: the flush runs *after* the flag is restored, so a nested
/// application's flush is a no-op (the outer flag is still set) and exactly
/// one flush happens, at the outermost `checkApplication`.
pub fn postpone_instance_constraints<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let r = with_postpone_instance_search(tc, k);
    // `<*` short-circuits on a `throwError`, so a failing body skips the
    // flush.  Match that: the `?` is before the flush, not after.
    let r = r?;
    wakeup_instance_constraints(tc)?;
    Ok(r)
}

/// `wakeupInstanceConstraints` (`InstanceArguments.hs:1046`).
///
/// ```haskell
/// wakeupInstanceConstraints = unlessM shouldPostponeInstanceSearch $ do
///   wakeConstraints (wakeUpWhen_ isInstanceProblemConstraint)
///   solveAwakeInstanceConstraints
/// ```
///
/// The `unlessM` is what makes nesting cheap: an inner
/// [`postpone_instance_constraints`] finds the flag still set and does
/// nothing.
pub fn wakeup_instance_constraints(tc: &mut Tc<'_>) -> TCM<()> {
    if instance_debug() {
        eprintln!("[instance] wakeupInstanceConstraints (postponed: {})", should_postpone_instance_search(tc));
    }
    if should_postpone_instance_search(tc) {
        return Ok(());
    }
    tc.st.wake_constraints_where(is_instance_constraint);
    // `solveAwakeInstanceConstraints = solveSomeAwakeConstraints
    // isInstanceProblemConstraint False` (`InstanceArguments.hs:1047`): only
    // the instance ones.  An ordinary constraint that an instance solution
    // wakes stays awake until the next `solveAwakeConstraints`, so it runs
    // with every instance constraint of the application attempted.  Draining
    // the whole queue here ran it between two instance solutions.
    crate::constraints::solve_some_awake_constraints(tc, is_instance_constraint, false)
}

/// `flushInstanceConstraints` (`InstanceArguments.hs:1056`):
/// `locallyTCState stInstanceHack (const True) $ wakeupInstanceConstraints`.
pub fn flush_instance_constraints(tc: &mut Tc<'_>) -> TCM<()> {
    with_instance_hack(tc, wakeup_instance_constraints)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;
    use crate::syntax_internal::Univ;

    /// `isInstanceProblemConstraint`: the two constructors upstream names, and
    /// nothing else.
    ///
    /// The set is load-bearing rather than cosmetic: it is what
    /// [`wakeup_instance_constraints`] wakes, and waking a *conversion*
    /// constraint parked on `neverUnblock` would resurrect a rejection the
    /// solver has already decided.
    #[test]
    fn only_instance_and_unquote_constraints_are_instance_constraints() {
        let mut st = TCState::new();
        let m = agda_syntax::common::MetaId::new(
            0,
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        );
        assert!(is_instance_constraint(&Constraint::FindInstance {
            meta: m,
            candidates: None,
            vars: crate::monad::state::SavedVars::default(),
            scope: crate::monad::state::SavedScope::default(),
        }));
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let u = st.terms.sort_term(Tier::Persistent, s);
        let p = st.terms.promote(u);
        assert!(is_instance_constraint(&Constraint::UnquoteTactic {
            tac: p,
            hole: p,
            goal: st.terms.promote_ty(crate::syntax_internal::Type { sort: s, term: u }),
            vars: crate::monad::state::SavedVars::default(),
            scope: crate::monad::state::SavedScope::default(),
            cold: crate::monad::state::SavedCold(std::rc::Rc::new(Default::default())),
        }));
        assert!(!is_instance_constraint(&Constraint::UnBlock(m)));
        assert!(!is_instance_constraint(&Constraint::CheckMetaInst(m)));
        assert!(!is_instance_constraint(&Constraint::HasBiggerSort(p)));
    }

    /// A head the signature does not know is treated as **reducible**, i.e.
    /// refused.
    ///
    /// The conservative direction, and it has to be: [`head_is_reducible`]
    /// gates whether an instance goes into `sigInstances` at all, and a head
    /// wrongly called rigid is an instance filed under a class it does not
    /// belong to — invisible at the goal it should have matched and *visible*
    /// at one it should not.  `test/Fail/Issue7486.agda` is that bug, and it
    /// reached exit 0 here.
    #[test]
    fn an_unknown_head_is_treated_as_reducible() {
        let mut st = TCState::new();
        let tc = crate::monad::base::Tc::new(&mut st);
        assert!(
            head_is_reducible(&tc, QNameId(12345)),
            "a head with no Definition must be refused, not assumed rigid"
        );
    }
}
