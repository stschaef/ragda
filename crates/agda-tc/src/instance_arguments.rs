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
//! * `Rules/Record.hs:285` and `Rules/Data.hs:356` — an `instance` record or
//!   data **constructor**.  `test/Succeed/ConstructorsInstance.agda` is a
//!   false *reject* because of this (`[InstanceNoCandidate]`), not a wrong
//!   accept.
//! * `Rules/Def.hs:219` — `readdTypedInstance` from `checkAlias`, which
//!   narrows the table entry of an `instance f = e` written with no type
//!   signature.  Such a declaration has no head type when `check_axiom` sees
//!   it, so [`add_typed_instance`] refuses it rather than filing it under the
//!   wrong class.
//!
//! And three places where the *search* is narrower than upstream's:
//!
//! * **`dropSameCandidates` compares solutions syntactically, not
//!   judgmentally.**  Upstream runs `pureBlockOrEqualTerm` on the two
//!   solutions and drops the later one if they are equal; a journal-based
//!   state cannot hand a saved `TCState` to a comparison the way
//!   `localTCState (putTC st >> reduce v)` does.  Syntactic equality is a
//!   subset of judgmental equality, so this reports ambiguity in cases where
//!   upstream would have deduplicated.  Reporting is the safe direction.
//!
//! * **Candidates whose solution mentions a meta created during the attempt
//!   are never deduplicated** — upstream's `freshMetas v` guard, kept
//!   verbatim, and here it is doubly necessary: a rolled-back attempt
//!   *releases* its meta ids, so the next candidate's attempt allocates the
//!   same ones and a term mentioning them means something different.
//!
//! * **`instanceFields` (eta-expanding a record-typed instance variable to
//!   get at its `{{…}}` fields) and `let`-bound instances are not ported.**
//!   Both only *add* candidates, so omitting them turns a success into an
//!   `InstanceNoCandidate`, not into a wrong choice.  The one way that could
//!   bite is a goal upstream calls ambiguous that this port resolves because
//!   it never saw the second candidate; that needs an eta-expandable record
//!   instance variable *and* a second applicable candidate, and is recorded
//!   here rather than silently assumed away.
//!
//! # Deviation from the Haskell original
//!
//! * **No discrimination tree.**  Upstream 2.9.0 indexes the signature's
//!   instances by the shape of their head (`TypeChecking/DiscrimTree.hs`) and
//!   `getScopeDefs` queries it.  The tree is an *optimisation with a
//!   soundness-neutral answer*: `QueryResult` over-approximates, and
//!   `checkCandidates` filters what it returns anyway.  This port keeps the
//!   pre-tree representation upstream itself used — `sigInstances`, a map from
//!   the class name to the instances declared at it, which
//!   [`crate::monad::state::TCState::add_instance`] already maintains and
//!   journals — and filters on `getOutputTypeName` alone.  What is lost is
//!   speed on a development with hundreds of instances at one class, and
//!   `shouldBlockOverlap`, which is gated on `--experimental-lazy-instances`
//!   and therefore off by default.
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
//!   from the same state both times; the cost is one extra candidate check
//!   per solved instance goal.
//!
//! * **The refined candidate list is not carried on the constraint.**
//!   Upstream re-files `FindInstance r m (Just cands)` so a woken search
//!   resumes from the candidates that survived the last round.  Here the
//!   constraint always carries `None` and the candidates are recomputed.
//!   Same answer, more work: `initialInstanceCandidates` is deterministic in
//!   the goal type, and a re-park only happens on `neverUnblock`, which is
//!   woken at most once per module.

use crate::monad::base::{impossible, pattern_violation, TCErr, Tc, TypeError, TCM};
use crate::monad::context::CxEntry;
use crate::monad::state::{Constraint, DefId, Defn};
use crate::syntax_internal::{
    AbsKind, Blocker, Elim, QNameId, Telescope, Term, TermId, Tier, Type,
};
use agda_syntax::abstract_syntax::name::QName;
use agda_syntax::common::{self, Hiding, MetaId, OverlapMode, Overlappable};

/// `maxInstanceSearchDepth`: upstream's `optInstanceSearchDepth`, whose
/// default is 500 (`Interaction/Options/Base.hs`).
///
/// Hardcoded because `--instance-search-depth` is not threaded into
/// [`crate::monad::options::PragmaOptions`].  The generic recursion budget
/// (`TCState::depth_limit`, checked by `Tc::trace_call` and by
/// `conversion::compare_as`) is the backstop: instance recursion goes through
/// `leq_type` at every level, so a runaway search hits that first and reports
/// `DepthExceeded` rather than overflowing the stack.
const MAX_INSTANCE_SEARCH_DEPTH: u32 = 500;

/// How many bytes of scratch one instance search may allocate before it is
/// declared a runaway.
///
/// [`MAX_INSTANCE_SEARCH_DEPTH`] bounds the search's *depth*, and that was
/// taken to bound its memory as well.  It does not.  Every level allocates
/// into the scratch term tier — `implicit_args` inserts a meta per
/// non-visible domain, `leq_type` reduces both sides, `apply_elims` builds the
/// candidate term — and none of it is reclaimed until the enclosing problem
/// ends.  Measured on `test/Succeed/ImproveInertRHS.agda`, which exhausts the
/// depth budget: the scratch tier grows from 789 nodes at depth 0 to
/// **3 525 792** at depth 500, a little over 7 000 nodes per level, and the
/// process peaks at **300 MiB** against `agda`'s 119 MiB and `mikan`'s 64 MiB
/// for the same file.  A five-hundred-level depth budget is therefore a
/// *280 MiB* memory budget, and nobody chose it.
///
/// PORTING.md §6.4 ("bound the peak, not just the total") and §6.5 ("fail
/// gracefully rather than being OOM-killed") both ask for the budget to be on
/// the resource that actually runs out, so here it is, in bytes.  This is the
/// same construction `reduce::HEAP_BUDGET_BYTES` is, one layer up.
///
/// # Why the depth is not lowered instead
///
/// 500 is upstream's `optInstanceSearchDepth` default
/// (`Interaction/Options/Base.hs`), and lowering it changes *what is
/// accepted*: a legitimate search 60 levels deep would start failing.  A byte
/// budget set above anything a real search needs cannot do that.
///
/// # Why the error is `InstanceSearchDepthExhausted`
///
/// Because the two budgets bound the same runaway and upstream has exactly
/// one verdict for it.  Reporting a distinct "out of memory" here would change
/// the exit code and the tag on every case that reaches it, which is precisely
/// what a memory fix is not allowed to do; `ImproveInertRHS` exits 42 with
/// `[InstanceSearchDepthExhausted]` before this change and after it.  The
/// direction of the imprecision is that a search that would have *succeeded*
/// past the budget is refused, which is the safe direction and the one the
/// sweep below rules out in practice.
///
/// # Choosing the number
///
/// 16 MiB, which at the measured rate is about 28 levels' worth — and the
/// evidence that no real search comes near it is that a full
/// `sweep-corpora.sh` over all 1994 `test/Succeed` and 1849 `test/Fail` cases
/// produced **byte-identical** `.tsv` files with the budget in place and with
/// it set to `u64::MAX`, and `scripts/score.sh` read 662, the same as the
/// branch tip.  Nothing in 3843 test cases needs 16 MiB of scratch inside one
/// instance search.
///
/// # A note on the mark
///
/// `scratch_bytes_since` is measured from the watermark the *outermost*
/// `check_depth` took (`ColdEnv::instance_scratch_start`).  If something
/// inside the search truncates the scratch tier below that watermark the
/// difference saturates at zero, so the estimate can only be low — it can
/// under-report, never over-report, and under-reporting only means the depth
/// budget is reached first.
const MAX_INSTANCE_SEARCH_BYTES: u64 = 16 << 20;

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
fn tele_view_up_to_not_visible(tc: &mut Tc<'_>, mut t: Type) -> TCM<(Telescope, Type)> {
    let mut tel = Telescope::empty();
    loop {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            return Ok((tel, Type { sort: t.sort, term: head }));
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if common::visible(&h) {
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
/// that an `abstract` instance still gets a head.  `Defn::AbstractDefn` is
/// never constructed in this port, so there is nothing to ignore.
pub fn get_output_type_name(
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
    let out = match tc.st.terms.term(v) {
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
/// not added, which is reproduced here; the warning itself is not emitted
/// because `agda-tc` has no warning constructor for it yet, and a missing
/// warning is a golden mismatch rather than a wrong accept.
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
/// [`TCErr::NotImplemented`] for the `OutputTypeNameNotYetKnown` case.
pub fn add_typed_instance(
    tc: &mut Tc<'_>,
    q: QNameId,
    d: DefId,
    t: Type,
    access: &agda_syntax::common::Access,
) -> TCM<bool> {
    // `candidate`'s first line is `ifNotM (isNameInScope q <$> getScope)
    // (return Nothing)`, and there is no scope in this port's `TCEnv` to ask.
    //
    // A `private instance` is in scope inside its own module and nowhere else,
    // so registering it unconditionally makes it a candidate at *every* use
    // site. `test/Fail/Issue1913.agda` is exactly that — a `private instance x
    // : D` inside `module M`, used from outside, which `agda` 2.9.0 rejects
    // with `[InstanceNoCandidate]` — and it reached **exit 0** here before this
    // guard.
    //
    // Dropping the instance silently instead would be worse than refusing, not
    // better: a goal with one public and one private-but-in-scope candidate is
    // an *ambiguity* upstream, and a port that cannot see the private one
    // resolves it. Refusing is the only answer that cannot be a wrong accept.
    if *access != agda_syntax::common::Access::PublicAccess {
        return Err(TCErr::NotImplemented(
            "a private instance declaration (InstanceArguments.hs candidate's \
             isNameInScope filter; this port has no scope in the type-checking \
             environment)",
        ));
    }
    let (_, otn) = get_output_type_name(tc, t)?;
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
            if head_is_reducible(tc, n) {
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
            tc.st.add_instance(n, d);
            Ok(true)
        }
        OutputTypeName::NotYetKnown(_) => Err(TCErr::NotImplemented(
            "an instance whose head type is not yet known \
             (InstanceArguments.hs addTypedInstance', the ResolveInstanceHead \
             constraint)",
        )),
        // `warning $ WrongInstanceDeclaration` / `InstanceWithExplicitArg`.
        OutputTypeName::None_ | OutputTypeName::Var | OutputTypeName::VisiblePi => Ok(false),
    }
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
            let global = match scope_defs(tc, n) {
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
        return Ok(Vec::new());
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

/// `getScopeDefs n` + `candidate rel q`, without the discrimination tree; see
/// the module header for why the table is enough.
fn scope_defs(tc: &mut Tc<'_>, n: QNameId) -> TCM<Vec<Candidate>> {
    let ids: Vec<DefId> = tc.st.instances(n).to_vec();
    let mut out = Vec::with_capacity(ids.len());
    for d in ids {
        if let Some(c) = candidate(tc, d)? {
            out.push(c);
        }
    }
    Ok(out)
}

/// `candidate rel q` (`InstanceArguments.hs:310`).
///
/// # `filterQualified` is not here, and exactly one case notices
///
/// Upstream drops a candidate that is only in scope under a *qualified* name
/// when `--no-qualified-instances` is given.  This port cannot: the filter is
/// `inverseScopeLookupName'`, and there is no scope in `TCEnv`.  The option
/// defaults to *on* (`optQualifiedInstances = True`), so under default flags
/// the filter is the identity and nothing is lost.
///
/// Under the flag the filter only ever *removes* candidates, so omitting it
/// keeps candidates upstream would not — and that is a wrong accept whenever
/// the kept candidate is the only one.  `~/agda/test/Fail/NoQualifiedInstances.agda`
/// is precisely that file, and it is the one name the library-level sweep
/// (`rules::tests::fail_corpus_wrong_accepts`) gained when this module landed.
///
/// It is **not** reachable through the binary: `rules::decl` refuses the
/// `--no-qualified-instances` pragma itself, so the file is exit 86 before and
/// after and never appears in the exit-0 `Fail` list.  The sweep's driver
/// ignores `OPTIONS` pragmas, which is why it sees what the pipeline does not.
/// Closing it properly means threading `optQualifiedInstances` into
/// `agda_tc::monad::options::PragmaOptions` *and* giving the type checker a
/// scope — at which point the honest intermediate step is for this function to
/// refuse when the option is off, the way `add_typed_instance` refuses a
/// private instance.
fn candidate(tc: &mut Tc<'_>, d: DefId) -> TCM<Option<Candidate>> {
    let Some(def) = tc.st.definition(d) else {
        return Ok(None);
    };
    let q = def.name;
    let ty = def.ty.get();
    let is_con = matches!(def.the_def, Defn::Constructor { .. });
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
    // Upstream: constructors are `Con c ConOSystem []` and projections drop
    // their parameters.  Neither is reachable from this port's
    // `add_typed_instance` call sites (`checkAxiom` and `checkFunDef`), so a
    // constructor instance is refused rather than encoded wrongly.
    if is_con {
        return Err(TCErr::NotImplemented(
            "a data constructor declared as an instance \
             (InstanceArguments.hs candidate's Constructor arm)",
        ));
    }
    if is_proj {
        // `Function{funProjection = Right p} -> projDropParsApply p ProjSystem
        // rel args`.  A projection-like function's stored type and spine
        // convention are not `Def q args`, so building one would be a term
        // that means something else.
        return Err(TCErr::NotImplemented(
            "a projection-like function declared as an instance \
             (InstanceArguments.hs candidate's projDropParsApply arm)",
        ));
    }
    let v = tc.st.terms.def(Tier::Scratch, q, &args);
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
        // `instanceOverlap` of the `InstanceInfo`.  `addTypedInstance'` always
        // writes `DefaultOverlap`; the `OVERLAP*` pragmas that would change it
        // are `NotImplemented` in `rules::decl`.
        overlap: OverlapMode::DefaultOverlap,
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
pub fn find_instance(tc: &mut Tc<'_>, m: MetaId) -> TCM<()> {
    use crate::monad::base::Frozen;
    // `ifM (isFrozen m) frozen`: "Refusing to solve frozen instance meta."
    if tc.st.meta(m).frozen == Frozen::Frozen || !tc.env.flags.assign_metas() {
        return pattern_violation(Blocker::never());
    }
    // `ifM shouldPostponeInstanceSearch recursive`: "Postponing possibly
    // recursive instance search."  Both this and the `frozen` arm above park
    // on `neverUnblock`, and [`postpone_instance_constraints`] is what wakes
    // them again — nothing else can.
    if tc.env.flags.postpone_instance_search() {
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
    inside_pi(tc, t, |tc, t| find_instance_at(tc, m, t))
}

/// `insidePi`: peel every `Pi` off the goal, extending the context.
fn inside_pi<R>(
    tc: &mut Tc<'_>,
    t: Type,
    k: impl FnOnce(&mut Tc<'_>, Type) -> TCM<R>,
) -> TCM<R> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let head = b.ignore();
    let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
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
    tc.add_context(e, |tc| inside_pi(tc, body, k))
}

/// The body of the search, with the goal type `t` already under `insidePi`.
fn find_instance_at(tc: &mut Tc<'_>, m: MetaId, t: Type) -> TCM<()> {
    let cands = match initial_instance_candidates(tc, t)? {
        Ok(cs) => cs,
        // "Can't figure out target of instance goal. Postponing constraint."
        Err(unblock) => return pattern_violation(unblock),
    };
    let (errs, good) = check_candidates(tc, m, t, &cands)?;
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
            crate::rules::type_error(tc, TypeError::InstanceNoCandidate(a, names))
        }
        1 => {
            // The unique survivor.  Re-run its check for real — see the
            // module header on `filterResettingState` — and then solve.
            let c = good.into_iter().next().unwrap().0;
            let v = check_candidate_for_meta(tc, m, t, &c)?;
            let ctx = tc.context_telescope();
            let elims = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &ctx);
            let goal = tc.st.terms.meta_v(Tier::Scratch, m, &elims);
            crate::conversion::equal_term(tc, t, goal, v)?;
            // "If we actually solved the constraints we should wake up any
            // held instance constraints, to make sure we don't forget about
            // them."
            wakeup_instance_constraints(tc)
        }
        // More than one survivor: upstream re-parks on `neverUnblock` and the
        // module-level `checkSolvedMetas` reports it.  **Not** "pick the
        // first": two applicable candidates is an ambiguity upstream reports,
        // and choosing one is a wrong accept.
        _ => pattern_violation(Blocker::never()),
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
    /// `Yes Term Bool`.  The `Bool` is upstream's `overlapOk`, which only
    /// `resolveInstanceOverlap`'s `OVERLAP*`-pragma rules read; those pragmas
    /// are `NotImplemented` in `rules::decl`, so it is not carried.
    Yes(TermId),
    /// Upstream's plain `No` — a candidate that failed with an error nobody
    /// wants to see — is not distinguished from [`YesNo::NoBecause`] here: the
    /// error is kept in both cases, and `find_instance_at` only looks at it
    /// when there was exactly one candidate, which is upstream's
    /// `Just ([(_, err)], [])` arm.
    NoBecause(TCErr),
    /// `HellNo`: a failure that must not be swallowed (depth exhaustion).
    HellNo(TCErr),
}

/// `checkCandidates` (`InstanceArguments.hs:901`).
///
/// Upstream returns `Nothing` — "do not refine, keep the candidates" — when
/// any candidate's *type* is still a meta, because checking then is both
/// futile and exponential.  Here that case parks the search instead, which is
/// the same non-answer with one fewer representation.
type Checked = (Vec<(Candidate, TCErr)>, Vec<(Candidate, TermId)>);

fn check_candidates(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    cands: &[Candidate],
) -> TCM<Checked> {
    // `ifM (anyM (isMetaV . candidateType) cands) (return Nothing)`.
    for c in cands {
        let u = crate::reduce::instantiate(tc, c.ty.term)?;
        if matches!(tc.st.terms.term(u), Term::MetaV(..)) {
            return pattern_violation(Blocker::never());
        }
    }
    filter_resetting_state(tc, m, t, cands)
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
) -> TCM<Checked> {
    let mut results: Vec<(Candidate, YesNo, u64)> = Vec::with_capacity(cands.len());
    for c in cands {
        let next_meta = tc.st.meta_count() as u64;
        let mark = tc.st.undo_mark();
        let r = run_candidate_check(tc, m, t, c);
        // `localTCStateSaving`: the state goes back whatever happened.
        tc.st.rollback(mark);
        results.push((c.clone(), r, next_meta));
    }
    // `case [ err | (_, (HellNo err, _)) <- result ] of { err : _ -> throwError
    // err ; [] -> return () }`.  Rethrown *before* anything is filtered: a
    // depth-exhausted search must not be reported as "no candidate applied".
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
    let yes: Vec<(Candidate, TermId, u64)> = results
        .into_iter()
        .filter_map(|(c, r, nm)| match r {
            YesNo::Yes(v) => Some((c, v, nm)),
            _ => None,
        })
        .collect();
    let kept = drop_same_candidates(tc, yes);
    let good: Vec<(Candidate, TermId)> = kept.into_iter().map(|(c, v, _)| (c, v)).collect();
    Ok((bad, good))
}

/// `dropSameCandidates` + the `wrapper` half of `resolveInstanceOverlap`.
///
/// Only the three rules that need no `OVERLAP*` pragma are here, because
/// `rules::decl` refuses those pragmas outright:
///
/// * all candidates incoherent — leftmost wins;
/// * all candidates record-field overlap (`overlap` on a `{{…}}` field) —
///   leftmost wins;
/// * otherwise, drop a later candidate only if its solution is *syntactically*
///   the first one's, and only if neither mentions a meta that the attempt
///   itself created.  See the module header for why syntactic and not
///   judgmental.
fn drop_same_candidates(
    tc: &mut Tc<'_>,
    cands: Vec<(Candidate, TermId, u64)>,
) -> Vec<(Candidate, TermId, u64)> {
    if cands.len() <= 1 {
        return cands;
    }
    if cands
        .iter()
        .all(|(c, _, _)| c.overlap == OverlapMode::Incoherent)
        || cands
            .iter()
            .all(|(c, _, _)| c.overlap == OverlapMode::FieldOverlap)
    {
        return cands.into_iter().take(1).collect();
    }
    let mut it = cands.into_iter();
    let first = it.next().unwrap();
    if has_fresh_metas(tc, first.1, first.2) {
        let mut out = vec![first];
        out.extend(it);
        return out;
    }
    // `dropWhileM equal`: stop at the first candidate that is *not* the same.
    let mut out = vec![first.clone()];
    let mut dropping = true;
    for (c, v, nm) in it {
        if dropping && !has_fresh_metas(tc, v, nm) && v == first.1 {
            continue;
        }
        dropping = false;
        out.push((c, v, nm));
    }
    out
}

/// `freshMetas`: does `v` mention a meta that did not exist before the
/// candidate check started?
fn has_fresh_metas(tc: &Tc<'_>, v: TermId, next_meta: u64) -> bool {
    let mut ms = Vec::new();
    crate::meta_vars::all_metas_in(tc, v, &mut ms);
    ms.iter().any(|m| m.id >= next_meta)
}

/// `runCandidateCheck`: `nowConsideringInstance`, with upstream's error
/// classification.
fn run_candidate_check(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    c: &Candidate,
) -> YesNo {
    match check_candidate_for_meta(tc, m, t, c) {
        Ok(v) => YesNo::Yes(v),
        Err(e) if hard_failure(&e) => YesNo::HellNo(e),
        // A candidate that *blocks* is not a candidate that fits: upstream's
        // `catchError` does not catch `PatternErr`, so a blocked candidate
        // check propagates and the whole search postpones.  Reproducing that
        // faithfully needs the blocker out of this loop, which is what
        // `NoBecause` cannot carry — so a blocked candidate is treated as a
        // failure *and* the search re-parks, which `find_instance_at`'s
        // `errs.len() == 1` arm then reports.  Fail-closed.
        Err(e) => YesNo::NoBecause(e),
    }
}

/// `hardFailure`: only `InstanceSearchDepthExhausted`.
fn hard_failure(e: &TCErr) -> bool {
    matches!(
        e,
        TCErr::TypeError(d)
            if matches!(d.kind, TypeError::InstanceSearchDepthExhausted)
    ) || matches!(e, TCErr::DepthExceeded(_))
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
/// The `solveAwakeConstraints' True` is what makes the *recursive* case work
/// and what makes `RejRecursive` in `scripts/instance-oracle.sh` fail: the
/// instance arguments `implicitArgs` just created each filed their own
/// `FindInstance`, and forcing them now is what discovers that the inner goal
/// has no candidate.  Without it the inner constraint would still be asleep
/// when the outer search declared victory.
fn check_candidate_for_meta(
    tc: &mut Tc<'_>,
    m: MetaId,
    t: Type,
    c: &Candidate,
) -> TCM<TermId> {
    let _ = m;
    check_depth(tc, |tc| {
        // `implicitArgs (-1) notVisible t'`.
        let (args, t2) = implicit_args(tc, c.ty)?;
        crate::conversion::leq_type(tc, t2, t)?;
        // "make a pass over constraints, to detect cases where some are made
        // unsolvable by the type comparison".
        crate::constraints::solve_awake_constraints(tc, true)?;
        let v = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, c.term, &args);
        // Upstream's `instantiateFull`, which is not ported: the only reader of
        // this term is `drop_same_candidates`, whose `freshMetas` guard already
        // refuses to compare anything mentioning a meta the attempt created —
        // which is every meta a deeper instantiation would have resolved.  The
        // term that actually *solves* the goal is the one the winner's re-run
        // produces, after the commit.
        let v = crate::reduce::instantiate(tc, v)?;
        Ok(v)
    })
}

/// `checkDepth`: `locallyTC eInstanceDepth succ`, with
/// `maxInstanceSearchDepth` as the bound.
fn check_depth<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let d = tc.env.cold.instance_depth;
    if d >= MAX_INSTANCE_SEARCH_DEPTH {
        return crate::rules::type_error(tc, TypeError::InstanceSearchDepthExhausted);
    }
    // The other half of the budget: bytes.  `start` is the scratch watermark
    // the *outermost* search took, inherited down the nesting through
    // `ColdEnv`, so what is measured is the whole search's allocation and not
    // one level's.  See [`MAX_INSTANCE_SEARCH_BYTES`].
    let start = match tc.env.cold.instance_scratch_start {
        Some(m) => m,
        None => tc.st.terms.scratch_mark(),
    };
    if tc.st.terms.scratch_bytes_since(start) > MAX_INSTANCE_SEARCH_BYTES {
        return crate::rules::type_error(tc, TypeError::InstanceSearchDepthExhausted);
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
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            return Ok((out, Type { sort: t.sort, term: head }));
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if common::visible(&h) {
            return Ok((out, Type { sort: t.sort, term: head }));
        }
        let a = crate::rules::term::dom_type(tc, dom);
        let (_, u) = crate::rules::application::inserted_meta(tc, h, a)?;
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
        Constraint::FindInstance { .. } | Constraint::UnquoteTactic(_)
    )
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
    let r = tc.with_flag(
        crate::monad::base::EnvFlags::set_postpone_instance_search,
        true,
        k,
    );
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
    if tc.env.flags.postpone_instance_search() {
        return Ok(());
    }
    tc.st.wake_constraints_where(is_instance_constraint);
    // `solveAwakeInstanceConstraints` is `solveSomeAwakeConstraints
    // isInstanceProblemConstraint False`, i.e. solve only the instance ones.
    // This port's `solve_awake_constraints` has no such filter; draining the
    // whole queue is what `solveAwakeConstraints` would have done at the next
    // opportunity anyway, and the queue is empty of everything else here
    // because the caller has just finished an application.
    crate::constraints::solve_awake_constraints(tc, false)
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
            candidates: None
        }));
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let u = st.terms.sort_term(Tier::Persistent, s);
        let p = st.terms.promote(u);
        assert!(is_instance_constraint(&Constraint::UnquoteTactic(p)));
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
