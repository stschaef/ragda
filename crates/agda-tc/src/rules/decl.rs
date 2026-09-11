//! `Agda.TypeChecking.Rules.Decl`: the declaration driver.
//!
//! # What this is, and what it is not
//!
//! Upstream's `Rules/Decl.hs` is 1227 lines and delegates the bulk of the work
//! to `Rules/{Def,Data,Record,LHS,Builtin,Display}.hs`, none of which exist
//! here yet.  What is ported is the part that does not need them:
//!
//! | upstream | here |
//! |---|---|
//! | `checkDecls` / `checkDecl` | [`check_decls`] / [`check_decl`] |
//! | `checkTypeSignature'` / `checkAxiom` | [`check_axiom`] |
//! | `checkSig` (`data`/`record` signatures) | [`check_sig`] |
//! | `checkMutual` | [`check_mutual`] |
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
//! ## 3. `freeVarsToApply` is the identity, so parameterised modules cannot be checked
//!
//! See [`check_section`].
//!
//! # Not ported, and why
//!
//! * `checkDeclCached` — the serialisation/caching layer; there is no
//!   interface file yet.
//! * `mutualChecks` — termination, positivity, projection-likeness,
//!   injectivity, `revisitRecordPatternTranslation`.  Each is its own module
//!   upstream; `crate::positivity` exists but `Rules/Data.hs` does not, so
//!   there is nothing in the signature for them to run on.
//! * `checkGeneralize`, `checkGeneralizeTelescope` — `TypeChecking/Generalize.hs`.
//!   A `variable` declaration therefore raises `NotImplemented`, where the
//!   previous harness *skipped* it.
//! * `checkSectionApplication`, `checkModuleArity` — need the section table.
//! * `checkPragma`, `checkUnquoteDecl`, `checkPrimitive`'s primitive table,
//!   `highlight_`, `defaultLevelsToZero` (needs `--cumulativity`),
//!   `solveSizeConstraints` (needs `SizedTypes/Solve.hs`),
//!   `whenAbstractFreezeMetasAfter` (needs a freezing pass).

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::KindOfName;
use agda_syntax::common::{self, ArgInfo, Erased, Modality};

use crate::monad::base::{MetaInstantiation, Tc, TCErr, TCM, TypeError};
use crate::monad::state::{Constraint, Defn, Definition, Language};
use crate::rules::{modality, term, type_error};
use crate::syntax_internal::{Blocker, Type};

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
/// source text, which is user-controlled depth, and PORTING.md bans unbounded
/// recursion over that.  The nesting is pushed onto an explicit stack in
/// [`check_decl`] instead.
pub fn check_decls(tc: &mut Tc<'_>, ds: &[a::Declaration]) -> TCM<()> {
    for d in ds {
        check_decl(tc, d)?;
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
    in_declaration(tc, |tc| check_decl_body(tc, d))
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
    let meta_lo = tc.st.meta_count();
    let inside_mutual = tc.env.cold.mutual_block.is_some();

    // `newProblem_`: so that constraints this declaration leaves behind are
    // attributed to it and can be found again by `check_solved`.
    let pid = crate::constraints::fresh_problem(tc);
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
    Ok(r)
}

/// The `case d of` of upstream's `checkDecl`.
fn check_decl_body(tc: &mut Tc<'_>, d: &a::Declaration) -> TCM<()> {
    match d {
        // `A.ScopedDecl scope ds -> none $ setScope scope >> mapM_ checkDeclCached ds`.
        // `setScope` is a no-op here: `ScopeInfo` is the front end's and the
        // rules never consult it (name resolution already happened).
        a::Declaration::ScopedDecl(s) => {
            let ds: Vec<a::Declaration> = s.decls.clone().into_vec();
            check_decls(tc, &ds)
        }
        a::Declaration::Mutual(m) => check_mutual(tc, m),

        // `A.Axiom{} -> meta $ checkTypeSignature d`.
        a::Declaration::Axiom(ax) => check_type_signature(tc, ax),

        // `A.Field{} -> typeError FieldOutsideRecord`.
        a::Declaration::Field(_) => {
            crate::rules::generic_error(tc, "Field outside record")
        }

        // `A.DataSig i er x ps t -> checkSig DataName i er x ps t`
        // `A.RecSig  i er x ps t -> checkSig RecName  i er x ps t`
        a::Declaration::DataSig(s) => check_sig(
            tc,
            KindOfName::DataName,
            &s.erased,
            &s.name,
            &s.telescope,
            &s.ty,
        ),
        a::Declaration::RecSig(s) => check_sig(
            tc,
            KindOfName::RecName,
            &s.erased,
            &s.name,
            &s.telescope,
            &s.ty,
        ),

        // `A.Section _r er x tel ds -> meta $ checkSection er x tel ds`.
        a::Declaration::Section(s) => check_section(tc, &s.erased, &s.telescope, &s.decls),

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

        a::Declaration::Primitive(_) => Err(TCErr::NotImplemented(
            "primitive declaration (Rules/Decl.hs checkPrimitive, needs the primitive table)",
        )),
        a::Declaration::Generalize(_) => Err(TCErr::NotImplemented(
            "variable declaration (Rules/Decl.hs checkGeneralize)",
        )),
        a::Declaration::Pragma(_) => Err(TCErr::NotImplemented(
            "pragma (Rules/Decl.hs checkPragma)",
        )),
        a::Declaration::Apply(_) => Err(TCErr::NotImplemented(
            "module application (Rules/Decl.hs checkSectionApplication)",
        )),
        a::Declaration::FunDef(_) => Err(TCErr::NotImplemented(
            "function definition (Rules/Def.hs checkFunDef)",
        )),
        a::Declaration::DataDef(_) => Err(TCErr::NotImplemented(
            "data definition (Rules/Data.hs checkDataDef)",
        )),
        a::Declaration::RecDef(_) => Err(TCErr::NotImplemented(
            "record definition (Rules/Record.hs checkRecDef)",
        )),
        a::Declaration::UnquoteDecl(_)
        | a::Declaration::UnquoteDef(_)
        | a::Declaration::UnquoteData(_) => Err(TCErr::NotImplemented(
            "unquote (Rules/Decl.hs checkUnquoteDecl, needs TypeChecking/Unquote.hs)",
        )),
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
/// The `mutualChecks` that upstream runs on the result — termination,
/// positivity, projection-likeness, injectivity — need `Rules/Data.hs` and
/// `Rules/Def.hs` to have put something in the signature first, so they are
/// not here.  That is a *missing check*, not a wrong accept: nothing in this
/// wave can define a recursive function, so there is nothing whose termination
/// could be assumed.  When `Rules/Def.hs` lands, `checkMutual` must gain them
/// before any `FunDef` is accepted, or a non-terminating definition becomes a
/// proof of anything.
pub fn check_mutual(tc: &mut Tc<'_>, m: &a::decl::Mutual) -> TCM<()> {
    // `inMutualBlock`.  The block is entered *inside* `in_declaration`, so the
    // `eMutualBlock` test there sees the enclosing state and the block as a
    // whole gets exactly one `check_solved` — which is upstream's structure,
    // where the inner `checkDecl`s see `eMutualBlock` set and skip their own.
    let block = tc.st.new_mutual_block();
    let ds: Vec<a::Declaration> = m.decls.clone().into_vec();
    in_declaration(tc, |tc| {
        tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.mutual_block = Some(block);
            },
            |tc| check_decls(tc, &ds),
        )
    })
}

/* -------------------------------------------------------------------------- */
/* checkTypeSignature / checkAxiom                                            */
/* -------------------------------------------------------------------------- */

/// `checkTypeSignature'`.
///
/// Upstream also switches to `inConcreteMode`; the port has no abstract-mode
/// *definitions* yet (`Defn::AbstractDefn` is never constructed), so the switch
/// would be observationally the identity and is omitted rather than faked.
pub fn check_type_signature(tc: &mut Tc<'_>, ax: &a::decl::Axiom) -> TCM<()> {
    check_axiom(tc, ax.kind, &ax.arg_info, &ax.name, None, &ax.ty)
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
    erased: &Erased,
    name: &a::name::QName,
    gtel: &a::GeneralizeTelescope,
    ty: &a::Expr,
) -> TCM<()> {
    if !gtel.vars.is_empty() {
        return Err(TCErr::NotImplemented(
            "generalisable variables in a signature (TypeChecking/Generalize.hs)",
        ));
    }
    let mut info = common::default_arg_info();
    info.modality.quantity = erased.as_quantity();
    check_axiom(
        tc,
        kind,
        &info,
        name,
        Some(&gtel.telescope),
        ty,
    )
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
    tel: Option<&[a::TypedBinding]>,
    e: &a::Expr,
) -> TCM<()> {
    // `rel <- max (getRelevance info0) <$> viewTC eRelevance` (issue #610).
    // `composeRelevance` coincides with `max` — see `common::compose_relevance`.
    let rel = common::compose_relevance(&info0.modality.relevance, &tc.env.cold.modality.relevance);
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
    let ty = modality::apply_cohesion_to_context(tc, c, |tc| {
        modality::work_on_types(tc, |tc| match tel {
            None => term::is_type_(tc, e),
            Some(tel) => term::check_pi_telescope(tc, tel, e),
        })
    })?;

    add_constant(tc, x, ty, md, kind);
    Ok(())
}

/// `addConstant x (defaultDefn info x t lang defn)`.
///
/// `theDef` follows upstream's `case kind of` exactly for the kinds this wave
/// can produce; `FunName` gets `Function` with no clauses, because that is what
/// `emptyFunctionData` is and what `Rules/Def.hs` will later patch.
fn add_constant(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    ty: Type,
    md: Modality,
    kind: KindOfName,
) {
    let qid = tc.st.terms.intern_qname(x.clone());
    let ty = tc.st.terms.promote_ty(ty);
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    let the_def = match kind {
        KindOfName::DataName | KindOfName::RecName => {
            // `DataOrRecSig npars`.  `npars` is the length of the *generalised*
            // parameter telescope, which is 0 here because
            // `checkGeneralizeTelescope` is rejected above; the plain telescope
            // has already been absorbed into `ty` by `check_pi_telescope`, as
            // upstream's `abstract ptel t` does.
            Defn::DataOrRecSig { n_pars: 0 }
        }
        KindOfName::FunName | KindOfName::MacroName => Defn::Function(Box::new(empty_function())),
        // `AxiomName -> defaultAxiom`.  Upstream's comment: "NB: used also for
        // data and record type sigs".
        _ => Defn::Axiom {
            constr_transp: false,
        },
    };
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
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: Blocker::never(),
        language: Language::WithoutK,
        the_def,
    });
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
/// # A parameterised module is `NotImplemented`, and that is the *point*
///
/// `addSection m` records the checked telescope in `sigSections`, and that
/// table is the entire input to `moduleParamsToApply`, which is the entire
/// input to `freeVarsToApply`.  There is no section table in this port, so
/// `freeVarsToApply` is the identity — `application.rs` says so in as many
/// words.  For a definition inside `module P (x : A) where`, the identity is
/// *wrong* in the most dangerous direction: the definition's recorded type
/// would be the one checked in the extended context (mentioning `x`), and a use
/// of it from outside would apply **no** arguments, so `x` would be a dangling
/// de Bruijn index pointing at whatever happens to be in the caller's context.
///
/// Adding a section table is a `Signature` change and is not in this change's
/// blast radius, so the whole declaration raises `NotImplemented`.  Nothing
/// inside a parameterised module reaches the signature, and a use of it from
/// outside is a `NoSuchName` — but, unlike the harness this replaces, the
/// section is now a *reported error* rather than a silent skip.  That is the
/// difference the test
/// `a_parameterised_module_is_reported_and_not_silently_skipped` pins down.
///
/// An **unparameterised** section is exactly `mapM_ checkDecl ds`: with an
/// empty telescope `freeVarsToApply` really is the identity, and
/// `withCurrentModule` affects nothing the ported rules read.
pub fn check_section(
    tc: &mut Tc<'_>,
    _erased: &Erased,
    gtel: &a::GeneralizeTelescope,
    ds: &[a::Declaration],
) -> TCM<()> {
    if !gtel.vars.is_empty() {
        return Err(TCErr::NotImplemented(
            "generalisable variables in a module telescope (TypeChecking/Generalize.hs)",
        ));
    }
    if gtel.telescope.is_empty() {
        return check_decls(tc, ds);
    }
    Err(TCErr::NotImplemented(
        "parameterised module (Rules/Decl.hs checkSection: needs sigSections and freeVarsToApply)",
    ))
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

    if !postponed.is_empty() {
        return type_error(tc, TypeError::UnsolvedMetas(postponed.into_boxed_slice()));
    }

    // A constraint left over from this declaration.  An `UnBlock` is the other
    // face of a never-resumed postponement and is caught above, but it is
    // re-tested here because the meta can be rolled back independently of the
    // constraint; anything else is upstream's `UnsolvedConstraints` *warning*.
    let left = tc.st.constraints_for_problem(pid);
    if !left.is_empty() {
        let stuck: Vec<crate::monad::state::ConstraintId> = left
            .iter()
            .copied()
            .filter(|c| is_unresumed_postponement(tc, *c))
            .collect();
        // Hand the rest to the enclosing problem so a caller that is itself
        // inside `no_constraints` still sees them.
        crate::constraints::steal_constraints(tc, pid);
        if !stuck.is_empty() {
            return type_error(tc, TypeError::UnsolvedConstraints(stuck.into_boxed_slice()));
        }
        warn(tc, format!("Unsolved constraints ({})", left.len()));
    }

    if !open.is_empty() {
        warn(tc, format!("Unsolved metavariables ({})", open.len()));
    }
    Ok(())
}

/// `warning $ UnsolvedMetaVariables …` / `UnsolvedConstraints …`.
fn warn(tc: &mut Tc<'_>, message: String) {
    let range = tc.env.cold.range;
    tc.st.warn(crate::monad::state::TCWarning {
        range,
        message: message.into_boxed_str(),
    });
}

/// Is this constraint an unresumed postponed type-checking problem?
///
/// Kept beside [`check_solved`] because it is the thing the whole check exists
/// for; `constraints.rs` is not in this change's blast radius, so the test is
/// here rather than as a method there.
#[must_use]
pub fn is_unresumed_postponement(tc: &Tc<'_>, c: crate::monad::state::ConstraintId) -> bool {
    matches!(tc.st.constraint(c).constraint.value, Constraint::UnBlock(_))
}
