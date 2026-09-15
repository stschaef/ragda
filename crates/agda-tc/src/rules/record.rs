//! `Agda.TypeChecking.Rules.Record`: record declarations.
//!
//! | upstream | here |
//! |---|---|
//! | `checkRecDef` | [`check_rec_def`] |
//! | `checkRecordProjections` | [`check_record_projections`] |
//!
//! # A divergence in the *front end* this file has to absorb
//!
//! Upstream's `ConcreteToAbstract` fills `A.RecDef`'s `contel` field with
//! `recordConstructorType decls`: the field signatures, rebuilt as a concrete
//! `C.Pi` with a dummy target.  `checkRecDef` then runs `isType_` over it and
//! reads the field telescope back out with `telView'`.
//!
//! The port's scope checker does **not** do that — `translation::
//! concrete_to_abstract::scope_check_rec_def` sets `ty: a::Expr::underscore()`
//! with the comment "The constructor's type telescope is built by the type
//! checker".  So [`check_rec_def`] ignores `RecDef::ty` and builds the field
//! telescope directly from the `A.Field` declarations in `RecDef::decls`, which
//! is where the information actually is.  The result is the same telescope by a
//! shorter route; it is recorded here because a reader diffing the two trees
//! will otherwise look for `contel` and not find it.
//!
//! # What is parked
//!
//! * **A non-field declaration among the fields.**  Upstream's
//!   `recordConstructorType` turns `open`/`let`/definitions that appear
//!   *between* field signatures into `let` bindings of the constructor type.
//!   Reproducing that needs the concrete-level rebuild this port does not have,
//!   so a record whose body interleaves declarations with fields is reported,
//!   not guessed at.  Declarations *after* the last field are handed to the
//!   caller's `check_decl` callback, exactly as upstream's `checkProjs`
//!   fall-through hands them to `checkDecl` — but **not in upstream's
//!   context**.  Upstream runs `checkProjs` inside `modifyContextInfo … $
//!   addRecordVar $ withCurrentModule m`, so a declaration after the last
//!   field is checked with the record's parameters hidden, the record variable
//!   bound, and `m` as the current module; here it is checked in the plain
//!   parameter context with the enclosing module still current.  The four
//!   rules' `size Γ == length (freeVarsToApply name)` guard is what stops that
//!   from becoming a wrong accept — see `rules::decl::check_section` — and it
//!   is vacuous exactly when both sides are zero, which is `record R : Set
//!   where record S …` (`test/Succeed/Issue502`): `R` binds nothing that `S`
//!   could mention, so the two contexts agree.
//! * **Generalized parameters**, as in [`super::data`].
//! * **A field with non-default cohesion.**  Upstream rewrites the projection's
//!   parameter telescope with `inverseApplyCohesion`; that rewrite is not
//!   ported, and guessing would be a wrong accept.
//! * ~~**The record module and its section.**~~  `addSection (qnameToMName
//!   name)` runs in [`check_rec_body`], between `checkDataSort` and
//!   `checkRecordProjections`, where upstream's does.  It has to exist at all
//!   because a field's and the constructor's `QName` live in the *record
//!   module*: without a section for it `freeVarsToApply` finds none and a use
//!   of one from inside an enclosing parameterised module gets none of its
//!   parameters.
//!
//!   Its telescope is `hideOrKeepInstance Γ ++ hideAndRelParams recPars ++
//!   (r : R Γ recPars)` — [`record_module_telescope`] — and **that full length
//!   is load-bearing**.  It used to be just `Γ`, which reads correctly
//!   everywhere that looks at a *prefix* of a section but is short by
//!   `recPars + 1` for a `module M' = R …`, which reads the whole of it:
//!   `checkModuleArity` called it a `ModuleArityMismatch` and
//!   `rules::decl::refuse_short_record_section` existed to turn that wrong
//!   rejection into an honest `NotImplemented`.  With the telescope right,
//!   that guard no longer fires and `open R r` works.
//!
//! # A record inside a parameterised module
//!
//! Everything that `Rules/Decl.hs`'s `checkSection` needs is here, and the
//! shape is `Rules/Data.hs`'s: `instantiateDef` at the head so that `npars`
//! counts the record's own parameters and not the module's, the enclosing Γ
//! put back on every type at the end, and `size Γ` added to every count —
//! `recPars` (which this port recovers as `recTel.len() - recFields.len()`, so
//! prepending Γ to `recTel` *is* the increment), `conPars`, and `projIndex`.
//! Γ is hidden on the *constructor* and on the *projections* and visible on
//! the record type itself, which is `addConstant`'s three arms verbatim.
//!
//! **The `projIndex` arithmetic is not exercised end-to-end**, because
//! `A.Proj` elaboration is `NotImplemented` (see below) so no source-level
//! projection application reaches it.  It is ported from
//! `Substitute.hs`'s `Abstract Projection` and reviewed, not measured.
//! * **`addCompositionForRecord`** (the cubical `transp`/`hcomp` for a record).
//!   `RecordData::comp` stays `None`, which is what upstream stores when
//!   `--cubical` is off.
//!
//!   `Record.hs:387` is the one `cubicalCompatibleOption` reader in upstream's
//!   `Rules/Record.hs`, and it is a *generator*, not a check: `whenM
//!   cubicalCompatibleOption $ addCompositionForRecord ...`.  Nothing on any
//!   path through `Rules/Record/Cubical.hs` raises an error —
//!   `defineCompKitR` opens by looking the eight interval builtins up and
//!   returns `emptyCompKit` outright if any is unbound — so **this site cannot
//!   reject a record**, and the record-side strictness of
//!   `--cubical-compatible` arrives from somewhere else entirely:
//!   `Rules/Record.hs:290` calls `rules::data`'s `fitsIn`, whose
//!   `whenM withoutKOption $ usableAtModality' … ConstructorType` the flag
//!   switches on through its `--without-K` implication.
//!
//!   Which field gets filled depends on the branch, and both matter:
//!   `conComp` for a field-less record or a `NoEta PatternMatching` one
//!   (`Record/Cubical.hs:53`), `recComp` otherwise (`:62`, `:74`).  Their
//!   readers in `agda` 2.9.0 are `Primitive/Cubical.hs:671` and `:700` for
//!   `conComp` and `Primitive/Cubical.hs:556` for `recComp`, and all three are
//!   inside the reduction of `primTransp`/`primHComp`, which
//!   [`crate::reduce`]'s `kan_op_unimplemented` refuses outright.  (The
//!   inherited note here named only the two `conComp` sites and so read as a
//!   complete enumeration of a set it was missing a third of; the conclusion
//!   survives, the count did not.)  So a program that could observe the
//!   missing kit is refused before it observes it, and the direction of the
//!   gap is over-rejection.
//!
//!   That this site is discharged by *not building* and not by *refusing* is
//!   itself a case: `scripts/cubical-oracle.sh`'s `AccRecordCC`, a record
//!   under `--cubical-compatible` that both binaries exit 0 on.  See
//!   `rules::data`'s header for the same table covering `dataTransp` and
//!   `dataTranspIx`, one of which is *ported* rather than refused.
//!
//! # The projection's defining clause is deliberately not built
//!
//! Upstream gives every projection a clause `p (c x₀ … xₙ) = xᵢ` and compiles
//! it.  Here the projection is registered with its **type** and its
//! `Projection` record but with no clauses and no case tree.
//!
//! That is sound and, at this point in the port, costs nothing observable:
//!
//! * a projection applied to a *constructor* reduces through
//!   [`crate::reduce`]'s `project`, which reads `ConHead::fields` and never
//!   consults a clause;
//! * a projection applied to anything else is stuck upstream too;
//! * `A.Proj` elaboration is `NotImplemented` in
//!   [`crate::rules::application`], so no source-level projection application
//!   reaches the checker at all yet.
//!
//! The direction of the difference is over-rejection (a conversion that
//! would have gone through by unfolding the clause instead gets stuck), never
//! over-acceptance.  Building the clause needs `teleNamedArgs` and a
//! `ConPatternInfo`, both of which want `Rules/LHS.hs`'s vocabulary; it is an
//! interface request, not a gap in this file.

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{
    self, Arg, DataOrRecord, ForceRecordEta, HasEta, Induction, PatternOrCopattern,
    PositivityCheck, ProjOrigin, UniverseCheck,
};
use agda_syntax::info::DefInfo;

use crate::monad::base::{Call, Tc, TCErr, TCM};
use crate::monad::context::CxEntry;
use crate::monad::state::{
    ConstructorData, Defn, EtaEquality, FunctionData, FunctionFlags, IsAbstract, IsOpaque,
    Projection, RecordData, TCWarning,
};
use crate::rules::data::{
    add_context_tele_anon, add_definition, bind_parameters, check_data_sort, dom_sort_of, fits_in,
    force_sort, hide_and_rel_tele, is_abstract, tele_view_m,
};
use crate::rules::{add_context_var, generic_error, term};
use crate::syntax_internal::{
    Blocker, ConHead, Elim, QNameId, Tele, TeleEntry, Telescope, Term, Tier, Type,
};

/// One record field, as gathered from the `A.Field` declarations.
struct FieldSig<'a> {
    info: &'a DefInfo,
    name: &'a a::name::QName,
    ty: &'a Arg<a::Expr>,
}

/// What `check_rec_def` does with the declarations that follow the last field.
///
/// Upstream's `checkProjs` fall-through is `checkDecl d`, which lives in
/// `Rules/Decl.hs`.  Passing it in keeps the dependency one-way.
pub type CheckDecl<'k> = &'k mut dyn FnMut(&mut Tc<'_>, &a::Declaration) -> TCM<()>;

/* -------------------------------------------------------------------------- */
/* checkRecDef                                                                */
/* -------------------------------------------------------------------------- */

/// `checkRecDef i name pc uc forceEta directives ps contel fields`.
#[allow(clippy::too_many_arguments)]
pub fn check_rec_def(
    tc: &mut Tc<'_>,
    i: &DefInfo,
    name: &a::name::QName,
    pc: PositivityCheck,
    uc: UniverseCheck,
    force_eta: ForceRecordEta,
    directives: &a::RecordDirectives,
    params: &a::DataDefParams,
    contel: &a::Expr,
    decls: &[a::Declaration],
    check_decl: CheckDecl<'_>,
) -> TCM<()> {
    let qid = tc.st.terms.intern_qname(name.clone());
    tc.trace_call(Call::CheckRecDef(qid), |tc| {
        check_rec_def_go(
            tc, qid, i, name, pc, uc, force_eta, directives, params, contel, decls, check_decl,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn check_rec_def_go(
    tc: &mut Tc<'_>,
    qid: QNameId,
    i: &DefInfo,
    name: &a::name::QName,
    // See `check_data_def_go`.
    _pc: PositivityCheck,
    uc: UniverseCheck,
    force_eta: ForceRecordEta,
    directives: &a::RecordDirectives,
    params: &a::DataDefParams,
    contel: &a::Expr,
    decls: &[a::Declaration],
    check_decl: CheckDecl<'_>,
) -> TCM<()> {
    if !params.generalized_params.is_empty() {
        return Err(TCErr::NotImplemented(
            "generalized parameters of a record type (bindGeneralizedParameters)",
        ));
    }

    // The fields, and whatever follows them.
    let mut flat: Vec<&a::Declaration> = Vec::new();
    flatten_scoped(decls, &mut flat);
    let mut fields: Vec<FieldSig<'_>> = Vec::new();
    let mut trailing: Vec<&a::Declaration> = Vec::new();
    for d in &flat {
        match d {
            a::Declaration::Field(f) => {
                if !trailing.is_empty() {
                    return Err(TCErr::NotImplemented(
                        "a record whose body interleaves declarations with field signatures \
                         (upstream's recordConstructorType turns them into let bindings)",
                    ));
                }
                fields.push(FieldSig {
                    info: &f.info,
                    name: &f.name,
                    ty: &f.ty,
                });
            }
            d => trailing.push(d),
        }
    }

    // `let m = qnameToMName name`: the *record module*, which is where every
    // field's `QName` — and, when the user wrote no `constructor` clause, the
    // constructor's — lives.
    //
    // **Its section is not added here.**  `checkRecDef` records it as
    // `Γ ++ recPars ++ (r : R Γ recPars)`, from inside `modifyContextInfo
    // (hideOrKeepInstance . maybeErase) $ addRecordVar`, so it cannot be
    // written until `recPars` is bound and `rect` is built; see
    // [`record_module_telescope`] and its one call site in [`check_rec_body`],
    // which is where upstream's `addSection m` is too (after `checkDataSort`,
    // before `checkRecordProjections`).
    //
    // The separate `add_section_for` calls this used to make for each field's
    // module and for the constructor's are **gone**, and their absence is the
    // second half of the fix.  They were a work-around for the deviation at
    // the head of `Rules/Data.hs`'s `checkDataDef` — the scope checker built
    // the record module with `fresh_qmodule` rather than `qnameToMName`, so
    // the two were equal to a reader and unequal to `NameId` — and
    // `concrete_to_abstract::check_data_or_rec_sig` has used `to_mname()`
    // since, which makes a field's module `m` outright.
    //
    // Leaving them in was no longer idempotent once `m`'s section grew.  A
    // record nested in *another record's* body (`test/Succeed/Issue502`) has
    // its generated constructor in the **enclosing** record's module, and that
    // module's section is now `Γ ++ recPars ++ (r : R …)` rather than the
    // bare context this loop would have re-added — so `addSection`'s
    // "overwriting existing section" arm fired and the file died on an
    // `__IMPOSSIBLE__`.  Upstream makes exactly one `addSection` call here and
    // so does this now.
    let m = name
        .module_name
        .clone()
        .qualify_m(a::name::ModuleName::from_list(vec![name.name.clone()]));

    let Some(did) = tc.st.def_id(qid) else {
        return term::no_such_def(tc, name);
    };
    let (abs_t, abs_defn) = {
        let Some(def) = tc.st.definition(did) else {
            return term::no_such_def(tc, name);
        };
        (def.ty.get(), def.the_def.clone())
    };
    // `def <- instantiateDef =<< getConstInfo name`: the signature holds the
    // *absolute* type and parameter count, so both have to come back down to
    // the enclosing module's context before `bindParameters` can split the
    // user's parameters off the front.  See `Rules/Data.hs`'s `checkDataDef`
    // for the same three lines and why they matter.
    let gamma = tc.context_telescope();
    let vs = crate::rules::decl::free_vars_to_apply(tc, name)?;
    if vs.len() != gamma.len() {
        return Err(TCErr::NotImplemented(
            "record definition under binders that are not module parameters \
             (Rules/Record.hs checkRecDef, upstream's escapeContext)",
        ));
    }
    let (t, npars) = {
        let (t, defn) = crate::rules::decl::instantiate_def(tc, abs_t, abs_defn, &vs)?;
        let npars = match &defn {
            Defn::DataOrRecSig { n_pars } => *n_pars,
            _ => {
                return generic_error(
                    tc,
                    "the record type's signature was not registered as a DataOrRecSig",
                )
            }
        };
        (t, npars)
    };
    // What goes back in the signature is the absolute type: `escapeContext
    // npars $ addConstant' name defaultArgInfo t`, plus `addConstant`'s
    // `abstract Γ`.
    let t_persist = {
        let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &gamma, t);
        tc.st.terms.promote_ty(full)
    };

    let mut tel_acc = Tele::empty();
    bind_parameters(
        tc,
        npars,
        &params.params,
        t,
        &mut tel_acc,
        &mut |tc, tel, t0| {
            check_rec_body(
                tc,
                qid,
                i,
                name,
                &m,
                uc,
                force_eta,
                directives,
                &gamma,
                tel,
                t0,
                t_persist,
                contel,
                &fields,
                &trailing,
                check_decl,
            )
        },
    )?;


    Ok(())
}

/// See through `A.ScopedDecl`, which the scope checker wraps groups in.
fn flatten_scoped<'d>(ds: &'d [a::Declaration], out: &mut Vec<&'d a::Declaration>) {
    for d in ds {
        match d {
            a::Declaration::ScopedDecl(s) => {
                // `List1` is not a slice, so this walks it directly.
                for inner in s.decls.iter() {
                    flatten_scoped(std::slice::from_ref(inner), out);
                }
            }
            d => out.push(d),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rec_body(
    tc: &mut Tc<'_>,
    qid: QNameId,
    i: &DefInfo,
    name: &a::name::QName,
    m: &a::name::ModuleName,
    uc: UniverseCheck,
    force_eta: ForceRecordEta,
    directives: &a::RecordDirectives,
    gamma: &Telescope,
    tel: &Telescope,
    t0: Type,
    t_persist: crate::syntax_internal::Persistent<Type>,
    contel: &a::Expr,
    fields: &[FieldSig<'_>],
    trailing: &[&a::Declaration],
    check_decl: CheckDecl<'_>,
) -> TCM<()> {
    // `TelV idxTel s <- telView t0; unless (null idxTel) $ typeError $ ShouldBeASort t0`
    let (idx_tel, s_ty) = tele_view_m(tc, t0)?;
    if !idx_tel.is_empty() {
        let p = tc.st.terms.promote_ty(t0);
        return crate::rules::type_error(tc, crate::monad::base::TypeError::ShouldBeASort(p));
    }
    let s = force_sort(tc, s_ty)?;

    // The field telescope, checked in the parameter context.
    let (ftel, field_names) = check_field_telescope(tc, contel, fields)?;

    // `rect <- El s . Def name . map Apply <$> getContextArgs`
    let ctx_tel = tc.context_telescope();
    let ctx_args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &ctx_tel);
    let rect_term = tc.st.terms.def(Tier::Scratch, qid, &ctx_args);
    let rect = Type {
        sort: s,
        term: rect_term,
    };

    // `contype = telePi_ ftel (raise (size ftel) rect)`
    let nf = ftel.len() as u32;
    let rect_raised = if nf == 0 {
        rect
    } else {
        let rho = crate::substitute::raise_s(&mut tc.st.terms, nf);
        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, rect)
    };
    let contype = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &ftel, rect_raised);

    let (has_named_con, con_name) = match &directives.constructor {
        a::RecordConName::NamedRecCon(c) => (true, c),
        a::RecordConName::FreshRecCon(c) => (false, c),
    };
    let con_qid = tc.st.terms.intern_qname(con_name.clone());

    // `patCopat`: the `pattern` directive switches on pattern matching for
    // no-eta-equality records; the default is copattern matching.
    let pat_copat = if directives.pattern.is_some() {
        PatternOrCopattern::PatternMatching
    } else {
        PatternOrCopattern::CopatternMatching
    };
    let ind_co = directives.inductive.as_ref().map(|r| r.thing);
    let con_induction = ind_co.unwrap_or(Induction::Inductive);

    let have_eta = record_eta(tc, name, force_eta, directives, con_induction, pat_copat)?;

    // The constructor head.  `conFields` carries the field names with the
    // *domains'* `ArgInfo`, because the constructor argument info may be
    // inaccurate under subtyping (Agda issue #2170).
    let fs: Vec<Arg<QNameId>> = field_names.clone();
    let con_head = tc.st.terms.intern_con_head(ConHead {
        name: con_qid,
        data_record: DataOrRecord::IsRecord(pat_copat),
        inductive: con_induction,
        fields: fs.clone().into_boxed_slice(),
    });

    // `telh = fmap hideAndRelParams tel`; `recTel = telh `abstract` ftel`,
    // and then `addConstant`'s `abstract Γ` in front of that.
    //
    // Γ is **not** hidden here: `addConstant` hides the context telescope only
    // for a `Constructor{}` and for a projection-shaped `Function{}`, and a
    // `Record{}` falls through to the plain `_ -> tel` arm.  So `P.Wrap Ty`
    // takes its module parameter visibly while `P.mk x` takes it implicitly —
    // the same split as `data`.
    //
    // `recPars` has no field of its own in this port; `positivity/check.rs`
    // recovers it as `recTel.len() - recFields.len()`, which prepending Γ
    // increases by exactly `size Γ`, matching `Abstract Record`'s
    // `recPars = np + size tel`.
    let telh = hide_and_rel_tele(tc, tel);
    let mut rec_tel = gamma.clone();
    rec_tel.entries.extend(telh.entries.iter().copied());
    rec_tel.entries.extend(ftel.entries.iter().copied());

    add_definition(
        tc,
        qid,
        t_persist,
        common::default_modality(),
        Defn::Record(Box::new(RecordData {
            clause: None,
            con_head,
            named_con: has_named_con,
            fields: fs.clone().into_boxed_slice(),
            tel: rec_tel,
            mutual: None,
            eta_equality: have_eta,
            pattern_matching: pat_copat == PatternOrCopattern::PatternMatching,
            // The *user's* declaration is retained, in case the record turns
            // out to be recursive.
            induction: ind_co,
            terminates: None,
            abstr: is_abstract(i),
            comp: None,
        })),
    );

    // The record constructor.  `--erasure` would erase the parameters in its
    // type; pragma options are not threaded into `TCState`, so they are not
    // erased, which can only make a *use* of the constructor more demanding.
    let full_contype = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &telh, contype);
    // `addConstant`'s `Constructor{} -> fmap hideOrKeepInstance tel` arm: the
    // enclosing module's parameters go in front, hidden.
    let full_contype = if gamma.is_empty() {
        full_contype
    } else {
        let g = crate::rules::data::hide_or_keep_instance_tele(tc, gamma);
        crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &g, full_contype)
    };
    let full_contype = tc.st.terms.promote_ty(full_contype);
    add_definition(
        tc,
        con_qid,
        full_contype,
        common::default_modality(),
        Defn::Constructor(Box::new(ConstructorData {
            // `conPars = npars`, plus `Abstract Defn`'s `+ size Γ`.
            n_pars: tel.len() as u32 + gamma.len() as u32,
            arity: fs.len() as u32,
            src_con: con_head,
            data_name: qid,
            abstr: is_abstract(i),
            inductive: con_induction,
            comp: None,
            proj: None,
            forced: Box::new([]),
            erased: None,
            erasure: false,
        })),
    );

    // `_ <- fitsIn IsRecord_ conName uc [] contype s`
    fits_in(
        tc,
        DataOrRecord::IsRecord(()),
        con_qid,
        uc,
        &[],
        contype,
        s,
    )?;

    // `checkDataSort name s`
    check_data_sort(tc, name, s)?;

    // ```haskell
    // modifyContextInfo (hideOrKeepInstance . maybeErase) $ addRecordVar $ do
    //   … ; addSection m
    // ```
    //
    // and then, for the projections,
    //
    // ```haskell
    // modifyContextInfo (hideOrKeepInstance . maybeErase) $ do
    //   params <- getContext
    //   addRecordVar $ withCurrentModule m $ do
    //     tel' <- do r <- cxLookup 0 <$> getContext
    //                return $ contextToTel $ CxExtend r params
    //     checkRecordProjections m name hasNamedCon con tel' ftel fields
    // ```
    //
    // One telescope, read twice: upstream's second `modifyContextInfo …
    // addRecordVar` rebuilds exactly the context the first one sectioned.  So
    // it is built once here and both the section and the projections' `tel'`
    // are that value, which is also the assertion that the two agree — a
    // projection's type and the section a module application reads it through
    // *have* to have the same prefix, or `copyDef`'s `piApply` eats a field.
    let sec_tel = record_module_telescope(tc, gamma, &telh, rect);
    crate::monad::signature::add_section(tc, m, sec_tel.clone())?;

    // The projections.
    check_record_projections(tc, name, qid, con_head, &sec_tel, rect, &ftel, fields)?;

    for d in trailing {
        check_decl(tc, d)?;
    }
    Ok(())
}

/// `haveEta <- case forceEta of …`: the eta-equality decision table, verbatim.
fn record_eta(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
    force_eta: ForceRecordEta,
    directives: &a::RecordDirectives,
    con_induction: Induction,
    pat_copat: PatternOrCopattern,
) -> TCM<EtaEquality> {
    // `eta = ((patCopat <$) . rangedThing) <$> eta0`
    let eta: Option<HasEta<PatternOrCopattern>> = directives.has_eta.as_ref().map(|r| match r.thing {
        HasEta::YesEta => HasEta::YesEta,
        HasEta::NoEta(()) => HasEta::NoEta(pat_copat),
    });
    // `etaEnabled`: `--eta-equality` is on by default.
    let eta_enabled = true;

    let out = match force_eta {
        ForceRecordEta::YesForceRecordEta => match eta {
            // `Rules/Record.hs:203`:
            // `Just (NoEta _) -> typeError $ EtaPragmaVsNoEtaEquality`.
            Some(HasEta::NoEta(_)) => {
                use crate::monad::base::TypeError;
                return crate::rules::type_error(tc, TypeError::EtaPragmaVsNoEtaEquality);
            }
            _ => EtaEquality::Specified(true),
        },
        ForceRecordEta::NoForceRecordEta => match (eta, con_induction) {
            (None, Induction::Inductive) if eta_enabled => EtaEquality::Inferred(true),
            (None, _) => EtaEquality::Inferred(false),
            (Some(HasEta::NoEta(_)), _) => EtaEquality::Specified(false),
            (Some(HasEta::YesEta), Induction::Inductive) => EtaEquality::Specified(true),
            (Some(HasEta::YesEta), Induction::CoInductive) => {
                // Agda issue #2436, PR #7300: a coinductive record with
                // eta-equality is a dead-code *warning*, not an error.
                let range = tc.env.cold.range;
                tc.st.warn(TCWarning {
                    range,
                    message: format!(
                        "The eta-equality directive on the coinductive record {name} has no effect"
                    )
                    .into(),
                });
                EtaEquality::Inferred(false)
            }
        },
    };

    // "Warn about the 'pattern' directive if eta is on."
    if matches!(out, EtaEquality::Specified(true) | EtaEquality::Inferred(true))
        && directives.pattern.is_some()
    {
        let range = tc.env.cold.range;
        tc.st.warn(TCWarning {
            range,
            message: "the pattern declaration for this record is useless: eta is on".into(),
        });
    }
    Ok(out)
}

/// Check the field types, left to right, accumulating the field telescope.
///
/// Upstream this is `isType_ contel` followed by `telView'`; see the module
/// header for why it is done directly here.
fn check_field_telescope(
    tc: &mut Tc<'_>,
    contel: &a::Expr,
    fields: &[FieldSig<'_>],
) -> TCM<(Telescope, Vec<Arg<QNameId>>)> {
    // `A.piView contel0`, with the dummy target thrown away rather than
    // replaced: `checkRecDef` only ever reads `ftel` back out of `contype` with
    // `telView'`, and then rebuilds `contype = telePi_ ftel (raise … rect)`
    // from scratch.  Upstream has to substitute `builtinSet` for the
    // `LitString "TYPE"` because `isType_` sees the whole expression; this port
    // checks the telescope directly, so the dummy never has to be made
    // type-correct and `builtinSet` — which may not be bound — is not needed.
    let view = agda_syntax::abstract_syntax::views::pi_view(contel.clone());
    let mut binders: Vec<a::TypedBinding> = Vec::with_capacity(fields.len());
    for (_, t1) in view.telescopes {
        binders.extend(t1.into_vec());
    }

    fn go(
        tc: &mut Tc<'_>,
        binders: &[a::TypedBinding],
        fields: &[FieldSig<'_>],
        tel: &mut Telescope,
        names: &mut Vec<Arg<QNameId>>,
    ) -> TCM<()> {
        let Some((b, rest_b)) = binders.split_first() else {
            // `contel` ran out.  Any field left over would have no type, which
            // `recordConstructorType` cannot produce.
            return if fields.is_empty() {
                Ok(())
            } else {
                crate::monad::base::impossible()
            };
        };
        let tb = match b {
            // A `let` (or an `open`, or a module macro) before the last field:
            // `recordConstructorType`'s `mkLet` arm.  Supporting it means
            // threading `checkLetBindings` through a telescope that
            // `checkRecordProjections` then has to keep aligned with the field
            // list, which it currently does positionally.  Refusing is
            // over-rejection.
            a::TypedBinding::TLet(_) => {
                return Err(TCErr::NotImplemented(
                    "a let/open/module-macro binding before the last record field \
                     (ConcreteToAbstract.recordConstructorType's mkLet)",
                ))
            }
            a::TypedBinding::TBind(tb) => tb,
        };
        let Some((f, rest_f)) = fields.split_first() else {
            return crate::monad::base::impossible();
        };
        if !f.info.tactic.is_empty() {
            return Err(TCErr::NotImplemented("@tactic attribute on a record field"));
        }
        if f.ty.info.modality.cohesion != common::Cohesion::Continuous {
            return Err(TCErr::NotImplemented(
                "a record field with a cohesion annotation (the projection's telescope would \
                 need inverseApplyCohesion)",
            ));
        }
        // `recordConstructorType` builds one `TBind` per field, with exactly
        // one binder in it.
        let [x] = tb.names.as_ref() else {
            return crate::monad::base::impossible();
        };
        if x.thing.thing.pattern.is_some() {
            return Err(TCErr::NotImplemented(
                "pattern binder as a record field",
            ));
        }
        // `workOnTypes $ isType_ contel` — one domain of it, under the field's
        // own modality, exactly as `checkDomain PiNotLam` does for a `Pi`
        // domain.
        let a = crate::rules::modality::work_on_types(tc, |tc| {
            term::check_domain(tc, &x.info, &tb.ty)
        })?;
        let dom = term::mk_dom(tc, &x.info, a);
        let qid = tc.st.terms.intern_qname(f.name.clone());
        let bname = x.thing.thing.name.un_bind();
        let sym = agda_utils::intern(&bname.to_arg_name());
        tel.extend(sym, dom);
        names.push(Arg {
            info: x.info.clone(),
            thing: qid,
        });
        // **This binding is the whole point of using `contel`.**  The later
        // field types were scope-checked against *this* binder — that is what
        // `recordConstructorType` is for — so `snd : B fst` has `fst` as an
        // `A.Var` with `bname`'s `NameId`, not as the projection `R.fst`.
        // Binding the *field's* `NameId` here instead (which is what this
        // function used to do, because it read the types off the `A.Field`
        // declarations) left every dependent record with an `A.Proj` in a
        // position where the projection does not yet exist.
        add_context_var(tc, Some(bname.id), CxEntry { name: sym, dom }, |tc| {
            go(tc, rest_b, rest_f, tel, names)
        })
    }

    let mut tel = Tele::empty();
    let mut names = Vec::with_capacity(fields.len());
    go(tc, &binders, fields, &mut tel, &mut names)?;
    Ok((tel, names))
}

/* -------------------------------------------------------------------------- */
/* The record module's telescope                                              */
/* -------------------------------------------------------------------------- */

/// The context `checkRecDef` sections the record module with, and the `tel'`
/// it hands `checkRecordProjections`:
///
/// ```text
/// hideOrKeepInstance Γ ++ hideAndRelParams recPars ++ (r : R Γ recPars)
/// ```
///
/// Upstream reaches it twice, as the *context*, through `modifyContextInfo
/// (hideOrKeepInstance . maybeErase) $ addRecordVar`; this port never binds
/// the record variable in the context (nothing here needs to look it up by
/// name), so the telescope is built directly.
///
/// # Why the two readings have to be one value
///
/// `moduleParamsToApply` splits the section at `getModuleFreeVars`, and
/// `copyDef` applies the *projection's type* to `argsToUse = size (section of
/// the record module)` arguments.  If the section were one entry shorter than
/// the projection's leading `Pi`s — which is what this port recorded until
/// this function existed — `piApply` would consume a field's binder as if it
/// were a parameter and the copy would be a well-typed definition of the
/// wrong thing.  Building both from one telescope is the cheapest way to say
/// they agree.
///
/// `maybeErase` is `--erase-record-parameters`, which is off by default and
/// whose pragma options are not threaded into `TCState`; leaving quantities
/// alone can only make a *use* of a parameter more demanding.
fn record_module_telescope(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    telh: &Telescope,
    rect: Type,
) -> Telescope {
    // `Γ` is hidden here even though `addConstant` leaves it visible on the
    // record *type*: a section is a context, and this context went through
    // `hideOrKeepInstance`.  That is upstream's issue #1759 — "setting all
    // parameters hidden in the record section telescope changes the
    // semantics" — resolved in favour of hiding them.
    let mut tel = crate::rules::data::hide_or_keep_instance_tele(tc, gamma);
    tel.entries.extend(telh.entries.iter().copied());
    // The record variable "self".  Upstream inserts it with `Origin
    // RecordSelf` and the record's inferred relevance; the relevance only
    // matters for `--irrelevant-projections`, which is not ported, so the
    // default is used.  It is added *after* `modifyContextInfo`, so unlike the
    // parameters it stays visible — which is why `open R r` takes `r`
    // positionally.
    let self_info = {
        let mut info = common::default_arg_info();
        info.origin = common::Origin::RecordSelf;
        info
    };
    let dom = term::mk_dom(tc, &self_info, rect);
    tel.entries.push(TeleEntry {
        name: agda_utils::intern("r"),
        dom,
    });
    tel
}

/* -------------------------------------------------------------------------- */
/* checkRecordProjections                                                     */
/* -------------------------------------------------------------------------- */

/// `checkRecordProjections m r hasNamedCon con tel ftel fs`, minus the clause.
///
/// `tel` is [`record_module_telescope`]'s value — the enclosing module's
/// parameters and the record's own, both hidden, then the record variable —
/// so the projection's type is
///
/// ```text
/// finalt = {Γ} {Δ} (r : R Γ Δ) -> t[previous fields := their projections of r]
/// ```
///
/// and its leading `Pi`s are the record module's section, entry for entry.
///
/// See the module header for why the defining clause is not built.
#[allow(clippy::too_many_arguments)]
fn check_record_projections(
    tc: &mut Tc<'_>,
    r_name: &a::name::QName,
    r: QNameId,
    _con: crate::syntax_internal::ConHeadId,
    tel: &Telescope,
    rect: Type,
    ftel: &Telescope,
    fields: &[FieldSig<'_>],
) -> TCM<()> {
    // `projIndex = size tel`, plus `Abstract Projection`'s `size tel + projIndex
    // p` for the enclosing module's parameters — which are already in `tel`,
    // so this is `size tel` again.  `projIndex` is how many arguments a
    // projection takes before the record value, and the module parameters are
    // among them.
    let n_tel = tel.len() as u32;
    // `vs`: the projections of the record variable, innermost first.
    let mut vs: Vec<crate::syntax_internal::TermId> = Vec::new();

    for (idx, (e, f)) in ftel.entries.iter().zip(fields).enumerate() {
        let i = idx as u32;
        // `Δ, ftel1 ⊢ t`, where `ftel1` is the first `i` fields.
        let t = term::dom_type(tc, e.dom);
        // `t' = raiseFrom (size ftel1) 1 t`, then `t'' = applySubst (parallelS vs) t'`.
        let rho_lift = {
            let base = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::lift_s(&mut tc.st.terms, i, base)
        };
        let t1 = crate::substitute::apply_subst_type(
            &mut tc.st.terms,
            Tier::Scratch,
            rho_lift,
            t,
        );
        let t2 = if vs.is_empty() {
            t1
        } else {
            let rho = crate::substitute::parallel_s(&mut tc.st.terms, &vs);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t1)
        };
        // `finalt = telePi tel t''`, which *is* `addConstant`'s `abstract
        // tel'` as well: upstream runs `checkRecordProjections` inside the
        // context `tel` describes, so its `abstract` re-quantifies over the
        // enclosing Γ that `tel` already carries here.
        //
        // A projection is a `Function` whose `funProjection` is a `Projection`
        // with `projIndex = n > 0`, so `addConstant` takes the `fallback`
        // branch of its second arm — `fmap hideOrKeepInstance tel` — which is
        // what [`record_module_telescope`] applied to Γ.  (The `n == 0`
        // branch, which keeps the *last* binder's hiding, cannot be reached:
        // `n_tel` is at least 1, the record variable.)
        let finalt = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, tel, t2);
        let finalt = tc.st.terms.promote_ty(finalt);

        // The projection's own name lives in the record's module.
        let projname = f.name.clone();
        let proj_qid = tc.st.terms.intern_qname(projname.clone());

        let mut fun = empty_function_data();
        fun.abstr = is_abstract(f.info);
        fun.mutual = Some(Box::new([]));
        fun.terminates = Some(true);
        fun.projection = Some(Box::new(Projection {
            orig: Some(proj_qid),
            from_type: r,
            index: n_tel,
        }));
        add_definition(
            tc,
            proj_qid,
            finalt,
            common::default_modality(),
            Defn::Function(Box::new(fun)),
        );

        // `projcall o = Var 0 [Proj o projname]`, consed on for the next field.
        let call = tc
            .st
            .terms
            .var(Tier::Scratch, 0, &[Elim::Proj(ProjOrigin::ProjSystem, proj_qid)]);
        vs.insert(0, call);
    }
    let _ = (r_name, rect);
    Ok(())
}

/// `emptyFunctionData`.
fn empty_function_data() -> FunctionData {
    FunctionData {
        clauses: Box::new([]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags::default(),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        opaque: IsOpaque::TransparentDef,
    }
}

/// Silence the unused-import lints for names only used in doc links.
#[allow(dead_code)]
fn _doc_links(_: Blocker, _: Term, _: Option<crate::syntax_internal::SortId>) {
    let _ = dom_sort_of as fn(&mut Tc<'_>, crate::syntax_internal::DomId) -> _;
    let _ = add_context_tele_anon::<()> as fn(&mut Tc<'_>, &[TeleEntry], fn(&mut Tc<'_>)) -> ();
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

/// The record module's section, and what a *module application* at it does.
///
/// # Why every fixture comes in a pair, and what cannot be paired
///
/// A section of the wrong length does not fail loudly.  `copyDef` applies the
/// projection's type to `argsToUse = size (section of the record module)`
/// arguments, so one entry too few leaves behind a `Pi` the copy should not
/// have, and one entry too many consumes a *field's* binder.  Both outcomes
/// are well-typed definitions of something else.  So each fixture below is
/// accompanied by the neighbouring one that must be rejected, and every
/// verdict — including the error *name* — was taken from `agda` 2.9.0 run on
/// the same source.
///
/// What is **not** here is a use of a copied field, `P.un`.  A copy of a field
/// is still a field to the scope checker, so it elaborates as `A.Proj`, and
/// `Rules/Application.hs`'s `checkProjApp` is not ported at all — see
/// [`crate::rules::application`]'s `A.Expr::Proj` arm.  The field is therefore
/// pinned through the *signature* instead, in
/// `the_copies_of_two_fields_keep_their_own_types`: the copy's recorded type
/// is exactly what a use of it will be checked against once that arm exists.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::base::{ModuleId, TypeError};
    use crate::monad::state::TCState;
    use crate::syntax_internal::QNameId;

    /// Parse, scope-check and run the real [`crate::rules::decl::check_decls`],
    /// as `rules::decl`'s own tests do: a record module's section is written
    /// by this file and read by `Rules/Decl.hs`, so only the whole pipeline
    /// can tell whether the two agree.
    fn run(src: &str) -> (TCState, Option<TCErr>) {
        let decls = crate::rules::tests::front_end(src).expect("parses and scope-checks");
        let mut st = TCState::new();
        // A Rust test thread gets 2 MiB of stack; see `rules::tests::check_source`.
        st.set_depth_limit(512);
        let e = {
            let mut tc = Tc::new(&mut st);
            crate::rules::decl::check_decls(&mut tc, &decls).err()
        };
        (st, e)
    }

    #[track_caller]
    fn accepts(src: &str) -> TCState {
        let (st, e) = run(src);
        assert!(e.is_none(), "expected acceptance, got {e:?}");
        st
    }

    #[track_caller]
    fn rejects(src: &str) -> TCErr {
        let (_st, e) = run(src);
        e.unwrap_or_else(|| panic!("WRONG ACCEPT"))
    }

    /// The signature entry spelled `name`.  The copies a module application
    /// creates are not in the abstract syntax, so they are found by spelling.
    fn find_q(st: &TCState, name: &str) -> Option<QNameId> {
        st.definitions()
            .map(|d| d.name)
            .find(|q| st.terms.qname(*q).to_string() == name)
    }

    /// `qnameToMName` of the name spelled `name`: the record module of a
    /// record, which is where its fields live.
    #[track_caller]
    fn record_module(st: &mut TCState, name: &str) -> ModuleId {
        let q = find_q(st, name).unwrap_or_else(|| panic!("no definition named {name}"));
        let q = st.terms.qname(q).clone();
        let m = q
            .module_name
            .clone()
            .qualify_m(a::name::ModuleName::from_list(vec![q.name.clone()]));
        st.side.intern_module(m)
    }

    /// The module the name spelled `name` lives in — the only handle on the
    /// module a `module P = …` created, since `P` itself has no signature
    /// entry.
    #[track_caller]
    fn module_of(st: &mut TCState, name: &str) -> ModuleId {
        let q = find_q(st, name).unwrap_or_else(|| panic!("no definition named {name}"));
        let m = st.terms.qname(q).module_name.clone();
        st.side.intern_module(m)
    }

    const TWO: &str = "module M where\npostulate Ty : Set\npostulate Ty2 : Set\n";

    /* ---------------------------------------------------------------- */
    /* The section itself                                               */
    /* ---------------------------------------------------------------- */

    /// `addSection (qnameToMName R)` records `Γ ++ recPars ++ (r : R Γ
    /// recPars)`, not `Γ`.
    ///
    /// The count is the whole of the fix: `rules::decl`'s
    /// `refuse_short_record_section` compares it against `recTel.len() -
    /// recFields.len() + 1` and used to find it one short, which is why every
    /// module application at a record module was refused.
    #[test]
    fn the_record_module_s_section_is_its_parameters_and_the_record_value() {
        let mut st = accepts(&format!(
            "{TWO}\
             record R (A : Set) (B : Set) : Set where\n\
            \u{20}\u{20}field un : A\n"
        ));
        let m = record_module(&mut st, "M.R");
        assert_eq!(
            st.section_size(m),
            3,
            "two parameters and the record value"
        );
    }

    /// …and the enclosing module's parameters are in it too, because a section
    /// is the *context*, which is cumulative.
    #[test]
    fn a_record_module_inside_a_section_inherits_its_parameters() {
        let mut st = accepts(&format!(
            "{TWO}\
             module P (X : Set) where\n\
            \u{20}\u{20}record R (A : Set) : Set where\n\
            \u{20}\u{20}\u{20}\u{20}field un : A\n"
        ));
        let p = module_of(&mut st, "M.P.R");
        assert_eq!(st.section_size(p), 1, "P's own parameter");
        let m = record_module(&mut st, "M.P.R");
        assert_eq!(st.section_size(m), 3, "X, A, and the record value");
    }

    /* ---------------------------------------------------------------- */
    /* Applying it                                                      */
    /* ---------------------------------------------------------------- */

    /// `module P = R r`: the record's parameter is *solved* from the type of
    /// the record value, which can only happen if the section ends in
    /// `(r : R A)`.  `agda` 2.9.0 accepts this and rejects the companion below.
    #[test]
    fn a_record_module_is_applied_to_a_value_of_the_record_type() {
        accepts(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field un : A\n\
             postulate rTy : R Ty\n\
             module P = R rTy\n"
        ));
    }

    /// The negative half: with `A` already fixed the record value is checked
    /// against `R Ty`, so a value of `R Ty2` is a type error.  `agda` 2.9.0
    /// reports `[UnequalTerms]`.
    #[test]
    fn a_record_module_application_checks_the_record_value_s_type() {
        let e = rejects(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field un : A\n\
             postulate rTy2 : R Ty2\n\
             module P = R {{Ty}} rTy2\n"
        ));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// The record's parameters are **hidden** in the section even though they
    /// are visible on the record type — `modifyContextInfo hideOrKeepInstance`,
    /// upstream's issue #1759.
    ///
    /// So `R Ty rTy` is *not* the way to write it: `checkModuleArity`'s
    /// `(NotHidden, Hidden, _) -> bad` fires on the visible `Ty`, and `agda`
    /// 2.9.0 reports `[ModuleArityMismatch]`.  `R rTy` — the test above — is
    /// the accepted spelling of the same application, so the two together say
    /// the hiding is right and not merely present.
    #[test]
    fn a_record_module_s_parameters_are_hidden_in_its_section() {
        let e = rejects(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field un : A\n\
             postulate rTy : R Ty\n\
             module P = R Ty rTy\n"
        ));
        assert!(
            matches!(&e, TCErr::TypeError(d) if matches!(d.kind, TypeError::ModuleArityMismatch(_))),
            "got {e:?}"
        );
    }

    /// One argument past the record value is an arity mismatch, which pins the
    /// section's length from *above*: a longer section would swallow it.
    #[test]
    fn too_many_arguments_to_a_record_module_is_an_arity_mismatch() {
        let e = rejects(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field un : A\n\
             postulate rTy : R Ty\n\
             module P = R {{Ty}} rTy rTy\n"
        ));
        assert!(
            matches!(&e, TCErr::TypeError(d) if matches!(d.kind, TypeError::ModuleArityMismatch(_))),
            "got {e:?}"
        );
    }

    /// A record module may be applied to *nothing*: `etaTel` is then the whole
    /// telescope and the copy keeps both the parameter and the record value.
    /// `agda` 2.9.0 accepts it.
    #[test]
    fn a_record_module_may_be_left_unapplied() {
        let mut st = accepts(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field un : A\n\
             module P = R\n"
        ));
        let p = module_of(&mut st, "M.P.un");
        assert_eq!(
            st.section_size(p),
            2,
            "nothing was consumed, so the copy's section is the original's"
        );
    }

    /* ---------------------------------------------------------------- */
    /* The copies                                                       */
    /* ---------------------------------------------------------------- */

    /// **The field test.**  `module P = R r` saturates the record module, so
    /// each copied projection's type is a field's type with no binders left —
    /// and it is *that* field's type.
    ///
    /// Three ways this can go wrong, all silent, all excluded here:
    ///
    /// * a section one entry short leaves `(r : R Ty) →` in front of the copy,
    ///   which is not a `Def` at all and fails the match below;
    /// * a section one entry long consumes `fst`'s binder, so `piApply` either
    ///   runs off the end or answers with the wrong field;
    /// * the two fields swapped, which the `Ty`/`Ty2` asymmetry catches.
    ///
    /// Checked against `agda` 2.9.0, where `P.fst : Ty` and `P.snd : Ty2`.
    ///
    /// # The `instantiate` is not cosmetic
    ///
    /// `A` is hidden in the section, so `checkArguments_` invents a meta for
    /// it and `rTy : R Ty` solves it.  Upstream then runs `args <-
    /// instantiateFull $ vs ++ ts` before `applySection`, so the copy's stored
    /// type is `Ty`; `check_section_application` does not, so it is a solved
    /// `MetaV` here.  That is a (harmless, reducer-transparent) deviation in
    /// `rules::decl`, not in this file — noting it rather than routing around
    /// it silently.
    #[test]
    fn the_copies_of_two_fields_keep_their_own_types() {
        let mut st = accepts(&format!(
            "{TWO}\
             record R (A : Set) : Set where\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}fst : A\n\
            \u{20}\u{20}\u{20}\u{20}snd : Ty2\n\
             postulate rTy : R Ty\n\
             module P = R rTy\n"
        ));
        for (copy, want) in [("M.P.fst", "M.Ty"), ("M.P.snd", "M.Ty2")] {
            let q = find_q(&st, copy).unwrap_or_else(|| panic!("no signature entry for {copy}"));
            let d = st.def_id(q).expect("the copy has a definition");
            let t = st.definition(d).expect("the copy has a definition").ty.get();
            let v = {
                let mut tc = Tc::new(&mut st);
                crate::reduce::instantiate(&mut tc, t.term).expect("the meta is solved")
            };
            match st.terms.term(v) {
                Term::Def(f, es) => {
                    assert_eq!(
                        st.terms.qname(f).to_string(),
                        want,
                        "{copy} has the wrong field's type"
                    );
                    assert!(es.is_empty(), "{copy} is applied to something");
                }
                other => panic!("{copy} should be the bare type {want}, got {other:?}"),
            }
        }
    }

    /// A record module produced by *copying* one can be applied again.
    ///
    /// This is `copySec`'s path: the new section is the old one truncated by
    /// `argsToUse`, so it is long enough only if the original's was.
    /// `test/Succeed/Issue1954b` and `Issue8242` are this shape, and it is the
    /// case `refuse_short_record_section`'s second recogniser exists for — a
    /// copied record module's *name* has nothing to do with the record's.
    #[test]
    fn a_copied_record_module_can_be_applied_again() {
        accepts(&format!(
            "{TWO}\
             module Q (A : Set) where\n\
            \u{20}\u{20}record R : Set where\n\
            \u{20}\u{20}\u{20}\u{20}field un : A\n\
             module P = Q Ty\n\
             postulate r : P.R\n\
             module P\u{2032} = P.R r\n"
        ));
    }

    /// A record declared inside *another record's* body, which is where the
    /// old per-field/per-constructor `add_section_for` loop became an
    /// `__IMPOSSIBLE__`: `S`'s generated constructor lives in `M.R`, whose
    /// section is no longer the bare context.  `test/Succeed/Issue502`, which
    /// this is, and `agda` 2.9.0 accepts it.
    #[test]
    fn a_record_declared_inside_another_record_s_body_still_checks() {
        accepts(
            "module M where\n\
             record R : Set where\n\
            \u{20}\u{20}record S (A : Set) : Set where\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}f : A \u{2192} A\n",
        );
    }

    /// …and the second application still checks its record value.  `agda`
    /// 2.9.0 reports `[UnequalTerms]`.
    #[test]
    fn a_copied_record_module_still_checks_its_record_value() {
        let e = rejects(&format!(
            "{TWO}\
             module Q (A : Set) where\n\
            \u{20}\u{20}record R : Set where\n\
            \u{20}\u{20}\u{20}\u{20}field un : A\n\
             module P = Q Ty\n\
             postulate r2 : Q.R Ty2\n\
             module P\u{2032} = P.R r2\n"
        ));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }
}
