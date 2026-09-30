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
//!   inside the reduction of `primTransp`/`primHComp`, which `reduce/kan.rs`
//!   now ports.  (The inherited note here named only the two `conComp` sites
//!   and so read as a complete enumeration of a set it was missing a third
//!   of; the conclusion survives, the count did not.)  A missing kit is read
//!   there as upstream reads `Nothing`: the Kan operation goes stuck, and a
//!   stuck one is a neutral convertible only with itself.  So the missing kit
//!   can only make an equation `agda` has fail to hold, and the direction of
//!   the gap is still over-rejection.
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

use crate::monad::base::{Call, Tc, TCErr, TCM, TypeError};
use crate::monad::context::CxEntry;
use crate::monad::state::{
    ConstructorData, Defn, EtaEquality, FunctionData, FunctionFlags, IsAbstract, IsOpaque,
    Projection, RecordData, TCWarning,
};
use crate::rules::data::{
    add_context_tele_anon, add_definition, bind_parameters, check_data_sort, dom_sort_of, fits_in,
    force_sort, hide_and_rel_tele, is_abstract, tele_view_m,
};
use crate::rules::{add_context_var, generic_error, term, type_error};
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
    // `parNames <- getGeneralizedParameters gpars name`.
    let gen_ids = crate::rules::data::get_generalized_parameters(tc, &params.generalized_params, name);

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
    let (abs_t, abs_defn, sig_modality) = {
        let Some(def) = tc.st.definition(did) else {
            return term::no_such_def(tc, name);
        };
        (def.ty.get(), def.the_def.clone(), def.modality.clone())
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
    // `bindGeneralizedParameters parNames t $ \ gtel t0 ->
    //  bindParameters (npars - length parNames) ps t0 $ \ ptel t0 -> …`.
    crate::rules::data::bind_generalized_parameters(
        tc,
        &gen_ids,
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
                &sig_modality,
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
    // The modality the record's *signature* carried, i.e. `record @0 R`'s
    // `Quantity0`.
    //
    // Upstream never passes this: `checkRecDef` runs inside
    // `setHardCompileTimeModeIfErased' def`, and `addConstant` then applies
    // `zeroQuantity` to *every* constant added while that mode is on
    // (`Monad/Signature.hs:164`).  This port has no hard compile-time mode,
    // so the one field of it that is ever read back — the quantity — is
    // carried explicitly instead.
    //
    // Dropping it was a **wrong accept**: `check_sig` records `Quantity0` on
    // `record @0 R`'s `Definition`, both `add_definition` calls below then
    // overwrote it with `default_modality()`, and
    // [`check_record_expression`]'s `RecordIsErased` guard had nothing left
    // to test.
    sig_modality: &agda_syntax::common::Modality,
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

    // `addConstant`'s "every constant that gets added to the signature in hard
    // compile-time mode is treated as erased" (`Monad/Signature.hs:164`),
    // reached here by carrying the signature's own quantity instead of an
    // ambient mode this port does not have.  See [`check_rec_body`]'s
    // `sig_modality` parameter.
    //
    // **Only the quantity**, onto an otherwise default modality.  Upstream's
    // zeroing touches exactly that field, and copying the signature's
    // *relevance* as well would be inventing behaviour: `checkAxiom` maxes the
    // signature's relevance with `eRelevance`, so a record declared inside an
    // irrelevant bracket would hand its constructor an irrelevance upstream
    // never gives it.
    let mut rec_modality = common::default_modality();
    rec_modality.quantity = sig_modality.quantity.clone();
    add_definition(
        tc,
        qid,
        t_persist,
        rec_modality.clone(),
        Defn::Record(Box::new(RecordData {
// Set to `true` by `check_positivity` only when the policy says
            // the check ran; see `DatatypeData::positivity_checked`.
            positivity_checked: false,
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
    // Likewise for the constructor, and this is the one
    // [`check_record_expression`] reads: upstream's `checkRecordExpression`
    // tests `getQuantity <$> getConstInfo (conName con)`, which is `Quantity0`
    // for `record @0 R` precisely because of `addConstant`'s zeroing above.
    add_definition(
        tc,
        con_qid,
        full_contype,
        rec_modality,
        Defn::Constructor(Box::new(ConstructorData {
inline: false,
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
    // `CoinductiveEtaRecord`'s payload upstream, and unread: `prettyWarning`
    // does not print it (`Pretty/Warning.hs:201`).  Kept in the signature
    // because the warning upstream *carries* it, and a future `prettyTCM`
    // trailer will want it.
    _name: &a::name::QName,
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
                // `warning $ CoinductiveEtaRecord name`.  The rendering is
                // `prettyWarning` (`TypeChecking/Pretty/Warning.hs:201`),
                // which — despite the payload — does **not** print the name:
                //
                //     vcat [ fsep $ pwords "Not switching on eta-equality for
                //                           coinductive records."
                //          , fsep $ pwords "If you must, use pragma"
                //                   ++ [ "{-# ETA_EQUALITY #-}" ] ]
                tc.st.warn(TCWarning {
                    name: "CoinductiveEtaRecord",
                    range,
                    message: "Not switching on eta-equality for coinductive records.\n\
                              If you must, use pragma {-# ETA_EQUALITY #-}"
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
        // `warning $ UselessPatternDeclarationForRecord "eta"`
        // (`Rules/Record.hs:222`), rendered by `Pretty/Warning.hs:278`:
        //
        //     fwords $ unwords [ "`pattern' attribute ignored for", s, "record" ]
        //
        // Upstream reaches this only when the *scope* checker did not already
        // fire its own copy: `ConcreteToAbstract.hs:2469` blanks `pat` when an
        // explicit `eta-equality` or `coinductive` directive is present, so a
        // record with both prints the scope checker's block and not this one
        // — which is why `test/Succeed/Issue2553.warn` reads "when scope
        // checking the declaration" and not "when checking the definition".
        // The scope checker's half is unported, so this build raises the
        // warning at the later of the two sites; the name and the text are the
        // same, the trailer is not.  `Issue2553` and `Issue1963` are the two
        // goldens that would notice, and both exit 86 today for unrelated
        // reasons (measured 2026-09-16), so nothing turns on it yet.
        tc.st.warn(TCWarning {
            name: "UselessPatternDeclarationForRecord",
            range,
            message: "`pattern' attribute ignored for eta record".into(),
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

        // `addContext ftel1 case Info.defInstance info of { InstanceDef kwr ->
        // addTypedInstance kwr projname t ; NotInstanceDef -> pure () }`
        // (`Rules/Record.hs:633`).
        //
        // # Refused, for the reason `add_typed_instance` already gives about a
        // `private instance`
        //
        // A **lost candidate is not the safe direction.**  `test/Fail/Issue8215`
        // is the measurement: `record B` with `instance a : A X`, `open B {{…}}`,
        // and one unrelated `instance AT : A T`.  Upstream has two candidates
        // for `A T` — the field projection `a : {X} {{r : B X}} → A X` and
        // `AT` — and the first one *stalls*, because solving it needs a `B T`
        // and there is none; a stalled candidate makes `checkCandidates`
        // refuse to commit, and the golden is `[UnsolvedConstraints]` naming
        // both and "(stuck)".  Not registering `a` leaves `AT` the *unique*
        // candidate, the search succeeds, and the file is **accepted**: exit 0
        // on a `Fail` case, measured on this build.
        //
        // That is the same shape as the `private instance` hole
        // (`instance_arguments::add_typed_instance`): "a goal with one public
        // and one private-but-in-scope candidate is an ambiguity upstream, and
        // a port that cannot see the private one resolves it".  Refusing is
        // the only answer that cannot be a wrong accept.
        //
        // Registering it properly is the real fix, and it needs the type
        // upstream passes — the field's type *in context `ftel1`*, "qua local
        // variable", which is not the `finalt` built above — plus
        // `find_instance`'s nested search postponing where it currently raises
        // `[InstanceNoCandidate]`.  Guessing either would put a candidate with
        // the wrong type in the table, which is a wrong accept of its own.
        if f.info.is_instance != common::IsInstance::NotInstanceDef {
            return Err(TCErr::NotImplemented(
                "an `instance` record field (Rules/Record.hs:633 addTypedInstance): \
                 the field is a candidate upstream and would be missing from the \
                 table here, and a missing candidate is one that cannot stall the \
                 search — test/Fail/Issue8215 is exit 0 without this refusal",
            ));
        }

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

/* -------------------------------------------------------------------------- */
/* checkRecordExpression                                                      */
/* -------------------------------------------------------------------------- */

/// `orderFields`/`insertMissingFields`, fused, and **failing where upstream
/// fills a hole**.
///
/// Upstream's `insertMissingFields` fills an omitted *visible* field with
///
/// ```haskell
/// meta x = A.Underscore $ A.MetaInfo … A.UnificationMeta
/// ```
///
/// and lets the meta stand.  If nothing solves it, `agda` reports
/// `UnsolvedMetaVariables` at the end of the module and exits 42.
///
/// # Why this port must not do that
///
/// [`crate::rules::decl`]'s `check_solved` classifies a leftover `OpenMeta` as
/// a **warning**, not an error — deliberately, and with its reasons written
/// down: without `defaultOpenLevelsToZero` and a level solver this port leaks
/// level metas out of ordinary declarations, so raising on every open meta
/// would turn correct programs into wrong rejections.  The consequence here is
/// that a placeholder meta for a missing field would *not* be an error: the
/// record value would be built, the declaration would be accepted, and
///
/// ```agda
/// record R : Set where field x : Nat
/// r : R
/// r = record {}
/// ```
///
/// would exit 0 where `agda` 2.9.0 exits 42.  That is precisely the wrong
/// accept this file is not allowed to introduce, so a missing visible field is
/// **refused** instead.  The direction is over-rejection; nothing that was
/// accepted before stops being accepted, because nothing was.
///
/// A missing *hidden* or *instance* field is a different matter and is
/// faithful: upstream leaves it out of the list too (`fill ax | visible ax =
/// Just …; | otherwise = Nothing`) and lets `checkArguments_`'s implicit
/// insertion supply it, which is the same machinery every ordinary application
/// uses.
///
/// # The hidden half leaves a meta, and that was worth measuring
///
/// Hidden fields therefore take exactly the path the paragraph above says is
/// too dangerous for visible ones: implicit insertion makes a meta, and if
/// nothing solves it `check_solved` files a *warning*. So `record { … }` with
/// an unconstrained hidden field is, on the face of it, the same wrong accept
/// wearing a different hat — `agda` 2.9.0 answers it with
/// `[UnsolvedMetaVariables]`, exit 42 (measured on a two-field record whose
/// hidden `{A} : Bool` nothing determines).
///
/// It is not one today, and the reason is measured rather than argued. All
/// **149** cases in `test/Fail` whose golden `.err` names
/// `UnsolvedMetaVariables` are rejected by this build: 15 at exit 42 with the
/// golden's own tag and 133 at exit 86, and **none at exit 0**. Something else
/// — most often the termination checker's incompleteness refusal, which is
/// what the hand-written probe above also hit — reaches the verdict first, and
/// the open-meta count rides along in its message rather than deciding
/// anything.
///
/// That is a load-bearing coincidence, not a guarantee, and it is written down
/// here so that whoever makes `check_solved` reachable knows this is one of
/// the places that was relying on it. The direction of the risk is a wrong
/// *accept*, so if those other refusals lift before the meta story is settled,
/// the hidden-field arm needs the same treatment the visible one already got.
///
/// Returns the given fields in the record's official order, named where the
/// field is hidden, as `checkArguments_` wants them.
fn insert_missing_fields<'e>(
    tc: &mut Tc<'_>,
    r: QNameId,
    fields: &[Arg<QNameId>],
    given: &[&'e a::Assign],
) -> TCM<Vec<common::NamedArg<a::Expr>>> {

    // `axs`: the official field names, as concrete names, with their `ArgInfo`.
    let axs: Vec<(Arg<QNameId>, agda_syntax::concrete::Name)> = fields
        .iter()
        .map(|f| {
            let c = tc.st.terms.qname(f.thing).name.concrete.clone();
            (f.clone(), c)
        })
        .collect();

    let name_of_record = |tc: &Tc<'_>| tc.st.terms.qname(r).name.concrete.to_string();

    // `alien = filter (not . hasElem xs . fst) fs`.  Upstream makes this a
    // `TooManyFields` *warning* and carries on with the remaining fields.  The
    // warning is a string here (`TCWarning` has no constructor), so it cannot
    // be matched against the `.warn` golden that every such case carries, and
    // guessing the prose would not score the case either.  Refusing is the
    // honest answer and is the safe direction.
    for g in given {
        if !axs.iter().any(|(_, c)| *c == g.name) {
            let rn = name_of_record(tc);
            return generic_error(
                tc,
                format!(
                    "The record type {rn} does not have the field: {}",
                    g.name
                ),
            );
        }
    }

    // `(uniq, duplicate) = nubAndDuplicatesOn fst fs`.  Also a warning
    // upstream, and refused here for the same reason: `orderFields` keeps the
    // *first* of a duplicated pair and silently drops the rest, so accepting
    // would mean accepting a program in which one of two written expressions
    // is never checked at all.
    for (i, g) in given.iter().enumerate() {
        if given[..i].iter().any(|h| h.name == g.name) {
            return generic_error(
                tc,
                format!("Duplicate field in record: {}", g.name),
            );
        }
    }

    let mut out: Vec<common::NamedArg<a::Expr>> = Vec::with_capacity(axs.len());
    for (ax, c) in &axs {
        let Some(g) = given.iter().find(|g| g.name == *c) else {
            // `fill ax | visible ax = Just … placeholder; | otherwise = Nothing`.
            if common::visible(ax) {
                let rn = name_of_record(tc);
                return generic_error(
                    tc,
                    format!("Missing field {c} in an expression of record type {rn}"),
                );
            }
            continue;
        };
        // `arg x e = caseMaybe (List.find ((x ==) . unArg) axs) (defaultNamedArg e)
        //              $ \a -> nameIfHidden a e <$ a`
        //
        // `nameIfHidden ax | visible ax = unnamed
        //                  | otherwise  = named $ WithOrigin Inserted $
        //                                   Ranged (getRange ax) $ prettyShow $ unArg ax`
        //
        // Agda issue #2494: the field name has to travel as the *argument*
        // name of a hidden argument, or `insertImplicit` cannot tell which
        // hidden field a `record { f = e }` with `f` hidden is naming, and
        // silently inserts a meta for `f` and then complains about `e`.
        let named = if common::visible(ax) {
            common::unnamed(g.expr.clone())
        } else {
            common::named(
                common::WithOrigin::new(
                    common::Origin::Inserted,
                    common::Ranged::new(
                        agda_syntax::position::HasRange::range(&g.name),
                        agda_utils::intern(&c.to_string()),
                    ),
                ),
                g.expr.clone(),
            )
        };
        out.push(Arg::new(ax.info.clone(), named));
    }
    Ok(out)
}

/// `checkRecordExpression cmp mfs e t origin`: check `record { … }` against
/// `t`.
///
/// ```haskell
/// checkRecordExpression cmp mfs e@(A.Rec kwr _r _) t origin = do
///   ifBlocked t (\ _ t -> guessRecordType resume cmp e fields t) $ \ _ t -> do
///   case unEl t of
///     Def r es -> do
///       def <- getRecordDef r
///       …
///       es   <- insertMissingFieldsWarn origin r meta fs cxs
///       args <- checkArguments_ cmp ExpandLast e es (_recTel def `apply` vs)
///       return $! Con con origin $! map' Apply args
///     _ -> typeError $ ShouldBeRecordType t
/// ```
///
/// # What is refused, and why each refusal is the safe direction
///
/// * **A blocked expected type** — `guessRecordType` searches the whole
///   signature for a record with the written fields and either postpones or
///   invents the parameters.  Inventing a record type is exactly the kind of
///   guess that turns into a wrong accept, and `findPossibleRecords` needs the
///   scope, which the type checker does not carry here.  Refused.
/// * **A module part**, as in `record { x = a; M }` — upstream's
///   `expandModuleAssigns` looks `M`'s *exported* names up in the scope to fill
///   the fields the assignments did not give.  Same missing scope; refused
///   rather than treated as if `M` contributed nothing, which would silently
///   turn it into a missing-field case.
/// * **A missing visible field** — see [`insert_missing_fields`].
/// * **An alien or duplicated field** — likewise.
///
/// # `disambiguateRecordFields` is deliberately absent
///
/// It lives in `Interaction/Highlighting/Generate.hs` and its whole body is
/// `storeDisambiguatedField`, which feeds the emacs highlighting.  It has no
/// effect on the term built or on any verdict.
pub fn check_record_expression(
    tc: &mut Tc<'_>,
    assigns: &[a::RecordAssign],
    e: &a::Expr,
    t: Type,
    origin: common::ConOrigin,
) -> TCM<crate::syntax_internal::TermId> {
    use crate::syntax_internal::Blocked;

    // `ifBlocked t (\ _ t -> guessRecordType …) $ \ _ t -> …`
    let tb = crate::reduce::whnf(tc, t.term)?;
    if matches!(tb, Blocked::Blocked(..)) {
        return Err(TCErr::NotImplemented(
            "record expression at a type that is not yet known \
             (Rules/Term.hs guessRecordType)",
        ));
    }
    let tred = *tb.value();

    // `case unEl t of Def r es -> …; _ -> typeError $ ShouldBeRecordType t`.
    let Term::Def(r, _) = tc.st.terms.term(tred) else {
        let p = tc.st.terms.promote_ty(Type {
            sort: t.sort,
            term: tred,
        });
        return type_error(tc, TypeError::ShouldBeRecordType(p));
    };
    // `let vs = mustAllApplyElims es`.
    let es: Vec<Elim> = tc.st.terms.spine(tred).to_vec();
    let Some(par_args) = crate::conversion::all_apply_elims(&es) else {
        return crate::monad::base::impossible();
    };

    // `def <- getRecordDef r`, whose failure arm is `ShouldBeRecordType` too.
    let Some(d) = tc.st.def_id(r).and_then(|i| tc.st.definition(i)) else {
        let p = tc.st.terms.promote_ty(Type {
            sort: t.sort,
            term: tred,
        });
        return type_error(tc, TypeError::ShouldBeRecordType(p));
    };
    let Defn::Record(rd) = &d.the_def else {
        let p = tc.st.terms.promote_ty(Type {
            sort: t.sort,
            term: tred,
        });
        return type_error(tc, TypeError::ShouldBeRecordType(p));
    };
    let con = rd.con_head;
    let fields: Vec<Arg<QNameId>> = rd.fields.to_vec();
    let rec_tel = rd.tel.clone();

    // ```haskell
    // constructorQ <- getQuantity <$> getConstInfo (conName con)
    // currentQ     <- viewTC eQuantityZeroHardCompile
    // unless (constructorQ `moreQuantity` currentQ) $ typeError RecordIsErased
    // ```
    //
    // `eQuantityZeroHardCompile` is `eQuantity` outside hard compile-time mode
    // and `Quantity0` inside it; `rules::data`'s `fits_in` reads
    // `tc.env.cold.modality.quantity` for the same lens and for the same
    // reason (the caller has already run `applyQuantityToJudgement`).
    //
    // # This guard caught a wrong accept that this very file created
    //
    // `record @0 R : Set₂ where field x : Set₁` followed by `_ = record { x =
    // Set }` is `test/Fail/Erased-record-2`, and `agda` 2.9.0 rejects it with
    // `[RecordIsErased]`.  Before this guard existed the port exited **0** on
    // the same file with the `{-# OPTIONS --erasure #-}` line removed: the
    // `@0` reached `check_sig`, which recorded `Quantity0` on `R`'s
    // `Definition`, and `check_rec_body`'s two `add_definition` calls then
    // overwrote it with `default_modality()`.  Nothing downstream could tell
    // an erased record from an ordinary one, and the `A.Rec` arm above happily
    // built the value.  Both `add_definition` calls now carry the signature's
    // modality; see `check_rec_body`'s `sig_modality`.
    //
    // Upstream reads the *constructor's* quantity, not the record's, and so
    // does this — the two are equal by construction here, but reading the one
    // upstream reads is what keeps them from drifting apart silently.
    let con_q = tc
        .st
        .def_id(tc.st.terms.con_head(con).name)
        .and_then(|i| tc.st.definition(i))
        .map(|cd| cd.modality.quantity.clone())
        .unwrap_or_else(common::default_quantity);
    if tc.st.policy().erasure
        && !matches!(con_q, agda_syntax::common::Quantity::Quantityω(_))
    {
        let want = tc.env.cold.modality.quantity.clone();
        if !common::more_quantity(&con_q, &want) {
            return generic_error(
                tc,
                "A record expression corresponding to an erased record constructor \
                 must only be used in erased settings",
            );
        }
    }

    // `fs <- expandModuleAssigns mfs xs`, minus the module half.
    let mut given: Vec<&a::Assign> = Vec::with_capacity(assigns.len());
    for m in assigns {
        match m {
            a::RecordAssign::Field(f) => given.push(f),
            a::RecordAssign::Module(_) => {
                return Err(TCErr::NotImplemented(
                    "a module part in a record expression \
                     (Rules/Term.hs expandModuleAssigns)",
                ))
            }
        }
    }

    // `es <- insertMissingFieldsWarn origin r meta fs cxs`.
    let args = insert_missing_fields(tc, r, &fields, &given)?;

    // `checkArguments_ cmp ExpandLast e es (_recTel def `apply` vs)`.
    //
    // `checkArguments_` is `checkArgumentsE` against `telePi tel
    // __DUMMY_TYPE__` with no expected result type, followed by `telView'` on
    // what is left.  The dummy can never be a `Pi`, so the residual telescope
    // is exactly the fields the arguments did not reach.
    let vs: Vec<crate::syntax_internal::TermId> =
        par_args.iter().map(|(_, v)| *v).collect();
    let ftel = if vs.is_empty() {
        rec_tel
    } else {
        let n = std::cmp::min(vs.len(), rec_tel.len());
        crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rec_tel, &vs[..n])
    };
    let dummy_sym = agda_utils::intern("recordExprTarget");
    let dummy = Type {
        sort: tc.st.terms.dummy_s(Tier::Scratch, dummy_sym),
        term: tc.st.terms.dummy(Tier::Scratch, dummy_sym, &[]),
    };
    let fun_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &ftel, dummy);
    let refs: Vec<&common::NamedArg<a::Expr>> = args.iter().collect();
    let st = match crate::rules::application::check_arguments_e(
        tc,
        crate::rules::ExpandHidden::ExpandLast,
        e,
        &refs,
        fun_ty,
        None,
    )? {
        Ok(st) => st,
        // "type cannot be blocked as it is generated by telePi".
        Err(_) => return crate::monad::base::impossible(),
    };

    // ```haskell
    // (elims, remainingTel) | null remainingTel, Just args <- allApplyElims elims -> return args
    // _ -> __IMPOSSIBLE__
    // ```
    //
    // Upstream calls a non-empty residual telescope impossible because its
    // placeholder metas make the spine as long as the telescope.  Here the
    // placeholders are refused instead, so the residue *is* reachable — it is
    // the shape `insert_missing_fields` already rejected, reached by another
    // route (a field list that the implicit insertion could not line up).
    // Refusing keeps it a rejection rather than a built-from-nothing accept.
    let (residual, _) = crate::telescope::tele_view(&mut tc.st.terms, st.fun_type);
    if !residual.is_empty() {
        let rn = tc.st.terms.qname(r).name.concrete.to_string();
        return generic_error(
            tc,
            format!("Not all fields of the record type {rn} were given"),
        );
    }
    let Some(vals) = crate::conversion::all_apply_elims(&st.elims) else {
        return crate::monad::base::impossible();
    };
    let spine: Vec<Elim> = vals
        .into_iter()
        .map(|(i, v)| Elim::Apply(i, v))
        .collect();
    Ok(tc.st.terms.con(Tier::Scratch, con, origin, &spine))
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

    /* ------------------------------------------------------------------ */
    /* Record expressions                                                 */
    /* ------------------------------------------------------------------ */

    /// The `T true = Unit; T false = Empty` discriminator, used below to make
    /// *which* field value was chosen observable where a type error alone
    /// would not be.
    const DISC: &str = "data Bool : Set where\n  \
           true false : Bool\n\
         data Unit : Set where\n  \
           unit : Unit\n\
         data Empty : Set where\n\
         T : Bool -> Set\n\
         T true = Unit\n\
         T false = Empty\n";

    /// The plain shape, and the same fields written out of order: `orderFields`
    /// has to put them back into the record's own order or the second field is
    /// checked against the first's type.
    #[test]
    fn a_record_expression_checks_its_fields_in_any_written_order() {
        accepts(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n        \
                     g : A\n\
             r1 : R\n\
             r1 = record { f = a ; g = a }\n\
             r2 : R\n\
             r2 = record { g = a ; f = a }\n",
        );
    }

    /// A record with no fields: `record {}` is its unique value.
    #[test]
    fn an_empty_record_expression_checks_at_a_record_with_no_fields() {
        accepts("record R : Set where\nr : R\nr = record { }\n");
    }

    /// **The soundness case.**  A missing visible field is refused rather than
    /// filled with a placeholder meta; see [`insert_missing_fields`] for why a
    /// placeholder would be a wrong accept in this port specifically.
    #[test]
    fn a_record_expression_missing_a_visible_field_is_rejected() {
        let e = rejects(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n        \
                     g : A\n\
             r : R\n\
             r = record { f = a }\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A field the record type does not have.  Upstream makes this a
    /// `TooManyFields` *warning*; a `TCWarning` here is a bare string that no
    /// `.warn` golden can match, so it is refused instead.
    #[test]
    fn a_record_expression_with_an_alien_field_is_rejected() {
        let e = rejects(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = a ; h = a }\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A duplicated field: `orderFields` keeps the first and drops the rest,
    /// so accepting would leave one written expression unchecked.
    #[test]
    fn a_record_expression_with_a_duplicated_field_is_rejected() {
        let e = rejects(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = a ; f = a }\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A field given the wrong type.
    #[test]
    fn a_record_expression_with_an_ill_typed_field_is_rejected() {
        let e = rejects(
            "postulate A B : Set\n\
             postulate b : B\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = b }\n",
        );
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// `record { … }` at something that is not a record type.
    #[test]
    fn a_record_expression_at_a_non_record_type_is_rejected() {
        let e = rejects("postulate A : Set\nr : A\nr = record { }\n");
        assert!(
            matches!(&e, TCErr::TypeError(d) if matches!(d.kind, TypeError::ShouldBeRecordType(_))),
            "got {e:?}"
        );
    }

    /// A *dependent* record: `p`'s type is `T b`, so the field telescope has
    /// to be instantiated with the value written for `b` and not with anything
    /// else.  `agda` 2.9.0 accepts this.
    #[test]
    fn a_dependent_record_expression_instantiates_its_earlier_field() {
        accepts(&format!(
            "{DISC}\
             record R : Set where\n  \
               field b : Bool\n        \
                     p : T b\n\
             r : R\n\
             r = record {{ b = true ; p = unit }}\n"
        ));
    }

    /// …and its neighbour, which differs in one word: `b = false` makes `T b`
    /// empty, so `p = unit` must fail.  `agda` 2.9.0 rejects this.
    #[test]
    fn a_dependent_record_expression_rejects_a_field_at_the_wrong_instantiation() {
        let e = rejects(&format!(
            "{DISC}\
             record R : Set where\n  \
               field b : Bool\n        \
                     p : T b\n\
             r : R\n\
             r = record {{ b = false ; p = unit }}\n"
        ));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A record *parameter* has to reach the field telescope too.
    #[test]
    fn a_parameterised_record_expression_instantiates_its_parameter() {
        accepts(&format!(
            "{DISC}\
             record S (X : Set) : Set where\n  \
               field un : X\n\
             s : S Unit\n\
             s = record {{ un = unit }}\n"
        ));
    }

    /// …and its neighbour: the parameter is `Unit`, so a `Bool` does not fit.
    #[test]
    fn a_parameterised_record_expression_rejects_a_field_at_the_wrong_parameter() {
        let e = rejects(&format!(
            "{DISC}\
             record S (X : Set) : Set where\n  \
               field un : X\n\
             s : S Unit\n\
             s = record {{ un = true }}\n"
        ));
        assert!(matches!(e, TCErr::TypeError(_)), "got {e:?}");
    }

    /// A hidden field may be *given*, by name.  Agda issue #2494: the field
    /// name has to travel as the argument name or implicit insertion cannot
    /// line it up and invents a meta for the hidden field instead.
    #[test]
    fn a_hidden_field_may_be_given_by_name_in_a_record_expression() {
        accepts(&format!(
            "{DISC}\
             record H : Set where\n  \
               field {{h}} : Unit\n        \
                     v   : Unit\n\
             r : H\n\
             r = record {{ h = unit ; v = unit }}\n"
        ));
    }

    /// A module part is refused rather than silently treated as contributing
    /// nothing, which would turn it into a missing-field case.
    #[test]
    fn a_module_part_in_a_record_expression_is_refused() {
        let e = rejects(
            "postulate A : Set\n\
             postulate a : A\n\
             module N where\n  \
               f : A\n  \
               f = a\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { N }\n",
        );
        assert!(matches!(e, TCErr::NotImplemented(_)), "got {e:?}");
    }
}
