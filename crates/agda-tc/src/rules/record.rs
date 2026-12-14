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
//! * ~~**A non-field declaration among the fields.**~~  Ported.  Upstream's
//!   `recordConstructorType` turns `open`/`let`/definitions that appear
//!   *between* field signatures into `TLet` entries of `contel`, and
//!   [`check_field_telescope`] checks them with `checkLetBindings`, so a later
//!   field type sees the value inlined.  Every non-field declaration of the
//!   body — between fields or after the last — is then handed to the caller's
//!   `check_decl` *in source order* by [`check_record_projections`], exactly
//!   as upstream's `checkProjs` fall-through hands it to `checkDecl`, and in
//!   upstream's context: `modifyContextInfo (hideOrKeepInstance …) $
//!   addRecordVar $ withCurrentModule m` ([`in_record_module_context`]).
//!   Two kinds of `let` stay refused: a module application (`open M A`
//!   before a field, `LetApply`) and an `instance` definition, whose let-bound
//!   candidate the instance search does not collect.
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
//!   `RecordData::comp` stays `None`.  The `recComp` kit of a record with eta
//!   or copattern matching is *not* generated but computed at its use, by
//!   `crate::primitive::cubical::kan::record_kit` (see there for why that is
//!   the same reduct); `conComp` (field-less records) and the `NoEta
//!   PatternMatching` `recComp` are still not built, and the Kan operations
//!   refuse wherever they would read them.  The paragraphs below predate the
//!   port of `primTransHComp` and describe why the gap was unobservable
//!   *then*.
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
//!
//! A reader that needs the clause itself (reflection's `getDefinition`)
//! rebuilds it on demand with [`projection_clause`].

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
    add_context_tele_anon, add_definition, check_data_sort, dom_sort_of, fits_in,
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
    if let Some(rs) = tc.st.printing.def_name_ranges.as_mut() {
        rs.insert(qid, agda_syntax::position::HasRange::range(name));
    }
    if pc == PositivityCheck::NoPositivityCheck {
        tc.st.printing.no_positivity_check.insert(qid);
    }
    // `CheckRecDef (getRange name) …` (`Rules/Record.hs:91`).
    let nr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(name));
    crate::rules::term::hl_call_at(tc, || agda_syntax::position::HasRange::range(name), |tc| {
        tc.trace_call_ranged(Call::CheckRecDef(qid), nr, |tc| {
            check_rec_def_go(
                tc, qid, i, name, pc, uc, force_eta, directives, params, contel, decls, check_decl,
            )
        })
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
    // The fields, and every other declaration of the body, in source order.
    //
    // Upstream's `checkProjs` walks `fields` — the *whole* record body — once,
    // and a declaration that is not an `A.Field` falls through to `checkDecl`
    // wherever it sits (`Rules/Record.hs:641`), between two fields as readily
    // as after the last one.  So the body is kept as one list here and
    // [`check_record_projections`] walks it the same way.  The field
    // signatures are also gathered on their own, because the field telescope
    // is checked before any projection exists.
    let mut flat: Vec<&a::Declaration> = Vec::new();
    flatten_scoped(decls, &mut flat);
    let mut fields: Vec<FieldSig<'_>> = Vec::new();
    for d in &flat {
        if let a::Declaration::Field(f) = d {
            fields.push(FieldSig {
                info: &f.info,
                name: &f.name,
                ty: &f.ty,
            });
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
    // `parNames <- getGeneralizedParameters gpars name` (`Rules/Record.hs:110`)
    // and `bindGeneralizedParameters`.
    let par_names =
        crate::rules::data::get_generalized_parameters(tc, &params.generalized_params, qid)?;
    crate::rules::data::bind_generalized_parameters(
        tc,
        &par_names,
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
                &flat,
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
                // The annotation itself stays in the list, ahead of its
                // contents, so that [`check_record_projections`] can do
                // `checkProjs`' `setScope scope` (`Rules/Record.hs:422`).
                out.push(d);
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
    body: &[&a::Declaration],
    check_decl: CheckDecl<'_>,
) -> TCM<()> {
    // The field telescope, checked in the parameter context: `contype <-
    // workOnTypes $ instantiateFull =<< isType_ contel` comes first
    // upstream (`Rules/Record.hs:122`), before the sort is forced, so the
    // metas the field types make are numbered before `forceSort`'s
    // (`Fail/Issue2285-record`'s `Sort _4`).
    let (ftel, field_names) = check_field_telescope(tc, contel, fields)?;

    // `TelV idxTel s <- telView t0; unless (null idxTel) $ typeError $ ShouldBeASort t0`
    let (idx_tel, s_ty) = tele_view_m(tc, t0)?;
    if !idx_tel.is_empty() {
        let p = tc.st.terms.promote_ty(t0);
        return crate::rules::type_error(tc, crate::monad::base::TypeError::ShouldBeASort(p));
    }
    let s = force_sort(tc, s_ty)?;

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
    let contype = crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &ftel, rect_raised);

    let (has_named_con, con_name) = match &directives.constructor {
        a::RecordConName::NamedRecCon(c) => (true, c),
        a::RecordConName::FreshRecCon(c) => (false, c),
    };
    let con_qid = tc.st.terms.intern_qname(con_name.clone());
    // The record constructor's argument types are the fields' types, written
    // in the record's declarations: the part of the source a
    // `NotStrictlyPositive` occurrence in its type was written in
    // (`PrintSites::constructor_ranges`).
    if let Some(rs) = tc.st.printing.constructor_ranges.as_mut() {
        let r = body.iter().fold(agda_syntax::position::Range::None, |acc, d| {
            acc.fuse(&agda_syntax::position::HasRange::range(*d))
        });
        rs.insert(con_qid, r.clone());
        rs.insert(qid, r);
    }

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
    // `EtaEquality YesEta EtaFromPragma` (`Rules/Record.hs:204`): the
    // provenance half, which `unguarded_record` reads.
    if force_eta == ForceRecordEta::YesForceRecordEta {
        tc.st.eta_from_pragma.insert(qid);
    }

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
            // `fitsIn IsRecord_ conName uc` (`Rules/Record.hs:290`).
            universe_check_off: uc == UniverseCheck::NoUniverseCheck,
            termination_off: false,
        })),
    );

    // The record constructor.  `--erasure` would erase the parameters in its
    // type; pragma options are not threaded into `TCState`, so they are not
    // erased, which can only make a *use* of the constructor more demanding.
    let full_contype = crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &telh, contype);
    // `addConstant`'s `Constructor{} -> fmap hideOrKeepInstance tel` arm: the
    // enclosing module's parameters go in front, hidden.
    let full_contype = if gamma.is_empty() {
        full_contype
    } else {
        let g = crate::rules::data::hide_or_keep_instance_tele(tc, gamma);
        crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &g, full_contype)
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

    // ```haskell
    // -- Declare the constructor as eligible for instance search
    // case Info.defInstance i of
    //   InstanceDef r -> setCurrentRange r $ addTypedInstance r conName contype
    //   NotInstanceDef -> pure ()
    // ```
    // (`Rules/Record.hs:280-287`).  `record ⊤ : Set where instance
    // constructor tt` (`Agda.Builtin.Unit`) is the instance every
    // `{{_ : ⊤}}` — and every `fromNat` literal whose `Constraint` is `⊤` —
    // is solved by.  The scope checker refuses an instance constructor of a
    // non-public record, so the public access passed here is the
    // constructor's own.
    if i.is_instance != common::IsInstance::NotInstanceDef {
        let Some(d) = tc.st.def_id(con_qid) else {
            return crate::monad::base::impossible();
        };
        // `InstanceDef r -> setCurrentRange r $ addTypedInstance r …`
        // (`Rules/Record.hs:280-285`): the `instance` keyword's range, where
        // the warnings of an unusable instance are reported.
        let con_range = match &i.is_instance {
            common::IsInstance::InstanceDef(kwr) => kwr.the_kw_range().clone(),
            common::IsInstance::NotInstanceDef => agda_syntax::position::Range::None,
        };
        let range = tc.st.side.intern_range(con_range);
        crate::instance_arguments::add_typed_instance(
            tc,
            con_qid,
            d,
            full_contype.get(),
            &common::Access::PublicAccess,
            range,
        )?;
    }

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
    check_data_sort(tc, qid, s)?;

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
    //
    // **One context, too, and that is load-bearing.**  The section records the
    // checkpoint it was added under, and `moduleParamsToApply` reaches the
    // record module's parameters through it.  Upstream adds the section under
    // the first `addRecordVar` and then re-points it with `setModuleCheckpoint
    // m cp` under the second (`Rules/Record.hs:375`), so a declaration of the
    // body sees the section's variables at the checkpoint *it* is under.  This
    // port has no separate module-checkpoint table (the checkpoint lives on
    // the `Section`), so the section is added inside the very context the
    // walk then runs in: one `addRecordVar`, one checkpoint, and the
    // re-pointing is the identity.  Adding it outside — as this did while no
    // declaration ever ran inside — leaves every parameter one binder short.
    // ```haskell
    // -- A record is irrelevant if all of its fields are.
    // -- In this case, the associated module parameter will be irrelevant.
    // -- See issue #392.
    // -- Unless it's been declared coinductive or no-eta-equality (#2607).
    // recordRelevance
    //   | Just NoEta{} <- eta         = relevant
    //   | CoInductive <- conInduction = relevant
    //   | null (telToList ftel)       = relevant    -- #6270
    //   | otherwise                   = minimum $ irrelevant : map' getRelevance (telToList ftel)
    // ```
    // (`Rules/Record.hs:185-193`; `eta` is the *declared* directive.)
    let record_relevance = if matches!(
        directives.has_eta.as_ref().map(|r| &r.thing),
        Some(HasEta::NoEta(_))
    ) || con_induction == Induction::CoInductive
        || ftel.is_empty()
    {
        common::relevant()
    } else {
        let mut rel = common::irrelevant();
        for e in &ftel.entries {
            let r = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.relevance.clone();
            if r < rel {
                rel = r;
            }
        }
        rel
    };
    let sec_tel = record_module_telescope(tc, gamma, &telh, rect, record_relevance);
    let m_id = tc.st.side.intern_module(m.clone());
    in_record_module_context(tc, &sec_tel, m_id, |tc| {
        crate::monad::signature::add_section(tc, m, sec_tel.clone())?;
        // The projections, with the body's other declarations checked
        // between them.
        check_record_projections(
            tc, name, qid, con_head, &sec_tel, rect, &ftel, fields, body, check_decl,
        )
    })?;
    // ```haskell
    // -- The confluence checker needs to know what symbols match against
    // -- the constructor.
    // modifySignature $ updateDefinition conName $ \def ->
    //   def { defMatchable = Set.fromList $ map' unDom fs }
    // ```
    // (`Rules/Record.hs:391`).  Without it step 3 of the confluence check of
    // a rule on the constructor never meets the projections' clauses
    // (Fail/Issue3538-2-record was exit 0).
    let fs: Vec<QNameId> = match tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
        Some(Defn::Record(rd)) => rd.fields.iter().map(|f| f.thing).collect(),
        _ => return crate::monad::base::impossible(),
    };
    let cname = tc.st.terms.con_head(con_head).name;
    if let Some(d) = tc.st.def_id(cname) {
        let set: rustc_hash::FxHashSet<QNameId> = fs.into_iter().collect();
        tc.st.patch_defn(d, crate::monad::state::DefnPatch::DefMatchable(set));
    }
    Ok(())
}

/// `modifyContextInfo (hideOrKeepInstance . maybeErase) $ addRecordVar $
/// withCurrentModule m $ …` (`Rules/Record.hs:362-367`): the context
/// `checkProjs` runs `checkDecl` in.
///
/// `sec_tel` is [`record_module_telescope`]'s value, which *is* that context
/// read as a telescope — the enclosing module's parameters and the record's
/// own, hidden, then the record variable — so the current context (Γ and the
/// record's parameters, as `bindParameters` left them) is replaced entry for
/// entry by the first `size sec_tel - 1` entries and the record variable is
/// bound on top.  Using the section's own telescope rather than re-deriving it
/// is what keeps a definition made here re-applicable: `addConstant`
/// abstracts over the context and `freeVarsToApply` re-applies the section,
/// so the two must be one telescope (`rules::decl`'s `size Γ == length
/// (freeVarsToApply name)` guards check exactly that).
///
/// The record variable has no source name (upstream's `addRecordNameContext`
/// binds a fresh one), so nothing written in the body resolves to it
/// directly; a field name resolves to its projection, which `freeVarsToApply`
/// applies to this variable.  The parameters keep their `VarStack` entries,
/// and with them the undivided modalities a use of one is checked against.
fn in_record_module_context<R>(
    tc: &mut Tc<'_>,
    sec_tel: &Telescope,
    m: crate::monad::base::ModuleId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some((self_entry, params)) = sec_tel.entries.split_last() else {
        return crate::monad::base::impossible();
    };
    if params.len() != tc.env.context.len() as usize {
        return crate::monad::base::impossible();
    }
    let mut cx = crate::monad::context::Context::empty();
    for e in params {
        cx.push(CxEntry {
            name: e.name,
            dom: e.dom,
        });
    }
    let self_entry = CxEntry {
        name: self_entry.name,
        dom: self_entry.dom,
    };
    tc.scoped(
        |e| e.context = cx,
        |tc| {
            // `addRecordNameContext`'s `setNotInScope <$> freshRecordName`
            // (`Monad/Context.hs:393`): a fresh `NameId` that no source name
            // resolves to, but one `getContextNames` can still name — a `with`
            // in the record body rebuilds its parameter patterns from it
            // (`Succeed/Issue1759`, `Issue1934`).  `None` here made that
            // `with` refuse "a parameter with no recoverable name".
            let r_id = tc.st.fresh_name_id();
            // The `setNotInScope`: what Mimer's `getLocalVarTerms` and the
            // context printers read off the name.
            agda_syntax::scope::monad::note_not_in_scope_binder(r_id);
            add_context_var(tc, Some(r_id), self_entry, |tc| {
                crate::rules::decl::with_current_module(tc, m, k)
            })
        },
    )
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
    // `etaenabled <- etaEnabled` (`Rules/Record.hs:199`, `optEta`):
    // `--no-eta-equality` makes a directive-less inductive record no-eta.
    let eta_enabled = tc.st.pragma_options().eta;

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
                    deferred: false,
                    terms: crate::monad::state::PrintedTerms::No,
            context: None,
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
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            context: None,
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
                // `isType_` of the dummy target, which has no range: at the
                // `Interactive` level its `traceCall (IsType_ e)` clears and
                // re-highlights the enclosing call's range.
                crate::interaction::highlighting::highlight_as_type_checked(
                    tc,
                    || agda_syntax::position::Range::None,
                    false,
                    |_| Ok(()),
                )
            } else {
                crate::monad::base::impossible()
            };
        };
        let tb = match b {
            // A `let` (or an `open`, or a module macro) before the last field:
            // `recordConstructorType`'s `mkLet` arm.  `isType_ contel` meets
            // it as a `Pi` telescope entry, and `checkTypedBindings` on a
            // `TLet` is `checkLetBindings` (`Rules/Term.hs`), which binds the
            // names to their *values*: a later field type that mentions one
            // gets the value inlined, so `ftel` holds no trace of the `let`
            // and stays one entry per field.  The whole of `contel` is under
            // `workOnTypes` upstream (`Rules/Record.hs:122`), so the binding is
            // checked under it here too.
            //
            // The declaration itself is checked a *second* time, as an
            // ordinary definition in the record module, by
            // [`check_record_projections`]'s walk of the body — that is the
            // copy the rest of the program sees, exactly as upstream.
            a::TypedBinding::TLet(l) => {
                let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
                // A let-bound *instance* is a candidate for every instance
                // goal in the later field types (`InstanceArguments.hs:165`,
                // "get let bindings").  `check_let_bindings` records it as
                // one (`add_let_binding`'s `isInstance info`), and
                // `instance_arguments::let_candidates` collects it; a missing
                // candidate would not be the safe direction (it turns an
                // ambiguity into a unique solution), which
                // `scripts/record-let-instance-oracle`'s
                // `RejRecLetInstanceAmbig` pins.  `test/Succeed/Issue2117`
                // and `Cubical.Algebra.CommAlgebra.Base` are the shapes.
                return crate::rules::modality::work_on_types(tc, |tc| {
                    term::check_let_bindings(tc, &bs, |tc| go(tc, rest_b, fields, tel, names))
                });
            }
            a::TypedBinding::TBind(tb) => tb,
        };
        let Some((f, rest_f)) = fields.split_first() else {
            return crate::monad::base::impossible();
        };
        // The field's `@tactic` reaches here on the constructor telescope's
        // binder (`TBind r (TypedBindingInfo tac fin) xs e`).  `isType_
        // contel` checks it as `checkTypedBindings` does any `Pi` binder's:
        // `tac <- traverse (checkTacticAttribute lamOrPi) …`, before the
        // domain, in the context outside the binding (`Rules/Term.hs:391`),
        // and `setTacRewTel` puts it on the `Dom`.  So it is on `ftel`, hence
        // on the constructor type and `recTel` (an omitted hidden field of a
        // record expression or constructor application runs it), and
        // `setTactic` (`Rules/Record.hs:169`) copies it to `recFields`, which
        // `splitResultRecord` reads back from `recTel` (`coverage::split`).
        // Only the binder's attribute is read, as upstream reads only `ftel`'s.
        // This port's scope checker does not copy it onto the field's
        // `DefInfo` (measured: empty there), so the converse shape, a
        // declaration attribute with no binder one, is refused as unexpected.
        if !f.info.tactic.is_empty() && tb.info.tactic.is_empty() {
            return Err(TCErr::NotImplemented(
                "@tactic on a record field declaration but not its constructor binder",
            ));
        }
        let tac = match tb.info.tactic.the_tactic_attribute() {
            None => None,
            Some(r) => Some(crate::rules::modality::work_on_types(tc, |tc| {
                term::check_tactic_attribute(tc, &r.thing)
            })?),
        };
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
        // `namedBindsToTel1`'s `domFromNamedArgName`: the field name labels the
        // constructor's argument (`forceName`).
        let dom = term::mk_dom_named(tc, &x.info, Some(&term::forced_dom_name(x)), a);
        // `setTacRewTel tac rew`: one binder per `TBind`, so nothing to raise past.
        let dom = match tac {
            None => dom,
            Some(t) => {
                let dm = crate::syntax_internal::Dom { tactic: Some(t), ..*tc.st.terms.dom(dom) };
                tc.st.terms.alloc_dom(Tier::Scratch, dm)
            }
        };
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
    // `isType_ contel`: `traceCall (IsType_ contel)`, at `getRange contel`.
    let r = agda_syntax::position::HasRange::range(contel);
    let cr = crate::monad::base::CallRange::of(r.clone());
    // With no field, `contel` is the dummy alone (`A.mkPi _ [] e = e`), whose
    // `isType_` is the one `go` makes at the end.
    let r2 = r.clone();
    let run = |tc: &mut Tc<'_>| {
        tc.with_display_range_only(&r, |tc| {
            tc.trace_call_ranged(Call::IsTypeCall, cr, |tc| go(tc, &binders, fields, &mut tel, &mut names))
        })
    };
    if binders.is_empty() {
        run(tc)?;
    } else {
        term::hl_call_at(tc, || r2, run)?;
    }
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
    record_relevance: common::Relevance,
) -> Telescope {
    // `Γ` is hidden here even though `addConstant` leaves it visible on the
    // record *type*: a section is a context, and this context went through
    // `hideOrKeepInstance`.  That is upstream's issue #1759 — "setting all
    // parameters hidden in the record section telescope changes the
    // semantics" — resolved in favour of hiding them.
    let mut tel = crate::rules::data::hide_or_keep_instance_tele(tc, gamma);
    tel.entries.extend(telh.entries.iter().copied());
    // The record variable "self": `setOrigin RecordSelf $ setRelevance
    // recordRelevance defaultArgInfo` (`Rules/Record.hs:331`).  It is added
    // *after* `modifyContextInfo`, so unlike the parameters it stays visible —
    // which is why `open R r` takes `r` positionally.
    let self_info = {
        let mut info = common::default_arg_info();
        info.origin = common::Origin::RecordSelf;
        info.modality.relevance = record_relevance;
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
    body: &[&a::Declaration],
    check_decl: CheckDecl<'_>,
) -> TCM<()> {
    // `projIndex = size tel`, plus `Abstract Projection`'s `size tel + projIndex
    // p` for the enclosing module's parameters — which are already in `tel`,
    // so this is `size tel` again.  `projIndex` is how many arguments a
    // projection takes before the record value, and the module parameters are
    // among them.
    let n_tel = tel.len() as u32;
    // `vs`: the projections of the record variable, innermost first.
    let mut vs: Vec<crate::syntax_internal::TermId> = Vec::new();

    // `checkProjs ftel1 ftel2 vs fs`, walking the whole body: a field takes
    // the next entry of `ftel` (`Rules/Record.hs:426`), and anything else is
    // `checkDecl d` (`:641`) — in the record module's context, which the
    // caller has entered ([`in_record_module_context`]).  A declaration
    // therefore sees exactly the projections of the fields above it.
    let mut next_field = 0usize;
    for d in body {
        // `checkProjs … (A.ScopedDecl scope fs' : fs) = setScope scope >>
        // checkProjs … (fs' ++ fs)`; the contents follow in `body`.
        if let a::Declaration::ScopedDecl(s) = d {
            crate::rules::term::set_scope(tc, &s.scope);
            continue;
        }
        if !matches!(d, a::Declaration::Field(_)) {
            check_decl(tc, d)?;
            continue;
        }
        let idx = next_field;
        next_field += 1;
        // `recordConstructorType` makes one telescope entry per field, so the
        // three lists are in step; anything else is a scope-checker bug.
        let (Some(e), Some(f)) = (ftel.entries.get(idx), fields.get(idx)) else {
            return crate::monad::base::impossible();
        };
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
            like_orig: None,
        }));
        // `defaultDefn ai' projname …`, `ai'` being the field's own
        // `ArgInfo` with an `@ω` quantity re-marked as inferred
        // (`Rules/Record.hs:607-615`).  So an irrelevant field's projection
        // is an irrelevant definition, and `checkRelevance'` reports
        // `ProjectionIsIrrelevant` for any use of it (no
        // `--irrelevant-projections`).  With `default_modality()` here a
        // `.x` field's projection was usable relevantly.
        let proj_modality = {
            let mut m = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.clone();
            if let common::Quantity::Quantityω(_) = m.quantity {
                m.quantity = common::Quantity::Quantityω(common::QωOrigin::QωInferred);
            }
            m
        };
        add_definition(
            tc,
            proj_qid,
            finalt,
            proj_modality,
            Defn::Function(Box::new(fun)),
        );
        // `{ defArgOccurrences = [StrictPos] }` (`Rules/Record.hs:625`): the
        // record value occurs strictly positively in its projection.  The
        // positivity analysis reads this when it meets `r .p` — `unSpine`
        // makes that `Def p [Apply r]`, so index 0 *is* the record value, not
        // the first parameter.  Left empty, `r` would count as `Mixed` there,
        // and a strictly positive type reached through a projection would be
        // rejected (`scripts/positivity-proj-oracle.sh`, `AccProjPositive`).
        //
        // Upstream follows this with `computePolarity [projname]`; that is
        // *not* ported here, so the projection's `polarity` stays `[]`, which
        // `compareElims` reads as all-`Invariant` — never a skipped argument.
        if let Some(pd) = tc.st.def_id(proj_qid) {
            tc.st
                .patch_defn(pd, crate::monad::state::DefnPatch::DefArgOccurrences(vec![
                    crate::positivity::occurrence::Occurrence::StrictPos,
                ]));
        }

        // ```haskell
        // addContext ftel1 case Info.defInstance info of
        //   InstanceDef kwr -> addTypedInstance kwr projname t
        //   NotInstanceDef  -> pure ()
        // ```
        // (`Rules/Record.hs:630-636`).
        //
        // A **lost candidate is not the safe direction**, so this must run:
        // `test/Fail/Issue8215` (`record B` with `instance a : A X`, `open B
        // {{…}}`, an unrelated `instance AT : A T`) is ambiguous upstream only
        // because `a` is a second candidate for `A T`.
        //
        // `t` is the field's type "qua local variable", in `Δ, ftel1`, and
        // upstream adds `ftel1` on top of the record module's context — which
        // also binds the record variable, so the two disagree by one binder
        // below `ftel1`.  `addTypedInstance` reads `t` only through
        // `getOutputTypeName` (the class: the head after `whnf`, past the
        // hidden/instance `Pi`s); the candidate's *type* is read back from
        // the signature by `candidate` (`defType` at `freeVarsToApply`), so
        // the disagreement cannot reach the search.  This reproduces it
        // exactly by adding the same entries to the same context.
        if f.info.is_instance != common::IsInstance::NotInstanceDef {
            let Some(pd) = tc.st.def_id(proj_qid) else {
                return crate::monad::base::impossible();
            };
            let ftel1 = Telescope { entries: ftel.entries[..idx].to_vec() };
            let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(f.name));
            let access = f.info.access.clone();
            tc.add_context_tele(&ftel1, |tc| {
                crate::instance_arguments::add_typed_instance(tc, proj_qid, pd, t, &access, range)
            })?;
        }

        // `projcall o = Var 0 [Proj o projname]`, consed on for the next field.
        let call = tc
            .st
            .terms
            .var(Tier::Scratch, 0, &[Elim::Proj(ProjOrigin::ProjSystem, proj_qid)]);
        vs.insert(0, call);
    }
    if next_field != ftel.len() || next_field != fields.len() {
        return crate::monad::base::impossible();
    }
    let _ = (r_name, rect);
    Ok(())
}

/// The defining clause `checkRecordProjections` gives a projection
/// (`Rules/Record.hs:540-571`), which this port does not store (see the module
/// header), rebuilt for a reader that needs the clause itself: reflection's
/// `getDefinition` (`quoteDefn`'s `funClauses`).
///
/// ```haskell
/// (ptelList,[rt]) = splitAt' (size tel - 1) telList
/// ptel   = telFromList ptelList
/// conp   = defaultNamedArg $ ConP con cpi $ teleNamedArgs ftel
/// body   = Just $ bodyMod $ var (size ftel2)   -- bodyMod = dontCare if irrelevant
/// cltel  = ptel `abstract` ftel
/// cltype = Just $ Arg ai $ raise (1 + size ftel2) t
/// ```
///
/// `ptel` is the projection's own telescope minus the record value (its type
/// is `telePi tel t''`), and `ftel` the field half of `recTel`, which lives
/// under the same parameters.  `proj_ty` is the projection's type and `x`
/// its name.  `None` when the shapes do not line up (a record whose
/// parameter count is not `projIndex - 1`), which the caller refuses.
///
/// # Deviation
///
/// `clauseType` and `conPType` are left out: the clause is only quoted, and
/// `quoteClause` reads neither.
pub(crate) fn projection_clause(
    tc: &mut Tc<'_>,
    x: QNameId,
    proj_ty: Type,
    p: &Projection,
) -> TCM<Option<crate::syntax_internal::Clause>> {
    use crate::syntax_internal::{Clause, ClauseRecursive, ConPatternInfo, Pattern, PatternInfoId};
    let Some(rid) = tc.st.def_id(p.from_type) else {
        return Ok(None);
    };
    let Some(Defn::Record(rd)) = tc.st.definition(rid).map(|d| d.the_def.clone()) else {
        return Ok(None);
    };
    let nf = rd.fields.len();
    let Some(i) = rd.fields.iter().position(|f| f.thing == x) else {
        return Ok(None);
    };
    let np = (p.index as usize).wrapping_sub(1);
    if p.index == 0 || rd.tel.len() != np + nf {
        return Ok(None);
    }
    // `ptel`: the first `size tel - 1` binders of `finalt = telePi tel t''`.
    let (ptel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, np, proj_ty);
    if ptel.len() != np {
        return Ok(None);
    }
    let mut cltel = ptel;
    cltel.entries.extend(rd.tel.entries[np..].iter().copied());
    // `teleNamedArgs ftel`, as de Bruijn variables of `cltel`.
    let field_pats = crate::rules::lhs::unify::tele_patterns(tc, &cltel).split_off(np);
    let conp = Pattern::ConP(
        rd.con_head,
        Box::new(ConPatternInfo {
            // `PatternInfo cpo []`, `conPRecord = True`, `conPFallThrough =
            // False`, `conPLazy = True`.
            info: PatternInfoId(0),
            record: true,
            fall_through: false,
            ty: None,
            lazy: true,
            prio: 0,
        }),
        field_pats.into_boxed_slice(),
    );
    // `var (size ftel2)`, under `dontCare` for an irrelevant field.
    let mut body = tc.st.terms.var(Tier::Scratch, (nf - 1 - i) as u32, &[]);
    let irrelevant = {
        let e = rd.tel.entries[np + i];
        let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        common::is_irrelevant(&info)
    };
    if irrelevant {
        body = tc.st.terms.dont_care(Tier::Scratch, body);
    }
    Ok(Some(Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel: cltel,
        named_pats: vec![Arg::new(common::default_arg_info(), common::unnamed(conp))]
            .into_boxed_slice(),
        body: Some(body),
        ty: None,
        catchall: common::Catchall::NoCatchall,
        recursive: ClauseRecursive::NotRecursive,
        unreachable: Some(false),
        ellipsis: common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    }))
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
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }
}

/* -------------------------------------------------------------------------- */
/* checkRecordExpression                                                      */
/* -------------------------------------------------------------------------- */

/// `orderFields`/`insertMissingFields` (`TypeChecking/Records.hs:63,141`),
/// fused, as `insertMissingFieldsWarn` calls them from
/// `typeError $ ShouldBeRecordType t` from `checkRecordExpression`, with
/// the printing site of `t` recorded on a run that renders error bodies
/// (`crate::error_pretty`).
fn should_be_record_type<T>(tc: &mut Tc<'_>, t: crate::syntax_internal::Persistent<Type>) -> TCM<T> {
    let site = if crate::error_pretty::recording(tc) {
        crate::error_pretty::record_error_site(tc, &[t.get().term])
    } else {
        0
    };
    let mut e = type_error(tc, TypeError::ShouldBeRecordType(t));
    if let Err(crate::monad::base::TCErr::TypeError(d)) = &mut e {
        d.site = site;
    }
    e
}

/// `checkRecordExpression` (`Rules/Term.hs:1162-1168`):
///
/// ```haskell
/// scope <- getScope
/// let meta x = A.Underscore $ A.MetaInfo (getRange kwr) scope Nothing (prettyShow x) A.UnificationMeta
/// es <- insertMissingFieldsWarn origin r meta fs cxs
/// ```
///
/// An omitted *visible* field is filled with that placeholder underscore
/// (`fill ax | visible ax = Just $ setOrigin Inserted $ unnamed . placeholder
/// <$> ax`), and the meta it becomes is solved by unification or not at all
/// (`test/Succeed/InferrableFields`: `record { unpack = xs }` determines `n`).
///
/// # Why an unsolved placeholder cannot be a wrong accept
///
/// This used to be refused, because an open meta was once only a warning
/// here.  It no longer is: the certificate's `checkSolvedMetas` row
/// (`agda-cli/src/typecheck.rs`) requires every meta of the module to be
/// `InstV` and no live constraint, so a placeholder nothing solves leaves the
/// file unaccepted (exit 86, where `agda` 2.9.0 says
/// `[UnsolvedMetaVariables]`, exit 42).  `scripts/record-fields-oracle.sh`
/// row `RejMissingFieldUnsolved` checks exactly that.  The same row is what
/// covers the hidden-field half, which `checkArguments_`'s implicit insertion
/// fills with a meta in the same way.
///
/// The `scope` is left empty: `check_meta` then skips `setScope`, which is
/// what `setScope` of the scope current at this point would do anyway.
///
/// Returns the given fields in the record's official order, named where the
/// field is hidden, as `checkArguments_` wants them.
fn insert_missing_fields<'e>(
    tc: &mut Tc<'_>,
    r: QNameId,
    fields: &[Arg<QNameId>],
    given: &[&'e a::Assign],
    origin: common::ConOrigin,
    // `getRange kwr`: the `record` keyword's range, for the placeholders.
    kw: &agda_syntax::position::Range,
    // The record expression and the type it is checked against: the live
    // `CheckExprCall`, the frame of `orderFields`' warnings.
    e: &a::Expr,
    t: Type,
) -> TCM<Vec<common::NamedArg<a::Expr>>> {

    // `axs`: the official field names, as concrete names, with their `ArgInfo`.
    let axs: Vec<(Arg<QNameId>, agda_syntax::concrete::Name)> = fields
        .iter()
        .map(|f| {
            let c = tc.st.terms.qname(f.thing).name.concrete.clone();
            (f.clone(), c)
        })
        .collect();

    // `insertMissingFieldsWarn` (`Records.hs:160`): `orderFields`' problems
    // are the benign `TooManyFields` and `DuplicateFields` warnings, raised
    // under the record expression's `CheckExprCall`, and checking carries on
    // with `uniq`'s official fields.  The expression of an alien field, and
    // of every assignment to a field after the first, is dropped unchecked,
    // as upstream drops it (`lookup (unArg ax) uniq`): the `find` below.
    //
    // `unless (orig == ConORecWhere)`: a `record where` offers *every* name
    // its block binds (`recordWhereNames`), so a non-field among them is not
    // an error, it is simply not an assignment — the `distraction` of
    // `test/Succeed/RecordWhere`.
    {
        let official: Vec<agda_syntax::concrete::Name> = axs.iter().map(|(_, c)| c.clone()).collect();
        let names: Vec<agda_syntax::concrete::Name> = given.iter().map(|g| g.name.clone()).collect();
        crate::warning_pretty::record_field_warnings(
            tc,
            r,
            &official,
            &names,
            origin != common::ConOrigin::ConORecWhere,
            e,
            t,
        );
    }

    let mut out: Vec<common::NamedArg<a::Expr>> = Vec::with_capacity(axs.len());
    for (ax, c) in &axs {
        let Some(g) = given.iter().find(|g| g.name == *c) else {
            // `fill ax | visible ax = Just $ setOrigin Inserted $ unnamed . placeholder <$> ax
            //         | otherwise  = Nothing`
            // with `placeholder = meta`:
            // `A.Underscore $ A.MetaInfo (getRange kwr) scope Nothing (prettyShow x) A.UnificationMeta`.
            if common::visible(ax) {
                let placeholder = a::Expr::Underscore(Box::new(agda_syntax::info::MetaInfo {
                    range: kw.clone(),
                    number: None,
                    suggestion: Some(agda_utils::intern(&c.to_string())),
                    kind: agda_syntax::info::MetaKind::UnificationMeta,
                    ..agda_syntax::info::MetaInfo::empty()
                }));
                let mut info = ax.info.clone();
                info.origin = common::Origin::Inserted;
                out.push(Arg::new(info, common::unnamed(placeholder)));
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

/// `findPossibleRecords fields` (`TypeChecking/Records.hs:228`): the records
/// in scope whose field names include every one written.
///
/// ```haskell
/// findPossibleRecords fields = do
///   defs  <- HMap.elems <$> useTC (stSignature . sigDefinitions)
///   idefs <- HMap.elems <$> useTC (stImports   . sigDefinitions)
///   scope <- getScope
///   return $ filter (`isNameInScope` scope) $ cands defs ++ cands idefs
///   where
///     possible def = case theDef def of
///       Record{ recFields = fs } -> Set.isSubsetOf given $
///         Set.fromList $ map' (nameConcrete . qnameName . unDom) fs
///       _ -> False
/// ```
///
/// `None` when the answer cannot be trusted: no `setScope` has run, or the
/// signature holds interface slots that are not decoded yet, any of which
/// could be a further candidate.  A missed candidate turns "several, so
/// postpone" into "exactly one, so commit to it".
fn find_possible_records(
    tc: &Tc<'_>,
    fields: &[agda_syntax::concrete::Name],
) -> Option<Vec<QNameId>> {
    let scope = tc.st.scope_in_scope.as_ref()?;
    let mut out = Vec::new();
    let mut slots = 0usize;
    for d in tc.st.definitions() {
        slots += 1;
        let Defn::Record(rd) = &d.the_def else {
            continue;
        };
        let names: Vec<&agda_syntax::concrete::Name> = rd
            .fields
            .iter()
            .map(|f| &tc.st.terms.qname(*f.un_arg()).name.concrete)
            .collect();
        if !fields.iter().all(|x| names.iter().any(|n| *n == x)) {
            continue;
        }
        if scope.contains(tc.st.terms.qname(d.name)) {
            out.push(d.name);
        }
    }
    if slots != tc.st.definition_count() {
        return None;
    }
    Some(out)
}

/// `guessRecordType resume cmp e fields t` (`Rules/Term.hs:1180`): a record
/// expression at a type that is still blocked.
///
/// ```haskell
/// guessRecordType resume cmp e fields t = do
///   rs <- findPossibleRecords fields
///   case rs of
///     [] -> typeError $ NoKnownRecordWithSuchFields fields
///     [r] -> do
///       def <- instantiateDef =<< getConstInfo r
///       ps  <- freeVarsToApply r
///       let rt = defType def
///       vs  <- newArgsMeta rt
///       target <- reduce $ piApply rt vs
///       s  <- case unEl target of
///         Sort s  -> return s
///         v       -> __IMPOSSIBLE__
///       let inferred = El s $! Def r $! map' Apply (ps ++! vs)
///       v <- checkExpr e inferred
///       coerce cmp v inferred t
///     _:_:_ -> resume
/// ```
///
/// `resume` is `postponeTypeCheckingProblem_ (CheckExpr cmp e t)` from both
/// callers this port has (`checkRecordExpression`, and `checkRecordWhere`
/// without an update, whose `tryinfer` is that same `postpone`).
///
/// # Soundness
///
/// The single-candidate arm *guesses*, but the guess is checked: `coerce`
/// compares the guessed record type with `t`, so a wrong guess is a failed
/// comparison (an over-rejection against an upstream that would have
/// guessed the same), never an accept at the wrong type.
pub(crate) fn guess_record_type(
    tc: &mut Tc<'_>,
    cmp: crate::monad::base::Comparison,
    e: &a::Expr,
    fields: &[agda_syntax::concrete::Name],
    t: Type,
    // `checkRecordWhere`'s `tryinfer` for `record e0 where …`
    // (`Rules/Term.hs:1333-1338`): the `resume` used when several records
    // fit.  `None` is plain `postpone`.
    update: Option<&a::Expr>,
) -> TCM<crate::syntax_internal::TermId> {
    let Some(rs) = find_possible_records(tc, fields) else {
        return Err(TCErr::NotImplemented(
            "a record expression at a type that is not yet known, with no scope \
             installed or with undecoded interface definitions \
             (Rules/Term.hs guessRecordType's findPossibleRecords)",
        ));
    };
    match rs.as_slice() {
        [] => type_error(tc, TypeError::NoKnownRecordWithSuchFields),
        [r] => {
            let r = *r;
            let Some(def) = tc.st.def_id(r).and_then(|i| tc.st.definition(i)).cloned() else {
                return crate::monad::base::impossible();
            };
            let rq = tc.st.terms.qname(r).clone();
            // `ps <- freeVarsToApply r`; `instantiateDef` applies the same.
            let ps = crate::rules::decl::free_vars_to_apply(tc, &rq)?;
            let (rt, _) = crate::rules::decl::instantiate_def(tc, def.ty.get(), def.the_def.clone(), &ps)?;
            // `vs <- newArgsMeta rt`.
            let vs = new_args_meta(tc, rt)?;
            // `target <- reduce $ piApply rt vs`.
            let vterms: Vec<_> = vs.iter().map(|(_, v)| *v).collect();
            let Some(target) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, rt, &vterms)
            else {
                return crate::monad::base::impossible();
            };
            let target = crate::reduce::whnf(tc, target.term)?.ignore();
            let Term::Sort(s) = tc.st.terms.view(target) else {
                return crate::monad::base::impossible();
            };
            // `inferred = El s $ Def r $ map Apply (ps ++ vs)`.
            let mut es: Vec<Elim> = ps;
            for (info, v) in vs {
                es.push(Elim::Apply(info, v));
            }
            let head = tc.st.terms.def(Tier::Scratch, r, &es);
            let inferred = Type { sort: s, term: head };
            let v = term::check_expr(tc, e, inferred)?;
            crate::conversion::coerce(tc, cmp, v, inferred, t)
        }
        _ => {
            // ```haskell
            // tryinfer
            //   | Just e0 <- update = do
            //     (_, trec) <- inferExpr e0
            //     ifBlocked trec (\ _ _ -> postpone) \_ _ -> do
            //       v <- checkExpr' cmp e trec
            //       coerce cmp v trec t
            //   | otherwise = postpone
            // ```
            if let Some(e0) = update {
                let (_, trec) = term::infer_expr(tc, e0)?;
                let b = crate::reduce::whnf(tc, trec.term)?;
                if !matches!(b, crate::syntax_internal::Blocked::Blocked(..)) {
                    let v = term::check_expr_cmp(tc, cmp, e, trec)?;
                    return crate::conversion::coerce(tc, cmp, v, trec, t);
                }
            }
            let expr = tc.st.exprs.intern(e);
            let ty = tc.st.terms.promote_ty(t);
            crate::rules::postpone_type_checking_problem_(
                tc,
                crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
            )
        }
    }
}

/// `newArgsMeta` (`MetaVars.hs`'s `newArgsMetaCtx''` with `condition = const
/// True`): one value meta per leading `Pi` of `t`, each in the modal context
/// its domain asks for (`applyModalityToContext info`), each substituted into
/// the codomain before the next.  A loop, not upstream's recursion.
pub(crate) fn new_args_meta(
    tc: &mut Tc<'_>,
    mut t: Type,
) -> TCM<Vec<(crate::syntax_internal::ArgInfoId, crate::syntax_internal::TermId)>> {
    let mut out = Vec::new();
    loop {
        let head = crate::reduce::whnf(tc, t.term)?.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok(out);
        };
        let a = term::dom_type(tc, dom);
        let info = tc.st.terms.dom(dom).info;
        let m = tc.st.terms.arg_info(info).modality.clone();
        let (x, u) = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
            crate::meta_vars::new_value_meta(tc, a)
        })?;
        // `setMetaNameSuggestion m (suffixNameSuggestion pref (absName
        // codom))`, `pref = ""`: the meta is named after the binder
        // (printing only, as `application::inserted_meta` keeps it).
        tc.st.suggest_meta_name(x, cod.name, false);
        out.push((info, u));
        t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u);
    }
}

/// `expandModuleAssigns mfs xs` (`Rules/Term.hs:1081`): the field assignments
/// the module parts of a record expression supply.
///
/// ```haskell
/// expandModuleAssigns mfs xs = do
///   let (fs , ms) = partitionEithers mfs
///   fs' <- forM (xs List.\\ map' (view nameFieldA) fs) $ \ f -> do
///     pms <- forM ms $ \ m -> do
///       modScope <- getNamedScope m
///       let names = exportedNamesInScope modScope
///       return $ case Map.lookup f names of
///         Just (n :| []) -> Just (m, FieldAssignment f $ killRange $ A.nameToExpr n)
///         _ -> Nothing
///     case catMaybes pms of
///       []        -> return Nothing
///       [(_, fa)] -> return (Just fa)
///       x:y:zs    -> typeError $ AmbiguousField f $ fmap fst $ List2 x y zs
///   return (fs ++! catMaybes fs')
/// ```
///
/// Returns only the module half (`catMaybes fs'`); the caller appends it to
/// the explicit assignments.  A field written explicitly is never looked up in
/// the modules, so an explicit field and a module exporting the same name is
/// not a clash.  An *ambiguous* name inside one module (`n₁ :| n₂ : _`) gives
/// nothing for that module, also as upstream.
///
/// `getNamedScope m` is the snapshot the scope checker stored in
/// [`a::ModuleExports`].  The clash is [`TypeError::AmbiguousField`].
fn expand_module_assigns(
    tc: &mut Tc<'_>,
    mfs: &[a::RecordAssign],
    xs: &[Arg<QNameId>],
) -> TCM<Vec<a::Assign>> {
    use agda_syntax::abstract_syntax::NameToExpr;
    use agda_syntax::position::KillRange;
    let ms: Vec<(&a::ModuleName, &a::ModuleExports)> = mfs
        .iter()
        .filter_map(|m| match m {
            a::RecordAssign::Module(m, xs) => Some((m, xs)),
            a::RecordAssign::Field(_) => None,
        })
        .collect();
    let mut out = Vec::new();
    if ms.is_empty() {
        return Ok(out);
    }
    for x in xs {
        let f = tc.st.terms.qname(x.thing).name.concrete.clone();
        // `xs List.\\ map' (view nameFieldA) fs`.
        let explicit = mfs
            .iter()
            .any(|m| matches!(m, a::RecordAssign::Field(g) if g.name == f));
        if explicit {
            continue;
        }
        let pms: Vec<(&a::ModuleName, a::Assign)> = ms
            .iter()
            .filter_map(|(m, names)| match names.0.get(&f) {
                Some(ns) if ns.len() == 1 => Some((
                    *m,
                    a::Assign {
                        name: f.clone(),
                        expr: ns.head().name_to_expr().kill_range(),
                    },
                )),
                _ => None,
            })
            .collect();
        match pms.len() {
            0 => {}
            1 => out.extend(pms.into_iter().map(|(_, fa)| fa)),
            _ => return crate::rules::type_error(tc, TypeError::AmbiguousField),
        }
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
/// * **A module part**, as in `record { x = a; M }`, is *not* refused: the
///   scope checker snapshots `M`'s exported names into the node, and
///   [`expand_module_assigns`] reads them from there.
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
    cmp: crate::monad::base::Comparison,
    assigns: &[a::RecordAssign],
    e: &a::Expr,
    t: Type,
    origin: common::ConOrigin,
) -> TCM<crate::syntax_internal::TermId> {
    use crate::syntax_internal::Blocked;

    // `ifBlocked t (\ _ t -> guessRecordType …) $ \ _ t -> …`
    let tb = crate::reduce::whnf(tc, t.term)?;
    if matches!(tb, Blocked::Blocked(..)) {
        // `fields = [ x | Left (FieldAssignment x _) <- mfs ]`.
        let fields: Vec<agda_syntax::concrete::Name> = assigns
            .iter()
            .filter_map(|ra| match ra {
                a::RecordAssign::Field(f) => Some(f.name.clone()),
                a::RecordAssign::Module(..) => None,
            })
            .collect();
        return guess_record_type(tc, cmp, e, &fields, t, None);
    }
    let tred = *tb.value();

    // `case unEl t of Def r es -> …; _ -> typeError $ ShouldBeRecordType t`.
    let Term::Def(r, _) = tc.st.terms.view(tred) else {
        let p = tc.st.terms.promote_ty(Type {
            sort: t.sort,
            term: tred,
        });
        return should_be_record_type(tc, p);
    };
    // `let vs = mustAllApplyElims es`.
    let es: Vec<Elim> = tc.st.terms.spine(tred).to_vec();
    let Some(par_args) = crate::conversion::all_apply_elims(&es) else {
        return crate::monad::base::impossible();
    };

    // `def <- getRecordDef r`, whose failure arm is `ShouldBeRecordType` too,
    // at the bare name: `err = typeError $ ShouldBeRecordType (El
    // __DUMMY_SORT__ $ Def r [])` (`Records.hs:210`), which prints `Wrap`,
    // not `Wrap A` (`test/Fail/Issue759a`).
    let bare = |tc: &mut Tc<'_>| {
        let term = tc.st.terms.def(crate::syntax_internal::Tier::Scratch, r, &[]);
        tc.st.terms.promote_ty(Type { sort: t.sort, term })
    };
    let Some(d) = tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
        let p = bare(tc);
        return should_be_record_type(tc, p);
    };
    let Defn::Record(rd) = &d.the_def else {
        let p = bare(tc);
        return should_be_record_type(tc, p);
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

    // `disambiguateRecordFields (map' _nameFieldA $ lefts mfs) (map' unDom
    // $ _recFields def)` (issue #3122), for the highlighting.
    {
        let cxs: Vec<&agda_syntax::concrete::name::Name> = assigns
            .iter()
            .filter_map(|m| match m {
                a::RecordAssign::Field(f) => Some(&f.name),
                a::RecordAssign::Module(..) => None,
            })
            .collect();
        let axs: Vec<QNameId> = fields.iter().map(|f| f.thing).collect();
        crate::interaction::highlighting::disambiguate_record_fields(tc, &cxs, &axs);
    }
    // `fs <- expandModuleAssigns mfs xs`.
    let from_modules = expand_module_assigns(tc, assigns, &fields)?;
    let mut given: Vec<&a::Assign> = Vec::with_capacity(assigns.len() + from_modules.len());
    for m in assigns {
        if let a::RecordAssign::Field(f) = m {
            given.push(f);
        }
    }
    given.extend(from_modules.iter());

    // `es <- insertMissingFieldsWarn origin r meta fs cxs`.
    let kw = match e {
        a::Expr::Rec(x) => agda_syntax::position::HasRange::range(&x.kw),
        a::Expr::RecWhere(x) => agda_syntax::position::HasRange::range(&x.kw),
        _ => agda_syntax::position::HasRange::range(e),
    };
    let args = insert_missing_fields(tc, r, &fields, &given, origin, &kw, e, t)?;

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
    // `checkArguments_ … = postponeInstanceConstraints $ do …`
    // (`Rules/Application.hs:938`): the fields' instance arguments are
    // searched once all the fields are checked, not as each meta is solved.
    let st = match crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        crate::rules::application::check_arguments_e(
            tc,
            crate::rules::ExpandHidden::ExpandLast,
            e,
            &refs,
            fun_ty,
            None,
        )
    })? {
        Ok(st) => st,
        // "type cannot be blocked as it is generated by telePi".
        Err(_) => return crate::monad::base::impossible(),
    };
    crate::rules::application::refuse_head_constraints(&st)?;

    // ```haskell
    // (elims, remainingTel) | null remainingTel, Just args <- allApplyElims elims -> return args
    // _ -> __IMPOSSIBLE__
    // ```
    //
    // Upstream calls a non-empty residual telescope impossible because its
    // placeholder metas make the spine as long as the telescope, and so do
    // `insert_missing_fields`'s here.  The check stays as a refusal rather
    // than an `impossible`: a residue would be a value built from nothing.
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
            match st.terms.view(v) {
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

    /// **The soundness case.**  A missing visible field is filled with a
    /// placeholder meta (`insertMissingFields`).  When nothing solves it, the
    /// meta stays open, and that open meta is what makes the driver's
    /// `checkSolvedMetas` certificate row refuse the module (agda reports
    /// `[UnsolvedMetaVariables]`).  `scripts/record-fields-oracle.sh` checks
    /// the end-to-end verdict; this test checks that the meta really is left open.
    #[test]
    fn a_record_expression_missing_a_visible_field_leaves_an_open_meta() {
        let st = accepts(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n        \
                     g : A\n\
             r : R\n\
             r = record { f = a }\n",
        );
        assert!(st.open_metas().next().is_some(), "nothing should solve g's placeholder");
    }

    /// A missing visible field that a later field's type determines is
    /// solved by unification (`test/Succeed/InferrableFields`).
    #[test]
    fn a_record_expression_missing_an_inferrable_field_solves_it() {
        let st = accepts(
            "postulate A : Set\n\
             postulate a : A\n\
             postulate P : A → Set\n\
             postulate p : P a\n\
             record R : Set where\n  \
               field f : A\n        \
                     g : P f\n\
             r : R\n\
             r = record { g = p }\n",
        );
        assert!(st.open_metas().next().is_none(), "f's placeholder should be solved to a");
    }

    /// A field the record type does not have is the `TooManyFields` warning
    /// (`orderFields`, `Records.hs:77`), and the field is dropped.
    #[test]
    fn a_record_expression_with_an_alien_field_warns() {
        let st = accepts(
            "postulate A : Set\n\
             postulate a : A\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = a ; h = a }\n",
        );
        let names: Vec<&str> = st.warnings().iter().map(|w| w.name).collect();
        assert_eq!(names, ["TooManyFields"]);
    }

    /// A duplicated field is the `DuplicateFields` warning (`Records.hs:79`):
    /// `orderFields` keeps the first assignment and drops the rest unchecked.
    #[test]
    fn a_record_expression_with_a_duplicated_field_warns() {
        let st = accepts(
            "postulate A B : Set\n\
             postulate a : A\n\
             postulate b : B\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = a ; f = b }\n",
        );
        let names: Vec<&str> = st.warnings().iter().map(|w| w.name).collect();
        assert_eq!(names, ["DuplicateFields"]);
    }

    /// The first assignment of a duplicated field is the one checked.
    #[test]
    fn the_first_of_a_duplicated_field_is_checked() {
        let e = rejects(
            "postulate A B : Set\n\
             postulate a : A\n\
             postulate b : B\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { f = b ; f = a }\n",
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

    /// `expandModuleAssigns`: a module part supplies the fields it exports.
    #[test]
    fn a_module_part_in_a_record_expression_supplies_its_fields() {
        accepts(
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
    }

    /// `AmbiguousField`: two module parts exporting the same field.
    #[test]
    fn two_module_parts_exporting_one_field_are_ambiguous() {
        let e = rejects(
            "postulate A : Set\n\
             postulate a : A\n\
             module N where\n  \
               f : A\n  \
               f = a\n\
             module O where\n  \
               f : A\n  \
               f = a\n\
             record R : Set where\n  \
               field f : A\n\
             r : R\n\
             r = record { N ; O }\n",
        );
        assert!(
            matches!(&e, TCErr::TypeError(..)) || format!("{e:?}").contains("Ambiguity"),
            "got {e:?}"
        );
    }
}
