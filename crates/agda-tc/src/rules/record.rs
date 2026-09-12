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
//!   fall-through hands them to `checkDecl`.
//! * **Generalized parameters**, as in [`super::data`].
//! * **A field with non-default cohesion.**  Upstream rewrites the projection's
//!   parameter telescope with `inverseApplyCohesion`; that rewrite is not
//!   ported, and guessing would be a wrong accept.
//! * ~~**The record module and its section.**~~  `addSection
//!   (qnameToMName name)` now runs at the head of [`check_rec_def`], through
//!   [`crate::rules::decl::add_section_for`].  It has to: a field's and the
//!   constructor's `QName` live in the *record module*, so without a section
//!   for it `freeVarsToApply` finds none and a use of one from inside an
//!   enclosing parameterised module gets none of its parameters.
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

    // `addSection (qnameToMName name)`: the *record module*, which is where
    // every field's and the constructor's `QName` lives.  Its telescope is the
    // current context, i.e. the enclosing module's parameters; the record's
    // own parameters are not bound yet.
    //
    // The fields' and the constructor's own module names go in too.  That was
    // a *work-around* for the deviation described at the head of
    // `Rules/Data.hs`'s `checkDataDef` — the scope checker built the record
    // module with `fresh_qmodule` rather than `qnameToMName`, so the two were
    // equal to a reader and unequal to `NameId` — and that is now fixed in
    // `concrete_to_abstract::check_data_or_rec_sig`.  What is left is a cheap
    // assertion: a field's module *is* `m`, and `add_section` is idempotent on
    // identical content.  (The constructor of a record with a user-written
    // `constructor` clause lives in the parent module, whose section is the
    // same `Γ` we are standing in, so that one is idempotent too.)
    //
    // **This telescope is short of upstream's.**  `checkRecDef` records
    // `Γ ++ recPars ++ (r : R Γ recPars)`, all hidden, from inside
    // `addRecordVar`; this records `Γ`.  Nothing that reads a *prefix* of a
    // section notices, but a module application reads the whole of it — see
    // `rules::decl::refuse_short_record_section`, which refuses rather than
    // reporting a `ModuleArityMismatch` that is not the user's fault.
    {
        let m = name
            .module_name
            .clone()
            .qualify_m(a::name::ModuleName::from_list(vec![name.name.clone()]));
        crate::rules::decl::add_section_for(tc, m)?;
        for f in &fields {
            crate::rules::decl::add_section_for(tc, f.name.module_name.clone())?;
        }
        let con = match &directives.constructor {
            a::RecordConName::NamedRecCon(c) | a::RecordConName::FreshRecCon(c) => c,
        };
        crate::rules::decl::add_section_for(tc, con.module_name.clone())?;
    }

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

    // The projections.  `tel'` is the parameters (hidden) plus the record
    // variable, so it is built here rather than in `checkRecordProjections`.
    check_record_projections(tc, name, qid, con_head, gamma, &telh, rect, &ftel, fields)?;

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
/* checkRecordProjections                                                     */
/* -------------------------------------------------------------------------- */

/// `checkRecordProjections m r hasNamedCon con tel ftel fs`, minus the clause.
///
/// Registers one `Defn::Function` per field with
///
/// ```text
/// finalt = {Δ} (r : R Δ) -> t[previous fields := their projections of r]
/// ```
///
/// See the module header for why the defining clause is not built.
#[allow(clippy::too_many_arguments)]
fn check_record_projections(
    tc: &mut Tc<'_>,
    r_name: &a::name::QName,
    r: QNameId,
    _con: crate::syntax_internal::ConHeadId,
    gamma: &Telescope,
    telh: &Telescope,
    rect: Type,
    ftel: &Telescope,
    fields: &[FieldSig<'_>],
) -> TCM<()> {
    // `tel` = the (hidden) parameters plus the record variable "self".
    // Upstream inserts it with `Origin RecordSelf` and the record's inferred
    // relevance; the relevance only matters for `--irrelevant-projections`,
    // which is not ported, so the default is used.
    let self_info = {
        let mut info = common::default_arg_info();
        info.origin = common::Origin::RecordSelf;
        info
    };
    let self_name = agda_utils::intern("r");
    let self_dom = term::mk_dom(tc, &self_info, rect);
    let mut tel = telh.clone();
    tel.entries.push(TeleEntry {
        name: self_name,
        dom: self_dom,
    });

    // `projIndex = size tel`, plus `Abstract Projection`'s `size tel + projIndex
    // p` for the enclosing module's parameters.  `projIndex` is how many
    // arguments a projection takes before the record value, and the module
    // parameters are among them.
    let n_tel = tel.len() as u32 + gamma.len() as u32;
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
        // `finalt = telePi tel t''`, then `addConstant`'s `abstract tel'`.
        //
        // A projection is a `Function` whose `funProjection` is a `Projection`
        // with `projIndex = n > 0`, so `addConstant` takes the `fallback`
        // branch of its second arm — `fmap hideOrKeepInstance tel` — and the
        // enclosing module's parameters go in front, hidden.  (The `n == 0`
        // branch, which keeps the *last* binder's hiding, cannot be reached:
        // `index` below is `size telh + 1 + size Γ`, which is at least 1.)
        let finalt = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, t2);
        let finalt = if gamma.is_empty() {
            finalt
        } else {
            let g = crate::rules::data::hide_or_keep_instance_tele(tc, gamma);
            crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &g, finalt)
        };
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
