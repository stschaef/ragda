//! Musical coinduction: `Rules/Builtin/Coinduction.hs` (`BUILTIN INFINITY`,
//! `SHARP`, `FLAT`) and `Rules/Application.hs`'s `checkSharpApplication`.
//!
//! The three builtins turn postulates into a coinductive record:
//!
//! * `∞ : ∀ {a} (A : Set a) → Set a` becomes a `Record` with two parameters,
//!   coinductive, no eta (copattern matching only), no positivity check of
//!   its own, and argument occurrences `[Unused, StrictPos]`, so a data type
//!   `D` occurring as `∞ D` is (guardedly) positive;
//! * `♯_ : A → ∞ A` becomes its constructor;
//! * `♭ : ∞ A → A` becomes its one field, a projection.
//!
//! # The two halves go together
//!
//! `♯ e` is **never** elaborated as the constructor applied to `e`.
//! [`check_sharp_application`] lifts it into a fresh definition `c` with the
//! single copattern clause `♭ c = e`, in the current mutual block, and returns
//! `c` applied to the context.  Guardedness is then judged by the ordinary
//! termination checker on that copattern definition: a recursive call under
//! `♯` is a call from `c` that is guarded by the projection `♭`, and an
//! unguarded one is not.  Binding the builtins without the translation would
//! let `♯ e` through as a bare coinductive constructor application, whose
//! guardedness is judged differently — so any other use of `♯` (as an
//! inferred head, unapplied, over-applied) is refused, see
//! [`refuse_bare_sharp`].
//!
//! # Deviations
//!
//! * `♭` is registered like a record field projection here
//!   (`rules::record`): a `Function` with a `Projection` and no clauses,
//!   reduced by the generic projection-of-constructor rule.  Upstream also
//!   gives it the clause `♭ (♯ x) = x`; since `♯` never occurs as a
//!   constructor in a term (above), the clause would have nothing to fire on.
//! * `inFreshModuleIfFreeParams` is not run, for the reason given at
//!   [`crate::rules::def::check_extended_lambda`]: the generated name is
//!   private, and its only reference is the returned `Def c args`, whose spine
//!   is the real context.

use agda_syntax::abstract_syntax::{self as a};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{self, Arg, DataOrRecord, Induction, PatternOrCopattern};
use agda_syntax::scope::base::ResolvedName;

use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::state::{ConstructorData, Defn, EtaEquality, FunctionData, Projection, RecordData};
use crate::positivity::occurrence::Occurrence;
use crate::primitive::build::Build;
use crate::syntax_internal::{ConHead, QNameId, TermId, Tier, Type};

/// `bindPostulatedName builtin x m`: `x` must name a postulate.  Returns its
/// name; `m`'s result is bound by the caller.
fn postulated_name(tc: &mut Tc<'_>, b: BuiltinId, x: &ResolvedName) -> TCM<(QNameId, a::Expr)> {
    let Some(e) = a::resolved_name_to_expr(x) else {
        return Err(crate::rules::builtin::builtin_must_be("BuiltinMustBePostulate", b, "a postulate"));
    };
    let Some(q) = crate::rules::builtin::def_head(tc, &e) else {
        return Err(crate::rules::builtin::builtin_must_be("BuiltinMustBePostulate", b, "a postulate"));
    };
    let is_axiom = tc
        .st
        .def_id(q)
        .and_then(|d| tc.st.definition(d))
        .is_some_and(|d| matches!(d.the_def, Defn::Axiom { .. }));
    if !is_axiom {
        return Err(crate::rules::builtin::builtin_must_be("BuiltinMustBePostulate", b, "a postulate"));
    }
    Ok((q, e))
}

/// The builtin `∞`'s name.
fn inf_name(tc: &Tc<'_>) -> TCM<QNameId> {
    crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinInf)
}

/// `Def q []` for a builtin's name.
fn def_term(tc: &mut Tc<'_>, q: QNameId) -> TermId {
    tc.st.terms.def(Tier::Scratch, q, &[])
}

/// `typeOfInf = hPi "a" (el primLevel) $ (sort $ varSort 0) --> (sort $ varSort 0)`.
fn type_of_inf(tc: &mut Tc<'_>) -> TCM<Type> {
    let lvl = crate::rules::builtin::t_level(tc)?;
    let mut b = Build::new(tc);
    b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let s = b.tm_sort(av);
        let st = b.sort_as_type(s);
        Ok(b.arrow(st, st))
    })
}

/// `typeOfSharp` / `typeOfFlat`:
/// `hPi "a" (el primLevel) $ hPi "A" (sort $ varSort 0) $ X --> Y` with
/// `{X, Y} = {El (varSort 1) (varM 0), El (varSort 1) (primInf <#> varM 1 <@> varM 0)}`,
/// `inf_first` choosing the order (`false`: sharp, `true`: flat).
fn type_of_sharp_or_flat(tc: &mut Tc<'_>, inf_first: bool) -> TCM<Type> {
    let inf_q = inf_name(tc)?;
    let inf = def_term(tc, inf_q);
    let lvl = crate::rules::builtin::t_level(tc)?;
    let mut b = Build::new(tc);
    b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let s = b.tm_sort(av);
        let set_a = b.sort_as_type(s);
        b.hpi("A", set_a, |b, aa| {
            let av = b.var(a);
            let at = b.var(aa);
            let plain = b.el_at(av, at);
            let av = b.var(a);
            let inf_a = b.happ(inf, av);
            let at = b.var(aa);
            let inf_aa = b.app(inf_a, at);
            let av = b.var(a);
            let inf_t = b.el_at(av, inf_aa);
            Ok(if inf_first { b.arrow(inf_t, plain) } else { b.arrow(plain, inf_t) })
        })
    })
}

/// `bindBuiltinInf` (`Rules/Builtin/Coinduction.hs:58`).
pub fn bind_builtin_inf(tc: &mut Tc<'_>, x: &ResolvedName) -> TCM<()> {
    let (inf, e) = postulated_name(tc, BuiltinId::BuiltinInf, x)?;
    let t = type_of_inf(tc)?;
    crate::rules::term::check_expr(tc, &e, t)?;
    let v = def_term(tc, inf);
    crate::monad::builtin::bind_builtin_name(tc, BuiltinId::BuiltinInf, v)
}

/// The sharp constructor head with the given fields.
fn sharp_con_head(tc: &mut Tc<'_>, sharp: QNameId, fields: Box<[Arg<QNameId>]>) -> crate::syntax_internal::ConHeadId {
    tc.st.terms.intern_con_head(ConHead {
        name: sharp,
        data_record: DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching),
        inductive: Induction::CoInductive,
        fields,
    })
}

/// `bindBuiltinSharp` (`Rules/Builtin/Coinduction.hs:66-110`): `∞` becomes a
/// coinductive record and `♯` its constructor.
pub fn bind_builtin_sharp(tc: &mut Tc<'_>, x: &ResolvedName) -> TCM<()> {
    let (sharp, e) = postulated_name(tc, BuiltinId::BuiltinSharp, x)?;
    let t = type_of_sharp_or_flat(tc, false)?;
    crate::rules::term::check_expr(tc, &e, t)?;
    let inf = inf_name(tc)?;
    let (Some(inf_def), Some(sharp_def)) = (
        tc.st.def_id(inf).and_then(|d| tc.st.definition(d)).cloned(),
        tc.st.def_id(sharp).and_then(|d| tc.st.definition(d)).cloned(),
    ) else {
        return crate::monad::base::impossible();
    };
    if !matches!(inf_def.the_def, Defn::Axiom { .. }) {
        return Err(TCErr::NotImplemented("BUILTIN SHARP when ∞ is no longer a postulate"));
    }
    // `TelV fieldTel _ <- telView sharpType`, read off the *stored* (persistent)
    // type of `♯`, which `check_expr` has just confirmed is `sharpType`.
    let (field_tel, _) = crate::telescope::tele_view(&mut tc.st.terms, sharp_def.ty.get());
    let con = sharp_con_head(tc, sharp, Box::new([]));
    let rec = RecordData {
        clause: None,
        con_head: con,
        named_con: true,
        fields: Box::new([]),
        tel: field_tel,
        mutual: Some(Box::new([])),
        // `EtaEquality (NoEta CopatternMatching) EtaFromPragma`.
        eta_equality: EtaEquality::Specified(false),
        pattern_matching: false,
        induction: Some(Induction::CoInductive),
        terminates: Some(true),
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        // `recPositivityCheck = NoPositivityCheck`.
        positivity_checked: true,
        universe_check_off: false,
        termination_off: false,
        comp: None,
    };
    let mut inf_new = inf_def;
    inf_new.polarity = Box::new([]);
    inf_new.arg_occurrences = vec![Occurrence::Unused, Occurrence::StrictPos];
    inf_new.the_def = Defn::Record(Box::new(rec));
    tc.st.add_definition(inf_new);

    let mut sharp_new = sharp_def;
    sharp_new.the_def = Defn::Constructor(Box::new(ConstructorData {
        n_pars: 2,
        inline: true,
        arity: 1,
        src_con: con,
        data_name: inf,
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        inductive: Induction::CoInductive,
        comp: None,
        proj: None,
        forced: Box::new([]),
        erased: None,
        erasure: false,
    }));
    tc.st.add_definition(sharp_new);
    let v = def_term(tc, sharp);
    crate::monad::builtin::bind_builtin_name(tc, BuiltinId::BuiltinSharp, v)
}

/// `bindBuiltinFlat` (`Rules/Builtin/Coinduction.hs:113-182`): `♭` becomes
/// the projection of `∞`'s one field, registered on the record and on the
/// constructor head.
pub fn bind_builtin_flat(tc: &mut Tc<'_>, x: &ResolvedName) -> TCM<()> {
    let (flat, e) = postulated_name(tc, BuiltinId::BuiltinFlat, x)?;
    let t = type_of_sharp_or_flat(tc, true)?;
    crate::rules::term::check_expr(tc, &e, t)?;
    let inf = inf_name(tc)?;
    let sharp = crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinSharp)?;
    let (Some(inf_def), Some(sharp_def), Some(flat_def)) = (
        tc.st.def_id(inf).and_then(|d| tc.st.definition(d)).cloned(),
        tc.st.def_id(sharp).and_then(|d| tc.st.definition(d)).cloned(),
        tc.st.def_id(flat).and_then(|d| tc.st.definition(d)).cloned(),
    ) else {
        return crate::monad::base::impossible();
    };
    let (Defn::Record(mut rec), Defn::Constructor(mut cd)) = (inf_def.the_def.clone(), sharp_def.the_def.clone())
    else {
        return Err(TCErr::NotImplemented("BUILTIN FLAT before ∞ and ♯ are a record and its constructor"));
    };

    let fun = FunctionData {
        clauses: Box::new([]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: Some(Box::new([])),
        terminates: Some(true),
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        // `projProper = Just inf, projOrig = flat, projFromType = inf,
        //  projIndex = 3`.
        projection: Some(Box::new(Projection {
            orig: Some(flat),
            from_type: inf,
            index: 3,
            like_orig: None,
        })),
        flags: crate::monad::state::FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: crate::monad::state::IsOpaque::TransparentDef,
    };
    let mut flat_new = flat_def;
    flat_new.polarity = Box::new([]);
    // "changing that to [Mixed] destroys monotonicity of 'Rec' in
    // test/succeed/GuardednessPreservingTypeConstructors".
    flat_new.arg_occurrences = vec![Occurrence::StrictPos];
    flat_new.the_def = Defn::Function(Box::new(fun));
    tc.st.add_definition(flat_new);

    // "register flat as record field for constructor sharp".
    let fields: Box<[Arg<QNameId>]> = Box::new([Arg::new(common::default_arg_info(), flat)]);
    let con = sharp_con_head(tc, sharp, fields.clone());
    cd.src_con = con;
    let mut sharp_new = sharp_def;
    sharp_new.the_def = Defn::Constructor(cd);
    tc.st.add_definition(sharp_new);
    rec.con_head = con;
    rec.fields = fields;
    let mut inf_new = inf_def;
    inf_new.the_def = Defn::Record(rec);
    tc.st.add_definition(inf_new);

    let v = def_term(tc, flat);
    crate::monad::builtin::bind_builtin_name(tc, BuiltinId::BuiltinFlat, v)
}

/// Is `q` the builtin `♯`, as `checkApplication` asks it: `sharp <- fmap
/// nameOfSharp <$> coinductionKit` (`Rules/Application.hs:423`).  The kit
/// needs all three of `INFINITY`, `SHARP` and `FLAT`; before `FLAT` is bound
/// `♯` is an ordinary postulate (`Fail/WrongSharpArity`'s `sharp1`).
pub fn is_sharp(tc: &Tc<'_>, q: &a::name::QName) -> bool {
    match crate::monad::builtin::coinduction_kit(tc) {
        Some(k) => tc.st.terms.qname(k.sharp) == q,
        None => false,
    }
}

/// `♯` anywhere but as the head of a checked application with one visible
/// argument.  Upstream elaborates such a use as the bare coinductive
/// constructor (or rejects it, `WrongSharpArity`); this port refuses rather
/// than judge guardedness on a shape the translation did not produce.
pub fn refuse_bare_sharp<T>() -> TCM<T> {
    Err(TCErr::NotImplemented(
        "`♯` outside a checked application to exactly one visible argument \
         (Rules/Application.hs checkSharpApplication / WrongSharpArity)",
    ))
}

/// `checkSharpApplication e t c args` (`Rules/Application.hs:1657-1735`).
pub fn check_sharp_application(
    tc: &mut Tc<'_>,
    t: Type,
    c: &a::name::QName,
    args: &[&common::NamedArg<a::Expr>],
) -> TCM<TermId> {
    // `[a] | visible a -> return $ namedArg a; _ -> typeError $ WrongSharpArity c`.
    let arg = match args {
        [a] if common::visible(&a.info.hiding) => a.thing.thing.clone(),
        _ => return crate::rules::type_error(tc, crate::monad::base::TypeError::WrongSharpArity),
    };
    // `currentOrFreshMutualBlock`, with the fresh half refused as for
    // extended lambdas: the generated definition must be in a block that
    // `mutualChecks` visits, or its termination is never checked.
    if tc.env.cold.mutual_block.is_none() {
        return Err(TCErr::NotImplemented(
            "`♯` outside any mutual block: the generated definition would never \
             reach the termination checker",
        ));
    }
    let modality = tc.env.cold.modality.clone();
    if !matches!(modality.relevance, common::Relevance::Relevant(_)) {
        return Err(TCErr::NotImplemented(
            "`♯` in an irrelevant or shape-irrelevant context \
             (Rules/Def.hs applyModalityToContextFunBody)",
        ));
    }
    let inf = inf_name(tc)?;
    let flat = crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinFlat)?;

    // `forcedType`: `∞ {l} A` with fresh metas `l : Level`, `A : Set l`.
    let forced = {
        let lvl = crate::monad::builtin::level_type(tc)?;
        let (_, l) = crate::meta_vars::new_value_meta(tc, lvl)?;
        // `lv <- levelView l; … (sort $ Type lv)`.
        let (s, set_l) = {
            let mut b = Build::new(tc);
            let s = b.tm_sort(l);
            let st = b.sort_as_type(s);
            (s, st)
        };
        let (_, aa) = crate::meta_vars::new_value_meta(tc, set_l)?;
        let mut hid = common::default_arg_info();
        hid.hiding = common::Hiding::Hidden;
        let hid = tc.st.terms.intern_arg_info(hid);
        let vis = tc.st.terms.intern_arg_info(common::default_arg_info());
        let term = tc.st.terms.def(
            Tier::Scratch,
            inf,
            &[
                crate::syntax_internal::Elim::Apply(hid, l),
                crate::syntax_internal::Elim::Apply(vis, aa),
            ],
        );
        Type { sort: s, term }
    };

    // The fresh function: `i <- fresh :: TCM Int; name = filter (/= '_')
    // (prettyShow c) ++ "-" ++ show i`, and `c' <- setRange (getRange c) <$>
    // liftM2 qualify (killRange <$> currentModule) (freshName_ name)`.  The
    // number is printed where the name is (a `TerminationIssue`'s
    // `Problematic calls`), and the range is the `(at r)` of a call to it.
    let i = tc.st.fresh(crate::monad::state::Counter::Int);
    let base: String = c.name.to_string().chars().filter(|&ch| ch != '_').collect();
    let qid = crate::generalize::fresh_qname_at(
        tc,
        &format!("{base}-{i}"),
        agda_syntax::position::HasRange::range(c),
    );
    let qn: a::name::QName = tc.st.terms.qname(qid).clone();
    let flat_qn: a::name::QName = tc.st.terms.qname(flat).clone();
    let abstr = match tc.env.cold.abstract_mode {
        crate::monad::base::AbstractMode::AbstractMode => common::IsAbstract::AbstractDef,
        _ => common::IsAbstract::ConcreteDef,
    };
    let info: a::DefInfo = agda_syntax::info::DefInfo::new(
        qn.name.clone(),
        Default::default(),
        common::Access::PublicAccess,
        abstr,
        agda_syntax::position::Range::None,
    );
    // `core = A.LHSProj { lhsDestructor = unambiguous flat, lhsFocus =
    //   defaultNamedArg $ A.LHSHead c' [], lhsPats = [] }`;
    // `clause = A.Clause (A.LHS empty core) [] (A.RHS arg Nothing) A.noWhereDecls empty`.
    let core = a::LHSCore::LHSProj {
        destructor: a::name::AmbiguousQName::unambiguous(flat_qn),
        focus: Box::new(common::default_named_arg(a::LHSCore::LHSHead {
            def_name: qn.clone(),
            pats: Vec::new(),
        })),
        pats: Vec::new(),
    };
    let clause = a::Clause {
        lhs: a::LHS {
            info: Default::default(),
            core,
        },
        stripped_pats: Box::new([]),
        rhs: a::RHS::RHS(Box::new(a::rhs::Rhs {
            expr: arg,
            concrete: None,
        })),
        where_decls: a::no_where_decls(),
        catchall: Default::default(),
    };

    // `addConstant c' (defaultDefn ai c' forcedType lang fun) { defMutual = i }`
    // and `checkFunDef info c' [clause]`, lambda-lifted over the context as
    // an extended lambda is.
    let cxt = tc.context_telescope();
    if tc.st.printing.def_occurrences.is_some() {
        tc.st.printing.generated_defs.insert(qid, Some(cxt.len() as u32));
    }
    let args_v = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &cxt);
    let sig_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, forced);
    let sig_ty = tc.st.terms.promote_ty(sig_ty);
    crate::rules::data::add_definition(
        tc,
        qid,
        sig_ty,
        modality.clone(),
        Defn::Function(Box::new(FunctionData {
            clauses: Box::new([]),
            compiled: None,
            split_tree: None,
            treeless: None,
            mutual: None,
            terminates: None,
            abstr: crate::rules::data::is_abstract(&info),
            projection: None,
            flags: crate::monad::state::FunctionFlags(0),
            ext_lam: None,
            with: None,
            is_kan_op: None,
            inv: Default::default(),
            opaque: crate::monad::state::IsOpaque::TransparentDef,
        })),
    );
    crate::rules::def::check_fun_def_s(tc, &info, &qn, qid, &cxt, forced, &modality, None, &[clause])?;

    // `e' <- Def wrapper . map' Apply <$> getContextArgs`;
    // `blockTerm t $ e' <$ workOnTypes (leqType forcedType t)`.
    let e1 = tc.st.terms.def(Tier::Scratch, qid, &args_v);
    let pid = crate::constraints::new_problem(tc, |tc| {
        crate::rules::modality::work_on_types(tc, |tc| crate::conversion::leq_type(tc, forced, t))
    })?;
    crate::meta_vars::block_term_on_problem(tc, t, e1, pid)
}
