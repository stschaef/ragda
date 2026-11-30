//! The generated Kan structure of a data type's constructors:
//! `defineProjections` and `defineCompData`'s `hcomp` half
//! (`Rules/Data.hs:404`, `:627`, `:1505`); and an indexed family's
//! `transpX-D` (`defineTranspIx`, `:720`, at the end of this file).
//!
//! For a non-indexed, non-higher, concrete data type under
//! `--cubical-compatible`, every constructor `c` with fields `Φ` gets
//!
//! * one **projection** per field, `c-k`, with the single clause
//!   `c-k δ (c x₀ … xₙ) = x_k` -- partial, and that is the point: it is only
//!   ever applied to a *system* that is `c`-headed on every face, and under a
//!   face map it reduces;
//! * one **`hcomp-D`**, `hcomp-D δ φ u u0 = c body₀ … bodyₙ`, a catch-all
//!   whose field bodies are `defineHCompForFields` with `c-k` as the
//!   projection.
//!
//! `primTransHComp`'s `compData` applies `hcomp-D` when the base and every
//! face of the system are `c`-headed (`sameConHeadBack`); see
//! `crate::primitive::cubical::kan`.
//!
//! # How the generated definitions present themselves
//!
//! As upstream's do, as far as every other pass is concerned:
//!
//! * **fresh names** (`freshAbstractQName'_`), qualified by the data type's
//!   module and never put in scope, so no source program, `getDefinition` or
//!   `open` can name them;
//! * **compiled clauses** present (`compileClauses Nothing`, no coverage
//!   check: `c-k` is deliberately partial), **`funTerminates = Just True`**
//!   (`setTerminates`), each in a **fresh mutual block** (`noMutualBlock`), so
//!   the termination checker never sees them;
//! * `funIsKanOp = Just D` on `hcomp-D`, which is what the certificate audit
//!   reads to account for its `MaybeRecursive` clause, as upstream marks it.
//!   `c-k`'s clause is `NotRecursive`, as upstream writes it.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `c-k` is *projection-like* (`projIndex = np + 1`), so in
//! internal syntax it is applied to the constructor value only, its
//! parameters dropped.  This port does not implement projection-likeness;
//! `c-k` takes its parameters explicitly and is applied to them.  The terms
//! differ only in carrying arguments that are determined by the value's
//! type, and no source term can mention `c-k`.
//!
//! The constructor's `transp` (`defineCompData`'s `DoTransp` half) is not
//! generated: its only reader is `compData`'s equation for a data type with
//! no `dataTransp`, which `crate::primitive::cubical::kan` refuses.

use crate::monad::base::{Tc, TCM};
use crate::monad::state::{CompKit, Defn, FunctionData, FunctionFlags, IsOpaque};
use crate::primitive::build::{Build, Opened};
use crate::syntax_internal::{
    Abs, Clause, ClauseRecursive, Dom, Elim, NamedNameId, Pattern, PatternInfoId, QNameId, Sort,
    Tele, TeleEntry, TermId, Tier, Type, Univ,
};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::common::{self, Arg};

/// `defineProjections` and `defineCompData`'s `hcomp` for every constructor
/// of `d`, when upstream would generate them; a no-op otherwise.
pub(crate) fn define_comp_data(tc: &mut Tc<'_>, d: QNameId) -> TCM<()> {
    if !tc.st.pragma_options().cubical_compatible_option() {
        return Ok(());
    }
    // `required <- mapM getTerm' [...]`; `whenDefined … [builtinHComp, builtinTrans]`.
    let required = [
        BuiltinId::BuiltinInterval,
        BuiltinId::BuiltinIZero,
        BuiltinId::BuiltinIOne,
        BuiltinId::BuiltinItIsOne,
    ];
    if required
        .iter()
        .any(|b| crate::monad::builtin::get_builtin(tc.st, *b).is_none())
    {
        return Ok(());
    }
    for p in [
        PrimitiveId::PrimIMin,
        PrimitiveId::PrimIMax,
        PrimitiveId::PrimINeg,
        PrimitiveId::PrimPOr,
        PrimitiveId::PrimHComp,
        PrimitiveId::PrimTrans,
    ] {
        if crate::monad::builtin::get_primitive_name(tc.st, p).is_none() {
            return Ok(());
        }
    }
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let Defn::Datatype(dd) = &def.the_def else {
        return Ok(());
    };
    let dd = (**dd).clone();
    let dty = def.ty.get();
    // `nofIxs == 0 && Info.defAbstract i == ConcreteDef`; and only point
    // constructors matter here (a HIT's `hcomp` is normal).
    if dd.n_ixs != 0
        || !dd.path_cons.is_empty()
        || dd.abstr != crate::monad::state::IsAbstract::ConcreteDef
    {
        return Ok(());
    }
    tc.in_top_context(|tc| {
        let n = dd.n_pars as usize;
        let (delta, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, dty);
        if delta.len() != n {
            return Ok(());
        }
        let crate::syntax_internal::Term::Sort(dsort) = tc.st.terms.view(target.term) else {
            return Ok(());
        };
        for &c in dd.cons.iter() {
            define_for_constructor(tc, d, &delta, dsort, c)?;
        }
        Ok(())
    })
}

/// The data type applied to its own parameters, `D δ`, in context Δ.
fn rect_in_delta(tc: &mut Tc<'_>, d: QNameId, delta: &Tele) -> TermId {
    let n = delta.len();
    let mut es = Vec::with_capacity(n);
    for (j, e) in delta.entries.iter().enumerate() {
        let info = tc.st.terms.dom(e.dom).info;
        let v = tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]);
        es.push(Elim::Apply(info, v));
    }
    tc.st.terms.def(Tier::Scratch, d, &es)
}

fn generated_function(clause: Clause, kan_op: Option<QNameId>) -> FunctionData {
    FunctionData {
        clauses: Box::new([clause]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: Some(Box::new([])),
        terminates: Some(true),
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: kan_op,
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }
}

/// `addConstant` in a fresh mutual block, then `compileClauses Nothing`.
fn add_generated(tc: &mut Tc<'_>, q: QNameId, ty: Type, fun: FunctionData) -> TCM<()> {
    let cl = crate::iapply_confluence::promote_clause(tc, &fun.clauses[0])?;
    let fun = FunctionData {
        clauses: Box::new([cl]),
        ..fun
    };
    let ty = tc.st.terms.promote_ty(ty);
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).mutual_block = None,
        |tc| {
            crate::rules::data::add_definition(
                tc,
                q,
                ty,
                common::default_modality(),
                Defn::Function(Box::new(fun)),
            )
        },
    );
    let Some(did) = tc.st.def_id(q) else {
        return crate::monad::base::impossible();
    };
    crate::compiled_clause::compile_definition(tc, did, crate::compiled_clause::CoverageCheck::Skip)?;
    Ok(())
}

/// `defineProjections` (`Rules/Data.hs:627-692`) for every constructor of
/// `d`, and the constructor's `conFields` / `conProj` (`Rules/Data.hs:303-318`):
///
/// ```haskell
/// -- Name for projection of ith field of constructor c is just c-i
/// names <- forM [0 .. size fields - 1] $ \ i ->
///   freshAbstractQName'_ $ P.prettyShow (A.qnameName c) ++! "-" ++! show i
/// let dataT = El s $ Def d $ map' Apply $ teleArgs params
/// let con = ConHead c IsData Inductive $ zipWith' (<$) names $ map' argFromDom $ telToList fields
/// defineProjections d con params names fields dataT
/// ```
///
/// Upstream does this for every data type, indexed or not ("Of course, these
/// projections are partial functions in general"; for a family `dataT` is the
/// type constructor applied to its parameters only).  Their one reader
/// outside the Kan operations is `instance Apply Clause`'s `projections`
/// (`reflection::quote::apply_clause`), which takes a data constructor
/// pattern in parameter position apart with them (#5922).
///
/// # Deviation from the Haskell original
///
/// Upstream makes the names while it checks the constructor, before the
/// `ConHead` exists; here they are made once all constructors are in the
/// signature, and the head's `fields` are filled in afterwards
/// ([`crate::syntax_internal::Terms::set_con_head_fields`]).  A constructor
/// whose stored type is not syntactically a telescope of its arity (a path
/// constructor, whose fields upstream reads with `telViewPathBoundary`) gets
/// no projections: its head keeps no fields and `apply_clause` refuses it.
pub(crate) fn define_projections(tc: &mut Tc<'_>, d: QNameId) -> TCM<()> {
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let Defn::Datatype(dd) = &def.the_def else {
        return Ok(());
    };
    let dd = (**dd).clone();
    let dty = def.ty.get();
    tc.in_top_context(|tc| {
        let n = dd.n_pars as usize;
        let (delta, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, dty);
        if delta.len() != n {
            return Ok(());
        }
        // `s`, the data type's sort, in the context of its parameters.
        let dsort = match tc.st.terms.view(target.term) {
            crate::syntax_internal::Term::Sort(s) if dd.n_ixs == 0 => s,
            _ => match tc.st.terms.view(dd.sort.get().term) {
                crate::syntax_internal::Term::Sort(s) => s,
                _ => return Ok(()),
            },
        };
        for &c in dd.cons.iter() {
            if dd.path_cons.contains(&c) {
                continue;
            }
            define_projections_for(tc, d, &delta, dsort, c)?;
        }
        Ok(())
    })
}

fn define_projections_for(
    tc: &mut Tc<'_>,
    d: QNameId,
    delta: &Tele,
    dsort: crate::syntax_internal::SortId,
    c: QNameId,
) -> TCM<()> {
    let Some(cdef) = tc.st.def_id(c).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(());
    };
    let cd = (**cd).clone();
    if cd.proj.is_some() {
        return Ok(());
    }
    let ch = cd.src_con;
    let n = delta.len();
    // `(TelV fields _, boundary) <- telViewPathBoundary t`.
    let atel = {
        let arity = cd.arity as usize;
        let cty = cdef.ty.get();
        let (_, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, cty);
        let (atel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, arity, rest);
        if atel.len() != arity {
            return Ok(());
        }
        atel
    };
    let m = atel.len();
    let cshort = tc.st.terms.qname(c).name.to_string();
    let names: Vec<QNameId> = (0..m)
        .map(|k| crate::generalize::fresh_qname(tc, &format!("{cshort}-{k}")))
        .collect();
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    let rect = rect_in_delta(tc, d, delta);

    // `ConHead c IsData Inductive $ zipWith' (<$) names $ map' argFromDom $ telToList fields`.
    let fields: Box<[Arg<QNameId>]> = atel
        .entries
        .iter()
        .zip(&names)
        .map(|(e, &f)| {
            let ai = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            Arg::new(ai, f)
        })
        .collect();
    tc.st.terms.set_con_head_fields(ch, fields);

    for k in 0..m {
        // Γ , (d : T) ⊢ Φ[n ↦ proj n d]:
        // `fieldTypes = ([ Def f [] `apply` [argN $ var 0] | f <- reverse names ] ++# raiseS 1)
        //                 `applySubst` flattenTel fsT`.
        let d_dom = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(dsort),
                value: rect,
            },
        );
        // `projTel = abstract params (ExtendTel (defaultDom t) (Abs "d" EmptyTel))`.
        let mut proj_tel = delta.clone();
        proj_tel.entries.push(TeleEntry {
            name: agda_utils::intern("d"),
            dom: d_dom,
        });
        let mut rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
        for &cj in names.iter().take(k) {
            let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let t = tc.st.terms.def(Tier::Scratch, cj, &[Elim::Apply(info, v0)]);
            rho = crate::substitute::cons_s(&mut tc.st.terms, t, rho);
        }
        let fk =
            crate::substitute::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, atel.entries[k].dom);
        let fkd = tc.st.terms.dom(fk).clone();
        let Some(fks) = fkd.sort else {
            return crate::monad::base::impossible();
        };
        // `projType = abstract projTel <$> ty`.
        let ty = crate::telescope::tele_pi(
            &mut tc.st.terms,
            Tier::Scratch,
            &proj_tel,
            Type {
                sort: fks,
                term: fkd.value,
            },
        );
        // ```haskell
        // cpi    = ConPatternInfo defaultPatternInfo False False (Just $ argN $ raise (size fsT) t) False empty
        // conp   = defaultNamedArg $ ConP con cpi $ teleNamedArgs fsT
        // clause = empty { clauseTel = abstract params fsT, namedClausePats = [ conp ]
        //                , clauseBody = Just $ var i
        //                , clauseType = Just $ argN $ applySubst sigma $ unDom ty
        //                , clauseRecursive = NotRecursive, clauseUnreachable = Just False }
        // ```
        // The parameters are not among the patterns: the function is
        // projection-like from the start (#4437).
        let mut ctel = delta.clone();
        ctel.entries.extend(atel.entries.iter().copied());
        let mut pats = crate::rules::lhs::unify::tele_patterns(tc, &ctel);
        let field_pats: Vec<_> = pats.split_off(n);
        let rect_m = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, m as u32, rect);
        let ssort_m = {
            let r = crate::substitute::raise_s(&mut tc.st.terms, m as u32);
            crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, r, dsort)
        };
        let conp = Pattern::ConP(
            ch,
            Box::new(crate::syntax_internal::ConPatternInfo {
                info: PatternInfoId(0),
                record: false,
                fall_through: false,
                ty: Some(Arg::new(
                    common::default_arg_info(),
                    Type {
                        sort: ssort_m,
                        term: rect_m,
                    },
                )),
                lazy: false,
                prio: 0,
            }),
            field_pats.into_boxed_slice(),
        );
        let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &atel);
        let fdom = tc.st.terms.dom(flat[k]).clone();
        let body = tc.st.terms.var(Tier::Scratch, (m - 1 - k) as u32, &[]);
        let clause = Clause {
            lhs_range: agda_syntax::position::Range::None,
            full_range: agda_syntax::position::Range::None,
            tel: ctel,
            named_pats: Box::new([Arg::new(common::default_arg_info(), common::unnamed(conp))]),
            body: Some(body),
            ty: Some(Arg::new(
                common::default_arg_info(),
                Type {
                    sort: fdom.sort.unwrap_or(fks),
                    term: fdom.value,
                },
            )),
            catchall: agda_syntax::common::Catchall::NoCatchall,
            recursive: ClauseRecursive::NotRecursive,
            unreachable: Some(false),
            ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
            where_module: None,
        };
        // ```haskell
        // _funProjection = Right Projection
        //   { projProper = Nothing, projOrig = projName
        //   , projFromType = Arg (getArgInfo ty) dataName, projIndex = np + 1, … }
        // ```
        let mut fun = generated_function(clause, None);
        fun.projection = Some(Box::new(crate::monad::state::Projection {
            orig: None,
            from_type: d,
            index: n as u32 + 1,
            like_orig: Some(names[k]),
        }));
        add_generated(tc, names[k], ty, fun)?;
        // `defArgOccurrences = [StrictPos]`.
        let Some(did) = tc.st.def_id(names[k]) else {
            return crate::monad::base::impossible();
        };
        tc.st.patch_defn(
            did,
            crate::monad::state::DefnPatch::DefArgOccurrences(vec![
                crate::positivity::occurrence::Occurrence::StrictPos,
            ]),
        );
    }

    // `conProj = projNames`.
    let mut cd2 = cd;
    cd2.proj = Some(names.into_boxed_slice());
    let Some(cid) = tc.st.def_id(c) else {
        return crate::monad::base::impossible();
    };
    tc.st.patch_defn(
        cid,
        crate::monad::state::DefnPatch::TheDef(Box::new(Defn::Constructor(Box::new(cd2)))),
    );
    Ok(())
}

fn define_for_constructor(
    tc: &mut Tc<'_>,
    d: QNameId,
    delta: &Tele,
    dsort: crate::syntax_internal::SortId,
    c: QNameId,
) -> TCM<()> {
    let Some(cdef) = tc.st.def_id(c).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(());
    };
    let cd = (**cd).clone();
    let ch = cd.src_con;
    let n = delta.len();
    // The projections [`define_projections`] made (`defineProjections d con
    // params names fields dataT` comes first upstream too).
    let Some(names) = cd.proj.clone().map(|ns| ns.into_vec()) else {
        return Ok(());
    };
    let atel = crate::primitive::cubical::kan::constructor_fields(tc, c, n)?;
    if atel.len() != names.len() {
        return crate::monad::base::impossible();
    }
    let rect = rect_in_delta(tc, d, delta);

    // ---- defineCompData's hcomp -----------------------------------------
    // `defineKanOperationForFields DoHComp`: every field and the type itself
    // in `Type l` (`toLType`), else no kit.
    let mut ok = matches!(
        crate::primitive::cubical::kan::field_sort(tc, dsort)?,
        Sort::Univ(Univ::UType, _)
    );
    for e in &atel.entries {
        let Some(s) = tc.st.terms.dom(e.dom).sort else {
            ok = false;
            break;
        };
        if !matches!(
            crate::primitive::cubical::kan::field_sort(tc, s)?,
            Sort::Univ(Univ::UType, _)
        ) {
            ok = false;
            break;
        }
    }
    let hcomp = if ok {
        let dname = tc.st.terms.qname(d).name.to_string();
        let hq = crate::generalize::fresh_qname(tc, &format!("hcomp-{dname}"));
        define_hcomp(tc, hq, d, delta, dsort, rect, ch, &atel, &names)?;
        Some(hq)
    } else {
        None
    };

    // `conComp = kit`.
    let mut cd2 = cd;
    cd2.comp = Some(CompKit {
        transp: None,
        hcomp,
    });
    let Some(cid) = tc.st.def_id(c) else {
        return crate::monad::base::impossible();
    };
    tc.st.patch_defn(
        cid,
        crate::monad::state::DefnPatch::TheDef(Box::new(Defn::Constructor(Box::new(cd2)))),
    );
    Ok(())
}

/// `defineHCompForFields` for a data constructor, as a definition:
///
/// ```haskell
/// hcomp-D : (δ : Δ) (φ : I) (u : (i : I) → Partial φ (D δ)) (u0 : D δ) → D δ
/// hcomp-D δ φ u u0 = c body₀ … bodyₙ
///   -- body_k = comp (λ i → Level l_k) (λ i → Φ_k[fill i]) φ
///   --               (λ i o → c-k (u i o)) (c-k u0)
///   -- fill i  = hcomp-D δ (φ ∨ ~ i) (λ j → [φ ↦ u (i ∧ j), ~ i ↦ u0]) u0
/// ```
#[allow(clippy::too_many_arguments)]
fn define_hcomp(
    tc: &mut Tc<'_>,
    hq: QNameId,
    d: QNameId,
    delta: &Tele,
    dsort: crate::syntax_internal::SortId,
    rect: TermId,
    ch: crate::syntax_internal::ConHeadId,
    atel: &Tele,
    projs: &[QNameId],
) -> TCM<()> {
    use crate::substitute as S;
    let n = delta.len();
    let m = atel.len();
    let t_por = crate::monad::builtin::get_primitive_term_(tc, PrimitiveId::PrimPOr)?;
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    let sym_i = agda_utils::intern("i");
    let _ = d;

    // The type, in context Δ.
    let rty = Type {
        sort: dsort,
        term: rect,
    };
    let ty_in_delta = {
        let mut b = Build::new(tc);
        let rect_o = b.open(rect);
        let rect_at = |b: &mut Build<'_, '_>| -> Type {
            let t = b.get(rect_o);
            let k = b.depth();
            let r = S::raise_s(&mut b.tc.st.terms, k);
            let s = S::apply_subst_sort(&mut b.tc.st.terms, Tier::Scratch, r, dsort);
            Type { sort: s, term: t }
        };
        let ti = crate::primitive::cubical::base::prim_interval_type(b.tc)?;
        b.npi("φ", ti, |b, phi| {
            let ti = crate::primitive::cubical::base::prim_interval_type(b.tc)?;
            let u_ty = b.npi("i", ti, |b, _i| {
                let phiv = b.var(phi);
                crate::primitive::cubical::ppi(b, "o", phiv, |b, _o| Ok(rect_at(b)))
            })?;
            b.npi("u", u_ty, |b, _u| {
                let r = rect_at(b);
                b.npi("u0", r, |b, _| Ok(rect_at(b)))
            })
        })?
    };
    let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, delta, ty_in_delta);
    let full_p = tc.st.terms.promote_ty(full).get();
    let (gamma, rtype) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n + 3, full_p);
    if gamma.len() != n + 3 {
        return crate::monad::base::impossible();
    }
    let _ = rty;

    // Γ = δ, φ, u, u0: u0 = @0, u = @1, φ = @2, δ_j = @(n-1-j+3).
    let delta_vars: Vec<(crate::syntax_internal::ArgInfoId, TermId)> = delta
        .entries
        .iter()
        .enumerate()
        .map(|(j, e)| {
            let pi = tc.st.terms.dom(e.dom).info;
            (pi, tc.st.terms.var(Tier::Scratch, (n - 1 - j + 3) as u32, &[]))
        })
        .collect();
    let rect_g = S::raise(&mut tc.st.terms, Tier::Scratch, 3, rect);
    let Some(lvl0) = crate::primitive::cubical::kan::ltype_level(tc, dsort)? else {
        return crate::monad::base::impossible();
    };
    let lvl_g = S::raise(&mut tc.st.terms, Tier::Scratch, 3, lvl0);

    let mut b = Build::new(tc);
    let delta_o: Vec<(crate::syntax_internal::ArgInfoId, Opened)> =
        delta_vars.iter().map(|(i, t)| (*i, b.open(*t))).collect();
    // `Def f [δ…, args…]` at the current depth.
    let def_with_delta = |b: &mut Build<'_, '_>, f: QNameId, args: &[TermId]| -> TermId {
        let mut es = Vec::with_capacity(delta_o.len() + args.len());
        for (pi, o) in &delta_o {
            let v = b.get(*o);
            es.push(Elim::Apply(*pi, v));
        }
        for a in args {
            es.push(Elim::Apply(info, *a));
        }
        b.tc.st.terms.def(Tier::Scratch, f, &es)
    };
    let lvl_o = b.open(lvl_g);
    let rect_o = b.open(rect_g);
    let phi_v = b.tc.st.terms.var(Tier::Scratch, 2, &[]);
    let w_v = b.tc.st.terms.var(Tier::Scratch, 1, &[]);
    let w0_v = b.tc.st.terms.var(Tier::Scratch, 0, &[]);
    let (phi_o, w_o, w0_o) = (b.open(phi_v), b.open(w_v), b.open(w0_v));

    // `fillTerm`, in Γ.
    let fill = b.lam("i", |b, i| {
        let iv = b.var(i);
        let phiv = b.get(phi_o);
        let ni = b.ineg(iv)?;
        let psi = b.imax(phiv, ni)?;
        let i_o = b.open(iv);
        let uu = b.lam("j", |b, j| {
            let lv = b.get(lvl_o);
            let phiv = b.get(phi_o);
            let iv = b.get(i_o);
            let ni = b.ineg(iv)?;
            let ty = b.lam("_", |b, _| Ok(b.get(rect_o)))?;
            let jv = b.var(j);
            let ij = b.imin(iv, jv)?;
            let wv = b.get(w_o);
            let wij = b.app(wv, ij);
            let base = b.lam("_", |b, _| Ok(b.get(w0_o)))?;
            let t = b.happ(t_por, lv);
            let t = b.app(t, phiv);
            let t = b.app(t, ni);
            let t = b.happ(t, ty);
            let t = b.app(t, wij);
            Ok(b.app(t, base))
        })?;
        let w0v = b.get(w0_o);
        Ok(def_with_delta(b, hq, &[psi, uu, w0v]))
    })?;

    // `filled_types`.
    let raised = crate::telescope::raise_tele(&mut b.tc.st.terms, Tier::Scratch, 4, atel);
    let flat = crate::telescope::flatten_tel(&mut b.tc.st.terms, Tier::Scratch, &raised);
    let fill1 = S::raise(&mut b.tc.st.terms, Tier::Scratch, 1, fill);
    let v0 = b.tc.st.terms.var(Tier::Scratch, 0, &[]);
    let fill_i = S::apply_elims(&mut b.tc.st.terms, Tier::Scratch, fill1, &[Elim::Apply(info, v0)]);
    let fill_i_o = b.open(fill_i); // opened at depth 0, but it lives in Γ, i
    let _ = fill_i_o;
    // The projections of `fill i` live in Γ, i: build them one binder down.
    let projs_rev: Vec<TermId> = {
        // Depth 0 is Γ; under one binder the δ handles are raised by 1.
        let mut out = Vec::with_capacity(m);
        for &f in projs.iter().rev() {
            // `c-k` is projection-like: applied to the value alone.
            out.push(b.tc.st.terms.def(Tier::Scratch, f, &[Elim::Apply(info, fill_i)]));
        }
        out
    };
    let rho = S::parallel_s(&mut b.tc.st.terms, &projs_rev);

    let mut bodies = Vec::with_capacity(m);
    for k in 0..m {
        let filled = S::apply_subst_dom(&mut b.tc.st.terms, Tier::Scratch, rho, flat[k]);
        let fd = b.tc.st.terms.dom(filled).clone();
        let Some(fs) = fd.sort else {
            return crate::monad::base::impossible();
        };
        let Some(l) = crate::primitive::cubical::kan::ltype_level(b.tc, fs)? else {
            return crate::monad::base::impossible();
        };
        let lvl_fam = b.tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, l));
        let ty_fam = b.tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym_i, fd.value));
        let pk = projs[k];
        let sys = b.lam("i", |b, i| {
            b.ilam("o", |b, o| {
                let wv = b.get(w_o);
                let iv = b.var(i);
                let ov = b.var(o);
                let t = b.app(wv, iv);
                let t = b.iapp(t, ov);
                Ok(b.tc.st.terms.def(Tier::Scratch, pk, &[Elim::Apply(info, t)]))
            })
        })?;
        let w0v = b.get(w0_o);
        let base = b.tc.st.terms.def(Tier::Scratch, pk, &[Elim::Apply(info, w0v)]);
        let phiv = b.get(phi_o);
        bodies.push(crate::primitive::cubical::kan::mk_comp(
            &mut b, lvl_fam, ty_fam, phiv, sys, base,
        )?);
    }
    // `Con con ConOSystem (map Apply $ withArgInfo fsT bodies)`.
    let mut es = Vec::with_capacity(m);
    for (e, bdy) in atel.entries.iter().zip(bodies) {
        let fi = b.tc.st.terms.dom(e.dom).info;
        es.push(Elim::Apply(fi, bdy));
    }
    let body = b
        .tc
        .st
        .terms
        .con(Tier::Scratch, ch, common::ConOrigin::ConOSystem, &es);

    let pats = crate::rules::lhs::unify::tele_patterns(tc, &gamma);
    let clause = Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel: gamma,
        named_pats: pats.into_boxed_slice(),
        body: Some(body),
        ty: Some(Arg::new(common::default_arg_info(), rtype)),
        catchall: agda_syntax::common::Catchall::NoCatchall,
        // "Andreas 2020-02-06 TODO: Or: NotRecursive; is it known to be
        // non-recursive?" -- upstream's own MaybeRecursive.
        recursive: ClauseRecursive::MaybeRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    add_generated(tc, hq, full_p, generated_function(clause, Some(d)))
}

/* -------------------------------------------------------------------------- */
/* defineTranspIx                                                             */
/* -------------------------------------------------------------------------- */

/// `defineTranspIx` (`Rules/Data.hs:720`): for an indexed family
/// `D : (δ : Δ) (x : X) → Set ℓ` under `--cubical-compatible`,
///
/// ```haskell
/// transpX-D : {δ : Δ} (x : X^I) (φ : I) → D δ (x i0) → D δ (x i1)
/// transpX-D δ x i1 t = t
/// ```
///
/// with `X^I = expTelescope I X`.  The name is recorded as the family's
/// `dataTranspIx`; its reader is `primTransHComp`'s transport at the family
/// (`crate::primitive::cubical::kan`), whose constructor clauses produce
/// `transpX-D` applications.
///
/// Marked as upstream marks it: a fresh name never in scope, `funMutual =
/// Just []`, `funTerminates = Just True`, `funIsKanOp = Just D`.
///
/// # Deviation from the Haskell original
///
/// * Upstream does not compile the clause ("that leads to throwing missing
///   clauses errors") and reduces it by clause matching; here it is compiled
///   with no coverage check, which splits on `φ` with the one `i1` branch
///   and is stuck otherwise -- the same reduction.
/// * The clause's parameter patterns are hidden, as the type's are; upstream
///   leaves them visible in the clause telescope only.
/// * It is generated only when every index lives in `Type _`.  Upstream
///   generates it for any index sort, but its only reader beside the
///   positivity checker (which rebuilds its occurrences itself, see
///   `positivity::check::plan_transp_ix`) is the transport, which needs
///   `defineTranspFun`'s `trD`, and that is `Nothing` unless every index
///   is in `Type _` (`toLType`).  The transport refuses without it.
pub(crate) fn define_transp_ix(tc: &mut Tc<'_>, d: QNameId) -> TCM<()> {
    use crate::substitute as S;
    if !tc.st.pragma_options().cubical_compatible_option() {
        return Ok(());
    }
    let required = [
        BuiltinId::BuiltinInterval,
        BuiltinId::BuiltinIZero,
        BuiltinId::BuiltinIOne,
        BuiltinId::BuiltinItIsOne,
    ];
    if required
        .iter()
        .any(|b| crate::monad::builtin::get_builtin(tc.st, *b).is_none())
    {
        return Ok(());
    }
    for p in [
        PrimitiveId::PrimIMin,
        PrimitiveId::PrimIMax,
        PrimitiveId::PrimINeg,
        PrimitiveId::PrimPOr,
        PrimitiveId::PrimTrans,
    ] {
        if crate::monad::builtin::get_primitive_name(tc.st, p).is_none() {
            return Ok(());
        }
    }
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let Defn::Datatype(dd) = &def.the_def else {
        return Ok(());
    };
    let (n_pars, n_ixs) = (dd.n_pars as usize, dd.n_ixs as usize);
    let dty = def.ty.get();
    if n_ixs == 0 {
        return Ok(());
    }
    tc.in_top_context(|tc| {
        let (params, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_pars, dty);
        let (ixs, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_ixs, rest);
        if params.len() != n_pars || ixs.len() != n_ixs {
            return Ok(());
        }
        let crate::syntax_internal::Term::Sort(dsort) = tc.st.terms.view(target.term) else {
            return Ok(());
        };
        for e in &ixs.entries {
            let Some(s) = tc.st.terms.dom(e.dom).sort else {
                return Ok(());
            };
            if !matches!(
                crate::primitive::cubical::kan::field_sort(tc, s)?,
                Sort::Univ(Univ::UType, _)
            ) {
                return Ok(());
            }
        }
        let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
        let info = tc.st.terms.intern_arg_info(common::default_arg_info());
        let idom = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(interval.sort),
                value: interval.term,
            },
        );
        let Some(delta_i) = exp_telescope(tc, &ixs, idom) else {
            return Ok(());
        };
        let m = n_ixs;
        // `rect'`: in params, Δ^I, i: `D δ (x i)`.
        let mut es = Vec::with_capacity(n_pars + m);
        for (j, e) in params.entries.iter().enumerate() {
            let pi = tc.st.terms.dom(e.dom).info;
            let v = tc.st.terms.var(Tier::Scratch, (n_pars - 1 - j + m + 1) as u32, &[]);
            es.push(Elim::Apply(pi, v));
        }
        for (k, e) in ixs.entries.iter().enumerate() {
            let pi = tc.st.terms.dom(e.dom).info;
            let i0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let v = tc
                .st
                .terms
                .var(Tier::Scratch, (m - 1 - k + 1) as u32, &[Elim::Apply(info, i0)]);
            es.push(Elim::Apply(pi, v));
        }
        let rect_i = tc.st.terms.def(Tier::Scratch, d, &es);
        let up = S::raise_s(&mut tc.st.terms, (m + 1) as u32);
        let sort_i = S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, up, dsort);
        let at = |tc: &mut Tc<'_>, b: BuiltinId| -> TCM<Type> {
            let e = crate::monad::builtin::get_builtin_(tc.st, b)?;
            let sig = S::cons_s(&mut tc.st.terms, e, S::id_s());
            Ok(Type {
                sort: S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, sig, sort_i),
                term: S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, rect_i),
            })
        };
        let rect0 = at(tc, BuiltinId::BuiltinIZero)?;
        let rect1 = at(tc, BuiltinId::BuiltinIOne)?;
        let raise_ty = |tc: &mut Tc<'_>, k: u32, t: Type| -> Type {
            let r = S::raise_s(&mut tc.st.terms, k);
            Type {
                sort: S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, r, t.sort),
                term: S::raise(&mut tc.st.terms, Tier::Scratch, k, t.term),
            }
        };
        let mk_dom = |tc: &mut Tc<'_>, t: Type| {
            tc.st.terms.alloc_dom(
                Tier::Scratch,
                Dom {
                    info,
                    name: NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(t.sort),
                    value: t.term,
                },
            )
        };

        // The type: {δ : Δ} (x : Δ^I) (φ : I) → rect0 → rect1.
        let mut params_h = params.clone();
        for e in params_h.entries.iter_mut() {
            let mut dd2 = tc.st.terms.dom(e.dom).clone();
            let mut ai = tc.st.terms.arg_info(dd2.info).clone();
            ai.hiding = common::Hiding::Hidden;
            dd2.info = tc.st.terms.intern_arg_info(ai);
            e.dom = tc.st.terms.alloc_dom(Tier::Scratch, dd2);
        }
        let rect0_1 = raise_ty(tc, 1, rect0);
        let rect1_2 = raise_ty(tc, 2, rect1);
        let t_dom = mk_dom(tc, rect0_1);
        let mut tel = params_h.clone();
        tel.entries.extend(delta_i.entries.iter().copied());
        let mut tail = tel.clone();
        tail.entries.push(TeleEntry {
            name: agda_utils::intern("phi"),
            dom: idom,
        });
        tail.entries.push(TeleEntry {
            name: agda_utils::intern("t"),
            dom: t_dom,
        });
        let ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tail, rect1_2);

        // The clause: transpX-D δ x i1 t = t, over params, Δ^I, (t : rect0).
        let t_dom0 = mk_dom(tc, rect0);
        let mut ctel = tel.clone();
        ctel.entries.push(TeleEntry {
            name: agda_utils::intern("t"),
            dom: t_dom0,
        });
        let mut pats = crate::rules::lhs::unify::tele_patterns(tc, &ctel);
        let Some(last) = pats.pop() else {
            return crate::monad::base::impossible();
        };
        let io = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
        let crate::syntax_internal::Term::Con(io_c, _, _) = tc.st.terms.view(io) else {
            return Ok(());
        };
        let conp = Pattern::ConP(
            io_c,
            Box::new(crate::syntax_internal::ConPatternInfo {
                info: PatternInfoId(0),
                record: false,
                fall_through: false,
                ty: Some(Arg::new(common::default_arg_info(), interval)),
                lazy: false,
                prio: 0,
            }),
            Box::new([]),
        );
        pats.push(Arg::new(common::default_arg_info(), common::unnamed(conp)));
        pats.push(last);
        let body = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let cty = raise_ty(tc, 1, rect1);
        let clause = Clause {
            lhs_range: agda_syntax::position::Range::None,
            full_range: agda_syntax::position::Range::None,
            tel: ctel,
            named_pats: pats.into_boxed_slice(),
            body: Some(body),
            ty: Some(Arg::new(common::default_arg_info(), cty)),
            catchall: agda_syntax::common::Catchall::NoCatchall,
            recursive: ClauseRecursive::NotRecursive,
            unreachable: Some(false),
            ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
            where_module: None,
        };
        let dname = tc.st.terms.qname(d).name.to_string();
        let trx = crate::generalize::fresh_qname(tc, &format!("transpX-{dname}"));
        add_generated(tc, trx, ty, generated_function(clause, Some(d)))?;
        let Some(did) = tc.st.def_id(d) else {
            return crate::monad::base::impossible();
        };
        tc.st
            .patch_defn(did, crate::monad::state::DefnPatch::DataTranspIx(Some(trx)));
        Ok(())
    })
}

/// `expTelescope I Δ` (`Primitive/Cubical.hs:1191`): `Δ^I`, every
/// `(x : T)` becoming `(x : (i : I) → T[x_j ↦ x_j i])`, via `expS`.
/// `idom` is `defaultDom I`.  `None` for a domain without a sort.
pub(crate) fn exp_telescope(
    tc: &mut Tc<'_>,
    tel: &Tele,
    idom: crate::syntax_internal::DomId,
) -> Option<Tele> {
    use crate::substitute as S;
    let n = tel.len();
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    // `expS n`: Γ, Δ^I, i ⊢ [x_m ↦ x_m i] : Γ, Δ.
    let mut sig = S::raise_s(&mut tc.st.terms, (n + 1) as u32);
    for mm in (0..n).rev() {
        let i0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let v = tc
            .st
            .terms
            .var(Tier::Scratch, (mm + 1) as u32, &[Elim::Apply(info, i0)]);
        sig = S::cons_s(&mut tc.st.terms, v, sig);
    }
    let itel = Tele {
        entries: vec![TeleEntry {
            name: agda_utils::intern("i"),
            dom: idom,
        }],
    };
    let mut doms = Vec::with_capacity(n);
    for dom in flat {
        let d1 = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, sig, dom);
        let dd = tc.st.terms.dom(d1).clone();
        let body = Type {
            sort: dd.sort?,
            term: dd.value,
        };
        let pi = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &itel, body);
        doms.push(tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info: dd.info,
                name: dd.name,
                is_finite: false,
                tactic: None,
                sort: Some(pi.sort),
                value: pi.term,
            },
        ));
    }
    let names: Vec<agda_utils::Symbol> = tel.entries.iter().map(|e| e.name).collect();
    Some(crate::telescope::unflatten_tel(
        &mut tc.st.terms,
        Tier::Scratch,
        &names,
        &doms,
    ))
}
