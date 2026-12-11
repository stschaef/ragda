//! `defineFun` (`Unquote.hs` `tcDefineFun`), and `unquoteDecl` / `unquoteDef`
//! (`Rules/Decl.hs` `checkUnquoteDecl`, `checkUnquoteDef`, `unquoteTop`).
//!
//! # The post-passes apply to an unquoted definition
//!
//! `defineFun` is `checkFunDef` on the clauses `toAbstract_` makes, so the
//! definition is elaborated, coverage-checked and compiled exactly as a
//! written one is.  Termination and positivity are the enclosing mutual
//! block's: the scope checker wraps every `unquoteDecl` in an `A.Mutual`
//! (`ConcreteToAbstract.hs`'s `NiceUnquoteDecl`) and the nicifier puts an
//! `unquoteDef` in its signature's block, and every definition added here
//! carries that block's id, so `mutualChecks` sees them like any other.
//! `agda-cli`'s post-pass audit then reads the evidence off the signature as
//! it does for source definitions; nothing here can mint it.

use super::eval::{check_defined, eval_tcm, UnquoteState};
use super::to_abstract::{self, Vars};
use super::unquote::{self as u, D};
use crate::monad::base::{ReduceDefs, TCErr, Tc, TCM};
use crate::monad::builtin::get_builtin_;
use crate::syntax_internal::{Elim, QNameId, TermId, Tier, Type, Univ};
use agda_syntax::abstract_syntax as a;
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common;

/// `tcDefineFun x cs`.
pub(crate) fn tc_define_fun(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    x: TermId,
    cs: TermId,
    d: D,
) -> TCM<TermId> {
    if !st.may_declare {
        return Err(TCErr::NotImplemented(
            "defineFun from a tactic under variables past the module parameters and outside unquoteM's fresh section (inFreshModuleIfFreeParams)",
        ));
    }
    let x = u::un_qname(tc, x)?;
    let cs = u::un_list(tc, cs, d, u::un_clause)?;
    let o = st.original_env();
    tc.scoped(
        |e| {
            e.context = o.context;
            e.vars = o.vars;
            e.current_checkpoint = o.current_checkpoint;
            e.let_bindings = o.let_bindings;
        },
        |tc| -> TCM<TermId> {
            // `setDirty`.
            st.set_dirty();
            // `whenM (isLeft <$> getConstInfo' x) $ unquoteError $ MissingDeclaration x`.
            if tc.st.def_id(x).is_none() {
                return crate::rules::type_error(tc, crate::monad::base::TypeError::UnquoteFailed(crate::monad::base::UnquoteError::MissingDeclaration(x)));
            }
            // `cs <- mapM (toAbstract_ . QNamed x) cs`.
            let mut acs = Vec::with_capacity(cs.len());
            for c in &cs {
                let mut vars = Vars::from_context(tc)?;
                acs.push(to_abstract::leaked_show_all(to_abstract::clause(tc, &mut vars, x, c, 0))?);
            }
            if acs.is_empty() {
                return Err(TCErr::NotImplemented(
                    "defineFun with no clauses (checkFunDef of an empty clause list)",
                ));
            }
            // `i = mkDefInfo (nameConcrete $ qnameName x) noFixity' accessDontCare ac noRange`.
            let qn: a::name::QName = tc.st.terms.qname(x).clone();
            let ac = match tc.env.cold.abstract_mode {
                crate::monad::base::AbstractMode::AbstractMode => common::IsAbstract::AbstractDef,
                _ => common::IsAbstract::ConcreteDef,
            };
            let mut i: a::DefInfo = agda_syntax::info::DefInfo::new(
                qn.name.clone(),
                Default::default(),
                common::Access::PublicAccess,
                ac,
                agda_syntax::position::Range::None,
            );
            // `oc <- asksTC (^. lensIsOpaque)` -- "Issue #6959, respect
            // current opaque block"; `i = i' { Info.defOpaque = oc }`.  The
            // environment holds the block's run-local index; the `DefInfo`
            // names it by its `OpaqueId`.
            if let Some(o) = tc.env.cold.current_opaque_id {
                let Some(&id) = tc.st.opaque_blocks.ids.get(o as usize) else {
                    return crate::monad::base::impossible();
                };
                i.is_opaque = common::IsOpaque::OpaqueDef(id);
            }
            // `locallyReduceAllDefs $ checkFunDef i x cs`.
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).reduce_defs = ReduceDefs::Everything,
                |tc| crate::rules::def::check_fun_def(tc, &i, &qn, &acs),
            )?;
            get_builtin_(tc.st, B::BuiltinUnitUnit)
        },
    )
}

/// `unquoteTop xs e`: check `e : TC ⊤` (at quantity 0) and run it, with
/// `xs` told as declared; afterwards every declared name must be defined.
pub fn unquote_top(tc: &mut Tc<'_>, xs: &[QNameId], e: &a::Expr) -> TCM<()> {
    let tcm = get_builtin_(tc.st, B::BuiltinAgdaTCM)?;
    let unit = get_builtin_(tc.st, B::BuiltinUnit)?;
    let lzero = get_builtin_(tc.st, B::BuiltinLevelZero)?;
    let mut hinfo = common::default_arg_info();
    hinfo.hiding = common::Hiding::Hidden;
    let hinfo = tc.st.terms.intern_arg_info(hinfo);
    let vinfo = tc.st.terms.intern_arg_info(common::default_arg_info());
    let ty_term = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        tcm,
        &[Elim::Apply(hinfo, lzero), Elim::Apply(vinfo, unit)],
    );
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let sort = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    let ty = Type { sort, term: ty_term };
    let m = crate::rules::modality::apply_quantity_to_judgement(
        tc,
        &common::Quantity::Quantity0(common::Q0Origin::Q0Inferred),
        |tc| crate::rules::term::check_expr(tc, e, ty),
    );
    let m = m?;
    let mut st = UnquoteState::new(tc, true);
    // `tell xs`.
    st.declared.extend_from_slice(xs);
    tc.st.unquote_blocked = None;
    tc.st.unquote_failed = None;
    // `Left err -> typeError $ UnquoteFailed err`, for `err = BlockedOnMeta _ _`:
    // `unquoteTop` does not postpone.
    match super::eval::in_unquote_problem(tc, |tc| eval_tcm(tc, &mut st, m, 0)) {
        // The same line, for an error [`super::unquote::throw`] threw.
        Err(TCErr::NotImplemented(msg)) if msg == super::unquote::UNQUOTE_FAILED => {
            tc.st.unquote_blocked = None;
            return super::unquote::at_run_boundary(tc, Err(TCErr::NotImplemented(msg)));
        }
        Err(TCErr::NotImplemented(msg))
            if msg == super::unquote::UNQUOTE_BLOCKED && tc.st.unquote_blocked.take().is_some() =>
        {
            return crate::rules::type_error(
                tc,
                crate::monad::base::TypeError::UnquoteFailed(
                    crate::monad::base::UnquoteError::BlockedOnMeta,
                ),
            );
        }
        Err(e) => {
            tc.st.unquote_blocked = None;
            return Err(e);
        }
        Ok(_) => {}
    }
    let declared = st.declared.clone();
    check_defined(tc, &declared)
}

/// `checkUnquoteDecl mi is xs e` / `checkUnquoteDef is xs e`.
pub fn check_unquote_decl(tc: &mut Tc<'_>, names: &[a::name::QName], e: &a::Expr) -> TCM<()> {
    let xs: Vec<QNameId> = names.iter().map(|q| tc.st.terms.intern_qname(q.clone())).collect();
    unquote_top(tc, &xs, e)
}

/// `splitPars` (`Unquote.hs:1166-1172`):
///
/// ```haskell
/// splitPars 0     = return . ([],)
/// splitPars npars = \case
///   A.Pi _ (n :| _) e -> first (n :) <$> splitPars (npars - 1) e
///   A.Fun{}           -> __IMPOSSIBLE__
///   A.ScopedExpr{}    -> __IMPOSSIBLE__
///   e                 -> throwError $ TooManyParameters npars e
/// ```
///
/// `toAbstract_` of a reflected `pi` is always an `A.Pi` with one binding
/// (`reflection::to_abstract`), never an `A.Fun`.
fn split_pars(
    tc: &mut Tc<'_>,
    npars: u64,
    mut e: a::Expr,
) -> TCM<(Vec<a::TypedBinding>, a::Expr)> {
    let mut tel = Vec::new();
    for _ in 0..npars {
        match e {
            a::Expr::Pi(p) => {
                let p = *p;
                tel.push(p.telescope.into_head_tail().0);
                e = p.body;
            }
            a::Expr::Fun(_) | a::Expr::ScopedExpr(_) => return crate::monad::base::impossible(),
            _ => return Err(u::throw(tc, crate::monad::base::UnquoteError::TooManyParameters)),
        }
    }
    Ok((tel, e))
}

/// `tcDeclareData x npars t` (`Unquote.hs:1023-1040`):
///
/// ```haskell
/// tcDeclareData x npars t = inOriginalContext $ do
///   setDirty
///   tell [x]
///   getConstInfo' x >>= \case
///     Left _    -> pure ()
///     Right def -> liftTCM $ typeError $ ClashingDefinition (qnameToConcrete x) (ClashingQName $ defName def) Nothing
///   e <- liftTCM $ toAbstract_ t
///   -- The type to be checked with @checkSig@ is without parameters.
///   (tel, e') <- splitPars (fromInteger npars) e
///   ac <- asksTC (^. lensIsAbstract)
///   let defIn = mkDefInfo (nameConcrete $ qnameName x) noFixity' PublicAccess ac noRange
///   liftTCM $ checkSig DataName defIn defaultErased x (A.GeneralizeTel Map.empty tel) e'
///   liftTCM primUnitUnit
/// ```
pub(crate) fn tc_declare_data(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    x: TermId,
    npars: TermId,
    t: TermId,
    d: D,
) -> TCM<TermId> {
    if !st.may_declare {
        return Err(TCErr::NotImplemented(
            "declareData from a tactic under variables past the module parameters and outside unquoteM's fresh section (inFreshModuleIfFreeParams)",
        ));
    }
    // `uqFun3 tcDeclareData l a u`: all three are unquoted first.
    let x = u::un_qname(tc, x)?;
    let npars = u::un_nat(tc, npars)?;
    let t = u::un_term(tc, t, d)?;
    let o = st.original_env();
    tc.scoped(
        |e| {
            e.context = o.context;
            e.vars = o.vars;
            e.current_checkpoint = o.current_checkpoint;
            e.let_bindings = o.let_bindings;
        },
        |tc| -> TCM<TermId> {
            st.set_dirty();
            st.declared.push(x);
            // As `tcDeclareDef_`: a definition `getConstInfo'` answers `Left`
            // for although it exists (`SigAbstract`) is refused.
            if let Some(i) = tc.st.def_id(x) {
                if crate::opacity::visible_def(tc.st, &tc.env, i).is_none() {
                    return Err(TCErr::NotImplemented(
                        "declareData of a name already defined but not visible here \
                         (getConstInfo' answers Left SigAbstract, Unquote.hs:1032)",
                    ));
                }
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::ClashingDefinition(x),
                );
            }
            let e = {
                let mut vars = Vars::from_context(tc)?;
                to_abstract::leaked_show_all(to_abstract::term(tc, &mut vars, &t, 0))?
            };
            let (tel, e2) = split_pars(tc, npars, e)?;
            let qn: a::name::QName = tc.st.terms.qname(x).clone();
            let ac = match tc.env.cold.abstract_mode {
                crate::monad::base::AbstractMode::AbstractMode => common::IsAbstract::AbstractDef,
                _ => common::IsAbstract::ConcreteDef,
            };
            let i: a::DefInfo = agda_syntax::info::DefInfo::new(
                qn.name.clone(),
                Default::default(),
                common::Access::PublicAccess,
                ac,
                agda_syntax::position::Range::None,
            );
            let gtel = a::GeneralizeTelescope {
                vars: Default::default(),
                telescope: tel.into(),
            };
            crate::rules::decl::check_sig(
                tc,
                a::name::KindOfName::DataName,
                &i,
                &common::Erased::default(),
                &qn,
                &gtel,
                &e2,
            )?;
            tc.st.reflected_data_sigs.insert(x);
            get_builtin_(tc.st, B::BuiltinUnitUnit)
        },
    )
}

/// `tcDefineData x cs` (`Unquote.hs:1042-1080`), its two leading errors:
///
/// ```haskell
/// tcDefineData x cs = inOriginalContext $ (setDirty >>) $ getConstInfo' x >>= \case
///   Left _    -> throwError $ MissingDeclaration x
///   Right def -> do
///     npars <- case theDef def of
///                DataOrRecSig n IsData -> return n
///                _ -> throwError $ DefineDataNotData x
///     ...
///     liftTCM $ checkDataDef i x YesPositivityCheck YesUniverseCheck (A.DataDefParams Set.empty lams) as
/// ```
///
/// The definition itself is not ported: it reifies the signature's
/// parameter telescope back to abstract syntax (`reify =<< theTel <$>
/// telViewUpTo npars t`) and renames the constructors' parameters to it
/// (`substNames'`).  A declared data signature is refused here.
pub(crate) fn tc_define_data(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    x: TermId,
    cs: TermId,
    d: D,
) -> TCM<TermId> {
    if !st.may_declare {
        return Err(TCErr::NotImplemented(
            "defineData from a tactic under variables past the module parameters and outside unquoteM's fresh section (inFreshModuleIfFreeParams)",
        ));
    }
    // `uqFun2 tcDefineData u v`: `x :: QName` and
    // `cs :: [(QName, (Quantity, R.Type))]` are unquoted first.
    let x = u::un_qname(tc, x)?;
    let _cs = u::un_list(tc, cs, d, |tc, t, d| {
        let (c, qt) = u::un_pair(tc, t)?;
        let c = u::un_qname(tc, c)?;
        let (q, ty) = u::un_pair(tc, qt)?;
        let q = u::un_quantity(tc, q)?;
        let ty = u::un_term(tc, ty, d)?;
        Ok((c, q, ty))
    })?;
    st.set_dirty();
    let visible = match tc.st.def_id(x) {
        None => None,
        Some(i) => match crate::opacity::visible_def(tc.st, &tc.env, i) {
            Some(def) => Some(def.the_def.clone()),
            None => {
                return Err(TCErr::NotImplemented(
                    "defineData of a name whose definition is not visible here \
                     (getConstInfo' answers Left SigAbstract, Unquote.hs:1044)",
                ))
            }
        },
    };
    match visible {
        None => Err(u::throw(tc, crate::monad::base::UnquoteError::MissingDeclaration(x))),
        // `DataOrRecSig n IsData`.  This port's signature does not record
        // whether a `DataOrRecSig` is a data or a record signature; both are
        // refused below, so the difference is not observable.
        Some(crate::monad::state::Defn::DataOrRecSig { .. }) => Err(TCErr::NotImplemented(
            "defineData (Unquote.hs:1050-1080: checkDataDef over reflected constructors, \
             with the parameter telescope reified and renamed)",
        )),
        Some(_) => Err(u::throw(tc, crate::monad::base::UnquoteError::DefineDataNotData(x))),
    }
}
