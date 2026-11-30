//! `quoteDefn` (`TypeChecking/Quote.hs`), for `getDefinition`.
//!
//! Every shape whose reflected form is read off the *signature* rather than
//! off this port's elaboration is quoted: data types (`np` and the
//! constructor list), records (constructor and fields), constructors,
//! postulates and primitives.  A **function**'s definition is its clause list —
//! telescopes, de Bruijn patterns, dot patterns, the clause bodies — and so it
//! exposes this port's elaboration exactly. It is quoted, with the known
//! differences either closed where the clauses are made (wildcard and
//! absurd-pattern telescope names, `PatOAbsurd` origins, `delta`'s unrenamed
//! names) or at quote time (eta-contraction), and the rest refused: Nat
//! literal patterns, references to with-functions, pattern-matching lambdas,
//! projection-like functions, and a function asked about from inside its own
//! parameterised module. `scripts/quote-clause-oracle.sh` compares whole
//! reflected definitions with agda's. A primitive with clauses is still
//! refused.

use super::quote::QuotingKit;
use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::builtin::get_builtin_;
use crate::monad::state::Defn;
use crate::syntax_internal::{Elim, QNameId, TermId, Tier};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common;

fn ap(tc: &mut Tc<'_>, f: TermId, args: &[TermId]) -> TermId {
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    let es: Vec<Elim> = args.iter().map(|&a| Elim::Apply(info, a)).collect();
    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &es)
}

/// `tcGetDefinition x = quoteDefn =<< instantiateDef =<< constInfo x`, or,
/// under `withReconstructed true`, `tcGetDefinitionRecons x`
/// (`Unquote.hs:946-990`): a function's clauses have their telescopes and
/// bodies reconstructed first; every other definition is quoted as is (no
/// term in it is quoted).
pub fn quote_definition(tc: &mut Tc<'_>, x: QNameId, recons: bool) -> TCM<TermId> {
    let qn = tc.st.terms.qname(x).clone();
    let Some((_, def_ty, defn, vs)) = crate::rules::term::const_info(tc, &qn)? else {
        // `constInfo`'s `unquoteError $ UnboundName x` (`Unquote.hs:923-925`).
        return crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::UnquoteFailed(crate::monad::base::UnquoteError::UnboundName(x)),
        );
    };
    let mut kit = QuotingKit::new(tc)?;
    kit.reconstructed = recons;
    let n_applied = vs.len() as u32;
    let d = &defn;
    if let Defn::AbstractDefn(_) = d {
        // `AbstractDefn{} -> pure agdaDefinitionPostulate`.
        return get_builtin_(tc.st, B::BuiltinAgdaDefinitionPostulate);
    }
    match d {
        // ```haskell
        // Function{funClauses = cs, funProjection = proj} -> do
        //   cs <- return $ filter (not . generatedClause) cs
        //   agdaDefinitionFunDef !@ quoteList (quoteClause proj) cs
        // ```
        Defn::Function(fd) => {
            // `instantiateDef` applies the free module variables to the
            // clauses (`instance Apply Clause`, `Substitute.hs:403`), which
            // `rules::decl::instantiate_defn` does not do for a function.
            // Asked from inside the function's own parameterised module it is
            // done below, by [`super::quote::apply_clause`].
            let mut applied: Vec<TermId> = vs
                .iter()
                .filter_map(|e| match e {
                    Elim::Apply(_, v) => Some(*v),
                    _ => None,
                })
                .collect();
            if applied.len() != vs.len() {
                // `applyE t es = apply t $ mustAllApplyElims es`.
                return crate::monad::base::impossible();
            }
            // `instance Apply Defn` at a projection(-like) function
            // (`Substitute.hs:356-374`):
            //
            // ```haskell
            // case p0 `apply` args of
            //   p@Projection{ projIndex = n }
            //     -- case: applied only to parameters
            //     | n > 0     -> d { funProjection = Right p }
            //     -- case: applied also to record value (and possibly more)
            //     | otherwise -> d { funClauses = apply cs args', … }
            // ```
            //
            // Applied only to parameters the clauses are left alone and
            // `projIndex` drops by `size args`, so `quoteClause (Right p)`
            // restores that many fewer.  The other case (the principal
            // argument is itself a module parameter) is refused.
            let mut proj_applied: u32 = 0;
            if n_applied > 0 {
                if let Some(p) = fd.projection.as_deref() {
                    if n_applied >= p.index {
                        return Err(TCErr::NotImplemented(
                            "getDefinition of a projection(-like) function whose principal \
                             argument is a module parameter in scope (Apply Defn, n <= 0)",
                        ));
                    }
                    proj_applied = n_applied;
                    applied.clear();
                }
            }
            // `quoteClause (Right p)` restores the dropped parameters of a
            // projection or projection-like function (#5128): the first
            // `projIndex p - 1` entries of the clause telescope.
            //
            // A proper projection's clause, `p (c xs) = x_i` over `ptel ++
            // ftel` (`Rules/Record.hs:540`), is not stored by this port
            // (`rules::record`'s header); it is rebuilt here.
            let (like_n, own): (Option<usize>, Option<crate::syntax_internal::Clause>) =
                match fd.projection.as_deref() {
                    None => (None, None),
                    Some(p) if p.index == 0 => {
                        return Err(TCErr::NotImplemented(
                            "getDefinition of a projection with projIndex 0",
                        ));
                    }
                    Some(p) if p.orig.is_none() => (Some((p.index - 1) as usize), None),
                    // A proper projection that *has* stored clauses: a module
                    // application's copy (`open R ⦃ ... ⦄`), whose clause is
                    // the copy's `f = R.f`.  Upstream's `abstract tel` of such
                    // a copy (`Substitute.hs:716-737`), when the record
                    // argument was applied as `var 0` (copy `projIndex` 0),
                    // abstracts the clause *patterns* over the last telescope
                    // entry only and its telescope over all of it; quoting
                    // then puts the `projIndex - 1 = |tel| - 1` parameters
                    // back in front (`quoteClause (Right p)`, #5128).  This
                    // port abstracts the copy's clause over the whole
                    // telescope, so a clause whose patterns are exactly the
                    // telescope's variables in order is already upstream's
                    // `pars ++ ps`, and is quoted with nothing restored.  The
                    // other copy shape (`projIndex > 0` at copy time, patterns
                    // abstracted over nothing) is refused.
                    Some(p) if !fd.clauses.is_empty() && !recons => {
                        let full = fd.clauses.iter().all(|c| {
                            crate::iapply_confluence::has_def_p(&c.named_pats) || {
                                let m = c.tel.len();
                                m == p.index as usize
                                    && c.named_pats.len() == m
                                    && c.named_pats.iter().enumerate().all(|(j, q)| {
                                        matches!(
                                            &q.thing.thing,
                                            crate::syntax_internal::Pattern::VarP(_, v)
                                                if v.index as usize == m - 1 - j
                                        )
                                    })
                            }
                        });
                        if !full {
                            return Err(TCErr::NotImplemented(
                                "getDefinition of a copied projection whose clause is not \
                                 abstracted over its whole telescope",
                            ));
                        }
                        (Some(0), None)
                    }
                    Some(p) => {
                        if recons {
                            return Err(TCErr::NotImplemented(
                                "getDefinition of a projection under withReconstructed",
                            ));
                        }
                        let p = p.clone();
                        // The clause is the signature's own (`Apply Defn`
                        // leaves a projection's clauses alone when it is
                        // applied to parameters only), so it is rebuilt from
                        // the unapplied type.
                        let raw_ty = match tc.st.def_id(x).and_then(|d| tc.st.definition(d)) {
                            Some(d) if proj_applied > 0 => d.ty.get(),
                            _ => def_ty,
                        };
                        let Some(cl) = crate::rules::record::projection_clause(tc, x, raw_ty, &p)?
                        else {
                            return Err(TCErr::NotImplemented(
                                "getDefinition of a projection whose record telescope does \
                                 not match its projIndex",
                            ));
                        };
                        (Some((p.index - 1) as usize), Some(cl))
                    }
                };
            // `generatedClause cl = hasDefP (namedClausePats cl)`.
            let cs: Vec<crate::syntax_internal::Clause> = match own {
                Some(cl) => vec![cl],
                None => fd
                    .clauses
                    .iter()
                    .filter(|c| !crate::iapply_confluence::has_def_p(&c.named_pats))
                    .cloned()
                    .collect(),
            };
            // `instantiateDef`: ``cl `apply` vs`` for every clause.
            let cs = if applied.is_empty() {
                cs
            } else {
                let mut out = Vec::with_capacity(cs.len());
                for c in cs {
                    out.push(super::quote::apply_clause(tc, c, &applied)?);
                }
                out
            };
            // `tcGetDefinitionRecons` reconstructs *every* clause, the
            // generated ones too, before `quoteDefn` filters them; whether
            // this port's generated clauses reconstruct as agda's do is not
            // established, so a function with any is refused.
            if recons && cs.len() != fd.clauses.len() {
                return Err(TCErr::NotImplemented(
                    "getDefinition under withReconstructed of a function with generated clauses",
                ));
            }
            let cs = if recons {
                let mut out = Vec::with_capacity(cs.len());
                for c in cs {
                    out.push(recons_clause(tc, c)?);
                }
                out
            } else {
                cs
            };
            // #5128: restore dropped parameters if projection-like
            // (`Quote.hs:212`):
            //
            // ```haskell
            // ps' = pars ++ ps where
            //   n    = projIndex p - 1
            //   pars = map toVar $ take n $ zip (downFrom $ size tel) (telToList tel)
            //   toVar (i, d) = argFromDom d <&> \ (x, _) -> unnamed $ I.varP (DBPatVar x i)
            // ```
            let like_n = match like_n {
                None => None,
                Some(n) if n >= proj_applied as usize => Some(n - proj_applied as usize),
                // The copied-projection shape above restores nothing; applied
                // to parameters it is not upstream's clause.
                Some(_) => {
                    return Err(TCErr::NotImplemented(
                        "getDefinition of a copied projection from inside a parameterised module",
                    ))
                }
            };
            let cs: Vec<crate::syntax_internal::Clause> = match like_n {
                None => cs,
                Some(n) => cs
                    .into_iter()
                    .map(|mut c| {
                        let size = c.tel.len();
                        let mut ps = Vec::with_capacity(n + c.named_pats.len());
                        for (j, e) in c.tel.entries.iter().take(n).enumerate() {
                            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
                            let p = crate::syntax_internal::Pattern::VarP(
                                crate::syntax_internal::PatternInfoId(0),
                                crate::syntax_internal::DBPatVar {
                                    name: e.name,
                                    index: (size - 1 - j) as u32,
                                },
                            );
                            ps.push(common::Arg::new(info, common::unnamed(p)));
                        }
                        ps.extend(c.named_pats.iter().cloned());
                        c.named_pats = ps.into_boxed_slice();
                        c
                    })
                    .collect(),
            };
            let c = get_builtin_(tc.st, B::BuiltinAgdaDefinitionFunDef)?;
            let qcs = kit.quote_clauses(tc, &cs)?;
            Ok(ap(tc, c, &[qcs]))
        }
        Defn::Primitive(p) if !p.clauses.is_empty() => Err(TCErr::NotImplemented(
            "getDefinition of a primitive with clauses (quoting clauses is not ported)",
        )),
        Defn::Primitive(_) => get_builtin_(tc.st, B::BuiltinAgdaDefinitionPrimitive),
        // `Datatype{dataPars = np, dataCons = cs}`, after `instantiateDef`
        // has applied the module parameters in scope.  `instantiate_defn`
        // already subtracted them from `n_pars` (`dataPars = np - size
        // args`, `Substitute.hs:379`), so `np` is quoted as it stands.
        // Subtracting `n_applied` again here quoted `0` for a one-parameter
        // `data D` inside `module M (A : Set)`, where agda 2.9.0 quotes `1`:
        // `np D ≡ 0` was a wrong accept.
        Defn::Datatype(dt) => {
            let np = dt.n_pars;
            let cons = dt.cons.to_vec();
            let c = get_builtin_(tc.st, B::BuiltinAgdaDefinitionDataDef)?;
            let npt = {
                let li = tc
                    .st
                    .terms
                    .intern_literal(agda_syntax::literal::Literal::LitNat(np.into()));
                tc.st.terms.lit(Tier::Scratch, li)
            };
            let names: Vec<TermId> = cons.into_iter().map(|q| QuotingKit::quote_name(tc, q)).collect();
            let l = kit.list(tc, names);
            Ok(ap(tc, c, &[npt, l]))
        }
        // `Record{recConHead = c, recFields = fs}`.
        Defn::Record(r) => {
            let con = tc.st.terms.con_head(r.con_head).name;
            let fields = r.fields.to_vec();
            let c = get_builtin_(tc.st, B::BuiltinAgdaDefinitionRecordDef)?;
            let qc = QuotingKit::quote_name(tc, con);
            let mut fs = Vec::with_capacity(fields.len());
            for f in fields {
                let info = tc.st.terms.intern_arg_info(f.info.clone());
                let qn = QuotingKit::quote_name(tc, f.thing);
                fs.push(kit.quote_arg_pub(tc, info, qn)?);
            }
            let l = kit.list(tc, fs);
            Ok(ap(tc, c, &[qc, l]))
        }
        // `Constructor{conData = d, conSrcCon = c}`: the quantity of the
        // source constructor's definition.
        Defn::Constructor(cd) => {
            let src = tc.st.terms.con_head(cd.src_con).name;
            let q = tc
                .st
                .def_id(src)
                .and_then(|i| tc.st.definition(i))
                .map(|d| d.modality.quantity.clone())
                .ok_or_else(|| TCErr::NotImplemented("getDefinition: a constructor with no source"))?;
            let c = get_builtin_(tc.st, B::BuiltinAgdaDefinitionDataConstructor)?;
            let qd = QuotingKit::quote_name(tc, cd.data_name);
            let qq = kit.quote_quantity_pub(q)?;
            Ok(ap(tc, c, &[qd, qq]))
        }
        Defn::Axiom { .. } | Defn::DataOrRecSig { .. } | Defn::GeneralizableVar { .. } => {
            get_builtin_(tc.st, B::BuiltinAgdaDefinitionPostulate)
        }
        Defn::AbstractDefn(_) => get_builtin_(tc.st, B::BuiltinAgdaDefinitionPostulate),
    }
}

/// `reconsClause` (`Unquote.hs:965`):
///
/// ```haskell
/// reconsClause c = do
///   tel' <- reconsTel $ clauseTel c
///   b' <- case (clauseType c, clauseBody c) of
///         (Just t, Just b) -> addContext (clauseTel c) $ do
///            bb <- locallyReduceAllDefs $ reconstructParameters' defaultAction (unArg t) b
///            return $ Just bb
///         _ -> return $ clauseBody c
///   return c{clauseBody=b', clauseTel=tel'}
/// ```
///
/// Upstream's stored clause has been through `instantiateFull`, whose `Term`
/// instance ends in `etaOnce`; this port's has not (see
/// `QuotingKit::quote_clause`), so the telescope and body are eta-contracted
/// *before* reconstruction, which is the order agda sees them in.
fn recons_clause(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::Clause,
) -> TCM<crate::syntax_internal::Clause> {
    use crate::syntax_internal::{Dom, Tele, Type};
    let mut c = c;
    // The stored (eta-contracted) telescope.
    let mut tel = Tele::empty();
    for e in &c.tel.entries {
        let dm = *tc.st.terms.dom(e.dom);
        let value = super::eta::eta_contract(tc, dm.value)?;
        let dom = tc.st.terms.alloc_dom(Tier::Scratch, Dom { value, ..dm });
        tel.extend(e.name, dom);
    }
    // `reconsTel`: each entry reconstructed under the *reconstructed*
    // entries before it.
    let mut tel2 = Tele::empty();
    for e in &tel.entries {
        let dm = *tc.st.terms.dom(e.dom);
        let Some(sort) = dm.sort else {
            return Err(TCErr::NotImplemented(
                "getDefinition under withReconstructed: a clause telescope entry with no sort",
            ));
        };
        let t = Type { sort, term: dm.value };
        let t = tc.add_context_tele(&tel2, |tc| recons_ty(tc, t))?;
        let dom = tc.st.terms.alloc_dom(Tier::Scratch, Dom { value: t.term, ..dm });
        tel2.extend(e.name, dom);
    }
    let body = match (c.ty.as_ref(), c.body) {
        (Some(t), Some(b)) => {
            let t = t.thing;
            let b = super::eta::eta_contract(tc, b)?;
            Some(tc.add_context_tele(&tel, |tc| {
                reduce_all_defs(tc, |tc| {
                    crate::reconstruct_parameters::reconstruct_parameters(tc, t, b)
                })
            })?)
        }
        // A body with no recorded type is left unreconstructed upstream and
        // so quoted *without* its parameters; whether this port records a
        // type exactly where agda does is not established.
        (None, Some(_)) => {
            return Err(TCErr::NotImplemented(
                "getDefinition under withReconstructed: a clause body with no clause type",
            ))
        }
        (_, None) => None,
    };
    c.tel = tel2;
    c.body = body;
    Ok(c)
}

fn reduce_all_defs<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    tc.scoped(
        |e| {
            std::rc::Rc::make_mut(&mut e.cold).reduce_defs =
                crate::monad::base::ReduceDefs::Everything
        },
        k,
    )
}

/// `locallyReduceAllDefs $ reconstructParametersInType t`.
fn recons_ty(
    tc: &mut Tc<'_>,
    t: crate::syntax_internal::Type,
) -> TCM<crate::syntax_internal::Type> {
    reduce_all_defs(tc, |tc| crate::reconstruct_parameters::reconstruct_parameters_in_type(tc, t))
}
