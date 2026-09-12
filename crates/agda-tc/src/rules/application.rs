//! `Agda.TypeChecking.Rules.Application`: heads, spines and implicit insertion.
//!
//! # Coverage
//!
//! [`check_application`] handles: variables, defined constants, unambiguous
//! constructors, `_`/`?` as a head, the universe names (`Set ℓ` and friends),
//! and anything [`crate::rules::term::infer_expr`] can infer.  Implicit and
//! instance arguments are inserted, named implicit arguments are matched
//! (against the binder's name — see below), and a blocked function type
//! postpones rather than failing.
//!
//! It does **not** handle: projections (prefix or postfix, ambiguous or not),
//! ambiguous constructors, pattern synonyms, macros, `unquote` as a head, the
//! cubical primitives' side conditions, `sharp`, or instance *resolution*
//! (`FindInstance` is created but the solver in `constraints.rs` does not run
//! it in this wave).
//!
//! # Deviations from the Haskell original
//!
//! * **The target-type shortcut is not ported.**  Upstream's
//!   `checkArgumentsE'` carries `sChecked`/`sSkipCheck`/`isRigid` — roughly 90
//!   lines — to compare the application's target type to the expected type
//!   *before* checking the arguments, so that a mismatch is reported at the
//!   right place and `coerce'` can be skipped.  It is an error-message and
//!   constraint-ordering optimisation, not a soundness condition: every path
//!   through it ends in either `compareType tgt1 sResultType` or a final
//!   `coerce`, and this port always takes the latter.  The cost is worse error
//!   locations on over-applied functions and, occasionally, a constraint solved
//!   later than upstream would.
//! * **Named implicit arguments match on `domName`, falling back to the binder
//!   name.**  [`dom_label`] is `bareNameWithDefault "_" dom` with upstream's
//!   `forceName` folded into the reader rather than the writer: a `Dom` built
//!   from a typed binding carries the label the user wrote
//!   ([`term::mk_dom_named`]), and one built anywhere else has no label and is
//!   matched on the `Pi`'s `Abs` binder name, which is the string upstream's
//!   `forceName` would have defaulted to.  The two differ exactly when the
//!   label was written and is not the bound name — `{_ = A : Set} → A → A`,
//!   where `id {A = X}` is `[WrongNamedArgument]` (`test/Fail/Issue952-unnamed`).
//! * **`freeVarsToApply` is real.**  It used to be the identity, which was
//!   wrong for a definition inside a parameterised module — the recorded type
//!   mentions the module parameter and the use applied nothing — and
//!   [`decl::check_section`](crate::rules::decl::check_section) refused a
//!   parameterised module outright rather than let one reach the signature.
//!   `Signature` now has `sigSections`, so
//!   [`decl::free_vars_to_apply`](crate::rules::decl::free_vars_to_apply) is
//!   `moduleParamsToApply` proper and [`infer_def`] applies its result to the
//!   head the way upstream's `mkTerm vs` does.  A name outside any
//!   parameterised module still gets `[]` and still takes the
//!   defunctionalised `HeadApp::Def` path, so nothing that worked before pays
//!   for it.
//! * The spine loop is iterative with an explicit `while`, per PORTING.md's ban
//!   on unbounded recursion over user-controlled depth.  Upstream's
//!   `checkArgumentsE'` is tail-recursive, which Haskell makes free and Rust
//!   does not.



use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{self, NamedArg};

use crate::monad::base::{Call, Comparison, Tc, TCErr, TCM, TypeError};
use crate::monad::state::{ArgsContinuation, Defn, HeadApp, TypeCheckingProblem};
use crate::rules::term::{
    self, check_named_arg, is_name_of_univ, scoped_expr, UnivSize,
};
use crate::rules::{apply_head, generic_error, type_error, ExpandHidden};
use crate::syntax_internal::{
    Abs, Blocker, DomId, Elim, SortId, Term, TermId, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* Heads                                                                      */
/* -------------------------------------------------------------------------- */

/// `inferHead`: the head as a defunctionalised `Elims -> Term`, and its type.
pub fn infer_head(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<(HeadApp, Type)> {
    match scoped_expr(e) {
        a::Expr::Var(x) => {
            let Some(vi) = crate::rules::get_var_info(tc, x)? else {
                return generic_error(tc, format!("variable {x} is not in scope"));
            };
            // `unless (usableRelevance a) …` and its three siblings.  This is
            // the *only* place compile-time irrelevance and run-time erasure
            // are enforced on a variable; see `rules::modality`.
            crate::rules::modality::check_variable_modality(tc, x, &vi.modality)?;
            let u = tc.st.terms.promote(vi.term);
            Ok((HeadApp::Term(u), vi.ty))
        }

        a::Expr::Def_(d) => {
            if d.suffix != a::name::Suffix::NoSuffix {
                // `A.Def'{} -> __IMPOSSIBLE__`: handled by
                // `check_head_application`'s universe case.
                return crate::monad::base::impossible();
            }
            // # Front-end deviation, found the hard way
            //
            // Upstream's `ToAbstract LetDef` binds a `let`-bound name with
            // `toAbstract (NewName LetBound x)`, i.e. as a *local* name, so a
            // reference to it is an `A.Var`.  This port's
            // `scope_check_let_def` instead calls `fresh_abstract_qname` and
            // `bind_name … KindOfName::FunName`, so a reference to a
            // `let`-bound name arrives here as an `A.Def'` whose `QName` has no
            // signature entry.  The `NameId` is the same either way, so the
            // variable stack is consulted first and the signature second; that
            // is correct for both spellings and costs one walk of a stack that
            // is a handful of entries deep.
            if let Some(vi) = crate::rules::get_var_info(tc, &d.name.name)? {
                // A `let`-bound name resolves here rather than in the `A.Var`
                // case (see the note above), so the guards have to be repeated:
                // upstream's `getVarInfo` covers `envLetBindings` too.
                crate::rules::modality::check_variable_modality(tc, &d.name.name, &vi.modality)?;
                let u = tc.st.terms.promote(vi.term);
                return Ok((HeadApp::Term(u), vi.ty));
            }
            infer_def(tc, &d.name)
        }

        a::Expr::Con(c) => {
            let Some(q) = c.get_unambiguous() else {
                return Err(TCErr::NotImplemented("ambiguous constructor"));
            };
            let Some((qid, ty, defn, _vs)) = term::const_info(tc, q)? else {
                return term::no_such_def(tc, q);
            };
            let Defn::Constructor(cd) = defn else {
                return generic_error(tc, "constructor head is not a constructor");
            };
            let con = cd.src_con;
            let _ = qid;
            // `Constructor{conPars = n} <- theDef <$> (instantiateDef =<<
            //  getConstInfo c); return (applyE u . drop n, a)` — `n` is the
            // *instantiated* count, i.e. the data type's own parameters with
            // the module's already subtracted, and `u = Con con ConOCon []`
            // discards the module parameters `inferDef` would have applied.
            // Both halves come out of `const_info` above.
            Ok((
                HeadApp::Con {
                    con,
                    drop_pars: cd.n_pars,
                },
                ty,
            ))
        }

        // `inferMeta`: a hole in head position gets a fresh type.
        a::Expr::Underscore(i) => infer_meta(tc, i),
        a::Expr::QuestionMark(q) => infer_meta(tc, &q.info),

        a::Expr::Proj(_) => Err(TCErr::NotImplemented(
            "projection application (Rules/Application.hs checkProjApp)",
        )),

        e => {
            let (v, t) = term::infer_expr(tc, e)?;
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
    }
}

fn infer_meta(tc: &mut Tc<'_>, i: &agda_syntax::info::MetaInfo) -> TCM<(HeadApp, Type)> {
    match i.number {
        None => {
            let t = term::new_type_meta(tc)?;
            let (_, v) = crate::meta_vars::new_value_meta(tc, t)?;
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
        Some(x) => {
            let v = tc.st.terms.meta_v(Tier::Scratch, x, &[]);
            let t = crate::meta_vars::meta_type(tc, x)?;
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
    }
}

/// `inferDef` / `inferHeadDef`.
///
/// ```haskell
/// inferDef x = do
///   d <- getConstInfo x
///   checkModality x d
///   ...
/// ```
///
/// The `checkModality` call is
/// [`modality::check_definition_modality`](crate::rules::modality::check_definition_modality).
/// It was missing until `Rules/Decl` landed, and its absence was a **wrong
/// accept**: see that function's header, and
/// [`Definition::modality`](crate::monad::state::Definition::modality) for the
/// field it needed.
pub fn infer_def(tc: &mut Tc<'_>, x: &a::name::QName) -> TCM<(HeadApp, Type)> {
    let qid = tc.st.terms.intern_qname(x.clone());
    tc.trace_call(Call::InferDef(qid), |tc| {
        let Some((qid, ty, defn, vs)) = term::const_info(tc, x)? else {
            return term::no_such_def(tc, x);
        };
        // `checkModality x d`.  Upstream reads `defArgInfo` and `funProj` off
        // the very `Definition` `getConstInfo` returned, so this is that same
        // lookup and not a second one.
        {
            let m = tc
                .st
                .def_id(qid)
                .and_then(|d| tc.st.definition(d))
                .map(|d| d.modality.clone());
            if let Some(m) = m {
                let is_proj = match &defn {
                    Defn::Function(f) => f.projection.is_some(),
                    _ => false,
                };
                crate::rules::modality::check_definition_modality(tc, x, &m, is_proj)?;
            }
        }
        match defn {
            Defn::GeneralizableVar => Err(TCErr::NotImplemented(
                "generalisable variable in a term",
            )),
            // A constructor reached through `Def` rather than `Con` still has to
            // drop its parameters.  `cd.n_pars` is already instantiated; see
            // the `A.Con` arm of [`infer_head`].
            Defn::Constructor(cd) => Ok((
                HeadApp::Con {
                    con: cd.src_con,
                    drop_pars: cd.n_pars,
                },
                ty,
            )),
            // `let v = mkTerm vs`, where `mkTerm = \args -> Def x (map Apply
            // args)`: a name defined inside a parameterised module is applied
            // to that module's parameters *first*, and the spine the caller
            // checks goes after them.
            //
            // The common case — no enclosing section — keeps the
            // defunctionalised `HeadApp::Def`, so nothing outside a
            // parameterised module pays for this.
            _ if vs.is_empty() => Ok((HeadApp::Def(qid), ty)),
            _ => {
                let v = tc.st.terms.def(Tier::Scratch, qid, &vs);
                let u = tc.st.terms.promote(v);
                Ok((HeadApp::Term(u), ty))
            }
        }
    })
}

/* -------------------------------------------------------------------------- */
/* checkApplication                                                           */
/* -------------------------------------------------------------------------- */

/// `checkApplication`.
pub fn check_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    match scoped_expr(hd) {
        a::Expr::Proj(_) => Err(TCErr::NotImplemented("projection application")),
        a::Expr::Con(c) if c.get_unambiguous().is_none() => {
            Err(TCErr::NotImplemented("ambiguous constructor application"))
        }
        a::Expr::PatternSyn(_) => Err(TCErr::NotImplemented("pattern synonym application")),
        a::Expr::Macro(_) => Err(TCErr::NotImplemented("macro application")),
        a::Expr::Unquote(_) => Err(TCErr::NotImplemented("unquote")),
        _ => check_head_application(tc, cmp, t, hd, args),
    }
}

/// `inferApplication`.
pub fn infer_application(
    tc: &mut Tc<'_>,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    // `Set ℓ` in inference position.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(&d.name) {
            let s = univ_sort(tc, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return Ok((v, ty));
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let st = match check_arguments_e(tc, ExpandHidden::DontExpandLast, hd, args, t0)? {
        Ok(st) => st,
        Err(blocked) => {
            let t = term::new_type_meta(tc)?;
            let tail = &args[args.len() - blocked.remaining..];
            let v = postpone_args(
                tc,
                blocked,
                Comparison::CmpEq,
                ExpandHidden::DontExpandLast,
                hd,
                tail,
                t,
                ArgsContinuation::ApplyHead(f),
            )?;
            return Ok((v, t));
        }
    };
    let v = apply_head(tc, f, &st.elims)?;
    Ok((v, st.fun_type))
}

/// `checkHeadApplication`.
fn check_head_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: Type,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<TermId> {
    // `checkUniv`: `Set`, `Prop`, `SSet`, with or without a level argument.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(&d.name) {
            let s = univ_sort(tc, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return crate::conversion::coerce(tc, cmp, v, ty, t);
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let exph = if tc.env.flags.expand_last() {
        ExpandHidden::ExpandLast
    } else {
        ExpandHidden::DontExpandLast
    };
    check_arguments(
        tc,
        cmp,
        exph,
        hd,
        args,
        &[],
        t0,
        t,
        ArgsContinuation::CoerceHead(f),
    )
}

/// The sort a universe name denotes, given its suffix and its arguments.
fn univ_sort(
    tc: &mut Tc<'_>,
    size: UnivSize,
    u: crate::syntax_internal::Univ,
    suffix: a::name::Suffix,
    args: &[&NamedArg<a::Expr>],
) -> TCM<SortId> {
    let n = match suffix {
        a::name::Suffix::NoSuffix => 0,
        a::name::Suffix::Suffix(k) => u32::try_from(k).unwrap_or(0),
    };
    match size {
        UnivSize::ULarge => {
            if !args.is_empty() {
                return generic_error(tc, "a large universe takes no level argument");
            }
            Ok(tc.st.terms.inf_sort(Tier::Scratch, u, n))
        }
        UnivSize::USmall => match args {
            [] => {
                let l = tc.st.terms.closed_level(Tier::Scratch, n);
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l))
            }
            [arg] if common::visible(*arg) => {
                let lvl = crate::conversion::levels::level_type_pub(tc);
                let v = check_named_arg(tc, arg, lvl)?;
                let view = crate::conversion::levels::level_view(tc, v)?;
                let l = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, &view);
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l))
            }
            _ => generic_error(tc, "a universe takes exactly one level argument"),
        },
    }
}

/// The type of a sort: `El (univSort s) (Sort s)`.
fn univ_type_of(tc: &mut Tc<'_>, s: SortId) -> TCM<Type> {
    let up = term::univ_sort(tc, s);
    let term = tc.st.terms.sort_term(Tier::Scratch, s);
    Ok(Type { sort: up, term })
}

/* -------------------------------------------------------------------------- */
/* Spines                                                                     */
/* -------------------------------------------------------------------------- */

/// A successful run of [`check_arguments_e`]: upstream's `ArgsCheckState`.
pub struct ArgsState {
    /// `acCheckedArgs`.
    pub elims: Vec<Elim>,
    /// `acType`: the type of the head after the spine.
    pub fun_type: Type,
}

/// A run that blocked: everything checked so far, plus what is left.
pub struct BlockedArgs {
    pub elims: Vec<Elim>,
    pub fun_type: Type,
    /// How many of the arguments are still unchecked, counted from the end.
    pub remaining: usize,
    pub blocker: Blocker,
}

/// `checkArguments`: run the spine checker, then continue or postpone.
///
/// `prefix` is the spine an earlier, postponed run already checked; it is empty
/// on the first attempt.  This is upstream's `acCheckedArgs` surviving across
/// the postponement, which upstream keeps alive inside the captured closure.
#[allow(clippy::too_many_arguments)]
pub fn check_arguments(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    prefix: &[Elim],
    t0: Type,
    t: Type,
    k: ArgsContinuation,
) -> TCM<TermId> {
    match check_arguments_e(tc, exph, hd, args, t0)? {
        Ok(st) => {
            let mut es = prefix.to_vec();
            es.extend_from_slice(&st.elims);
            let v = apply_head(tc, k.head(), &es)?;
            match k {
                ArgsContinuation::ApplyHead(_) => Ok(v),
                ArgsContinuation::CoerceHead(_) => {
                    crate::conversion::coerce(tc, cmp, v, st.fun_type, t)
                }
            }
        }
        Err(mut blocked) => {
            let mut es = prefix.to_vec();
            es.append(&mut blocked.elims);
            blocked.elims = es;
            let tail = &args[args.len() - blocked.remaining..];
            postpone_args(tc, blocked, cmp, exph, hd, tail, t, k)
        }
    }
}

/// `postponeArgs`.
///
/// This is the only place in the crate that mints an
/// [`ExprRef`](crate::monad::state::ExprRef): §3.6's arena earns its keep here
/// and nowhere else.
#[allow(clippy::too_many_arguments)]
fn postpone_args(
    tc: &mut Tc<'_>,
    blocked: BlockedArgs,
    cmp: Comparison,
    exph: ExpandHidden,
    hd: &a::Expr,
    remaining: &[&NamedArg<a::Expr>],
    t: Type,
    k: ArgsContinuation,
) -> TCM<TermId> {
    let head = tc.st.exprs.intern(hd);
    let owned: Vec<NamedArg<a::Expr>> = remaining.iter().map(|x| (*x).clone()).collect();
    let args = tc.st.exprs.intern_args(&owned);
    let prefix = persist_elims(tc, &blocked.elims);
    let ty0 = tc.st.terms.promote_ty(blocked.fun_type);
    let ty1 = tc.st.terms.promote_ty(t);
    let blocker = blocked.blocker;
    crate::rules::postpone_type_checking_problem(
        tc,
        TypeCheckingProblem::CheckArgs {
            cmp,
            expand_last: !exph.is_dont_expand_last(),
            head,
            args,
            prefix,
            ty0,
            ty1,
            k,
        },
        blocker,
    )
}

/// `checkArgumentsE`: check `args` against the function type `t0`.
///
/// `Ok(Ok(st))` is success; `Ok(Err(b))` means the function type is blocked and
/// the caller should postpone.  A real type error is `Err`.
pub fn check_arguments_e(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    tc.trace_call(Call::CheckArguments, |tc| {
        check_arguments_e_go(tc, exph, hd, args, t0)
    })
}

fn check_arguments_e_go(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    let _ = hd;
    let mut elims: Vec<Elim> = Vec::with_capacity(args.len());
    let mut fun_type = t0;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i];
        let want_h = arg.info.hiding;
        let want_name = common::bare_name_of(arg);

        // `implicitCheckedArgs`: insert hidden and instance arguments until the
        // domain fits the argument in front of us.
        //
        // `inserted` is upstream's `xs`, reduced to the one bit of it that is
        // ever tested.  `implicitCheckedArgs` returns each inserted argument
        // as `Named (Just (WithOrigin Inserted (unranged x))) carg`
        // (`Implicit.hs:140`) — the name is *unconditionally* `Just` — so
        // `xs = catMaybes mxs` is non-empty exactly when at least one implicit
        // was inserted, and both `List1.ifNull xs` tests below are really
        // "did we insert anything?".
        let mut inserted = 0usize;
        let (d, cod) = loop {
            match pi_view(tc, fun_type)? {
                PiView::Blocked(blocker) => {
                    return Ok(Err(BlockedArgs {
                        elims,
                        fun_type,
                        remaining: args.len() - i,
                        blocker,
                    }))
                }
                PiView::NotPi => {
                    // Upstream's `shouldBePi` (`Rules/Application.hs:676`):
                    // we ran out of function types.  Three arms, and this
                    // port used to have none of them — it raised `ShouldBePi`,
                    // which is `isType`'s and `insertHiddenLambdas`' error and
                    // never `checkArgumentsE`'s.
                    //
                    //   a) the argument is explicit                -> CannotApply
                    //   b) implicit, and we inserted nothing       -> CannotApply
                    //      (so the type was never a function type)
                    //   c) implicit, and we did insert some        -> WrongNamedArgument
                    //      (we went looking for the name and ran out)
                    return if common::visible(&want_h) || inserted == 0 {
                        type_error(tc, TypeError::CannotApply)
                    } else {
                        type_error(tc, TypeError::WrongNamedArgument)
                    };
                }
                PiView::Pi(d, cod) => {
                    let di = tc.st.terms.dom(d).info;
                    let dh = tc.st.terms.arg_info(di).hiding;
                    let fits = common::visible(&dh)
                        || (common::same_hiding(&dh, &want_h)
                            && match want_name {
                                None => true,
                                Some(n) => n == dom_label(tc, d, cod.name),
                            });
                    if fits {
                        break (d, cod);
                    }
                    let a = term::dom_type(tc, d);
                    let (_, u) = inserted_meta(tc, dh, a)?;
                    inserted += 1;
                    elims.push(Elim::Apply(di, u));
                    fun_type = apply_cod(tc, cod, u);
                }
            }
        };

        let di = tc.st.terms.dom(d).info;
        let dh = tc.st.terms.arg_info(di).hiding;
        let named_ok = common::visible(&want_h)
            || match want_name {
                None => true,
                Some(n) => n == dom_label(tc, d, cod.name),
            };
        if !common::same_hiding(&dh, &want_h) || !named_ok {
            // Upstream's `wrongPi` (`Rules/Application.hs:689`): we have a
            // function type left but it is the wrong one.  The argument must
            // be implicit here — a visible one would have run the loop out of
            // function types instead — so upstream's case (a) cannot arise,
            // and the split is exactly
            //
            //     wrongPi = List1.ifNull xs
            //       {-then-} (typeError $ WrongHidingInApplication sFunType)
            //       {-else-} (typeError . WrongNamedArgument arg)
            //
            // i.e. "we inserted implicits looking for this name and did not
            // find it" is a *naming* complaint, and "we inserted none" is a
            // *hiding* complaint.  Both were one `GenericError`, which
            // `agda-cli` will not tag, so `test/Fail/WrongHidingInApplication`
            // and `test/Fail/WrongNamedArgument` both exited 86 while
            // rejecting for their goldens' own reasons.
            return if inserted == 0 {
                type_error(tc, TypeError::WrongHidingInApplication)
            } else {
                type_error(tc, TypeError::WrongNamedArgument)
            };
        }
        let a = term::dom_type(tc, d);
        // `applyDomToContext dom $ checkNamedArg …` (`Rules/Application.hs`
        // 811): the domain's modality says what modal position the argument is
        // in, so an irrelevant argument may mention irrelevant variables and an
        // erased one erased variables.  Without this the guards in `inferHead`
        // would reject every well-typed use of a modality.
        let u = crate::rules::modality::apply_dom_to_context(tc, d, |tc| {
            check_named_arg(tc, arg, a)
        })?;
        elims.push(Elim::Apply(di, u));
        fun_type = apply_cod(tc, cod, u);
        i += 1;
    }

    // Trailing hidden arguments.
    //
    // Upstream decides whether to insert by reducing the *expected result type*
    // and asking whether it is itself a hidden `Pi` of the same hiding.  The
    // expected type is not threaded this far here, so the rule is the
    // conservative half of upstream's: insert while the type is a hidden `Pi`,
    // stop on anything else.  The difference shows only when the expected type
    // is itself a hidden function type, where upstream inserts nothing and this
    // inserts a meta that the subsequent `coerce` then has to solve.
    if !exph.is_dont_expand_last() {
        while let PiView::Pi(d, cod) = pi_view(tc, fun_type)? {
            let di = tc.st.terms.dom(d).info;
            let dh = tc.st.terms.arg_info(di).hiding;
            if common::visible(&dh) {
                break;
            }
            let a = term::dom_type(tc, d);
            let (_, u) = inserted_meta(tc, dh, a)?;
            elims.push(Elim::Apply(di, u));
            fun_type = apply_cod(tc, cod, u);
        }
    }

    Ok(Ok(ArgsState { elims, fun_type }))
}

/// The meta that `implicitCheckedArgs` inserts for an omitted argument.
///
/// `TypeChecking/Implicit.hs` 118—135 picks the *kind* of meta off the
/// domain's hiding before creating it:
///
/// ```haskell
/// kind <- if hidden (dom ^. dInfo) then return UnificationMeta else do
///           ...
///           return InstanceMeta
/// (_, v) <- newMetaArg kind x CmpLeq dom
/// ```
///
/// and `newMetaArg` (same file, 175—185) dispatches
/// `InstanceMeta -> newInstanceMeta`, `UnificationMeta ->
/// newNamedValueMeta RunMetaOccursCheck`.  Note that the test is `hidden`,
/// not `not visible`: `Hiding.hs`'s `hidden` is `Hidden` only, so an
/// `Instance{}` domain — which is the only other invisible kind — takes the
/// instance branch.
///
/// # Why the distinction is a soundness one and not cosmetic
///
/// An instance meta carries an awake `FindInstance` constraint; a unification
/// meta carries nothing.  Inserting a unification meta for an instance domain
/// means nothing ever looks for a candidate, the meta simply stays open, and
/// an open meta is only a *warning* in `decl::check_solved`.  That is how
/// `test/Fail/InstanceArgumentsNotFound.agda` checked clean.
fn inserted_meta(
    tc: &mut Tc<'_>,
    dh: common::Hiding,
    a: Type,
) -> TCM<(agda_syntax::common::MetaId, TermId)> {
    if common::is_instance(&dh) {
        crate::meta_vars::new_instance_meta(tc, a)
    } else {
        crate::meta_vars::new_value_meta(tc, a)
    }
}

/// `bareNameWithDefault "_" dom`: the label a named argument `{x = e}` has to
/// match to fill this domain.
///
/// Upstream's `domFromNamedArgName` runs `forceName`, which makes `domName`
/// `Just` on *every* `Dom` built from a typed binding, defaulting to the bound
/// name.  This port only stores a label that was actually written
/// ([`term::mk_dom_named`]); `binder` is the `Pi`'s `Abs` name, which is the
/// string `forceName` would have supplied, so the two agree everywhere.
pub(crate) fn dom_label(tc: &Tc<'_>, d: DomId, binder: agda_utils::Symbol) -> agda_utils::Symbol {
    let n = tc.st.terms.dom(d).name;
    match tc.st.terms.named_name(n) {
        Some(n) => n.thing.thing,
        None => binder,
    }
}

enum PiView {
    Pi(DomId, Abs<Type>),
    Blocked(Blocker),
    NotPi,
}

fn pi_view(tc: &mut Tc<'_>, t: Type) -> TCM<PiView> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let blocker = b.blocker();
    Ok(match tc.st.terms.term(b.ignore()) {
        Term::Pi(d, cod) => PiView::Pi(d, cod),
        _ => {
            if blocker.is_never() || blocker.is_always() {
                PiView::NotPi
            } else {
                PiView::Blocked(blocker)
            }
        }
    })
}

/// `absApp b u` at the type level.
fn apply_cod(tc: &mut Tc<'_>, cod: Abs<Type>, u: TermId) -> Type {
    crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u)
}

/// Promote a spine so that it can be stored in a postponed problem.
fn persist_elims(tc: &mut Tc<'_>, es: &[Elim]) -> Box<[Elim]> {
    es.iter()
        .map(|e| match *e {
            Elim::Apply(i, t) => Elim::Apply(i, tc.st.terms.promote(t).get()),
            Elim::Proj(o, q) => Elim::Proj(o, q),
            Elim::IApply(x, y, r) => Elim::IApply(
                tc.st.terms.promote(x).get(),
                tc.st.terms.promote(y).get(),
                tc.st.terms.promote(r).get(),
            ),
        })
        .collect()
}
