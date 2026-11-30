//! `Agda.TypeChecking.Unquote`'s `Unquote` class: decoding the reflected
//! syntax out of an internal term built from the reflection builtins'
//! constructors.
//!
//! Every decoder first runs [`reduce_quoted`] (`reduceQuotedTerm`): weak-head
//! normalisation with `locallyReduceAllDefs`, and upstream's
//! `BlockedOnMeta` when the term is stuck on a meta.  That outcome is the one
//! upstream answers by *postponing the whole tactic* as an `UnquoteTactic`
//! constraint, which `eval::unquote_tactic` does (`unquoteDecl` reports it).
//!
//! # Errors
//!
//! Upstream's `UnquoteError`s (`NonCanonical`, `ConInsteadOfDef`, …) become
//! `UnquoteFailed` type errors.  Here they are **refusals**.  `NonCanonical`
//! in particular means "this term did not reduce to a constructor", and a
//! port whose reduction is less complete than upstream's would report it
//! for a program agda accepts — an exit-42 *verdict* this build could not
//! stand behind.

use super::reflected::{RAbs, RArg, RClause, RElims, RPattern, RSort, RTerm};
use crate::monad::base::{ReduceDefs, TCErr, Tc, TCM};
use crate::monad::builtin::get_builtin;
use crate::syntax_internal::{Blocked, Elim, QNameId, Term, TermId, Tier};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common::{
    self, ArgInfo, Hiding, MetaId, Modality, Origin, Overlappable, Quantity, Relevance,
};
use agda_syntax::literal::Literal;

/// An `UnquoteError`, reported as a refusal; see the module header.
pub(crate) fn unquote_error(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// `reduceQuotedTerm`.
pub fn reduce_quoted(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    let r = tc.scoped(
        |e| {
            std::rc::Rc::make_mut(&mut e.cold).reduce_defs = ReduceDefs::Everything;
        },
        |tc| crate::reduce::whnf(tc, t),
    )?;
    match r {
        // `ifBlocked t (\ m _ -> do s <- gets snd; throwError $ BlockedOnMeta s m)`.
        // The blocker goes out through `TCState::unquote_blocked`, and the
        // error is the refusal it is everywhere except to `unquote_tactic`
        // and `unquoteDecl`, which turn it into upstream's outcome.
        Blocked::Blocked(b, _) => {
            tc.st.unquote_blocked = Some(b);
            Err(TCErr::NotImplemented(UNQUOTE_BLOCKED))
        }
        Blocked::NotBlocked(_, v) => Ok(v),
    }
}

/// The refusal `reduce_quoted` raises for upstream's `BlockedOnMeta`.
pub(crate) const UNQUOTE_BLOCKED: &str =
    "a TC computation blocked on an unsolved meta (upstream postpones the tactic \
     as an UnquoteTactic constraint)";

/// `throwError err` in `UnquoteM`: an `UnquoteError` of the `ExceptT` layer.
///
/// `tcCatchError` catches at the TCM level, underneath that layer
/// (`Unquote.hs:684-687`, "Don't catch Unquote errors!"), so such an error
/// passes every `catchTC` and reaches `runUnquoteM`'s caller, which raises
/// `typeError $ UnquoteFailed err` (`Rules/Term.hs:1707`, `Rules/Decl.hs`
/// `unquoteTop`).  Here the error waits in `TCState::unquote_failed` and
/// travels as a refusal, which nothing catches; [`at_run_boundary`] is the
/// caller's half.
pub(crate) fn throw(tc: &mut Tc<'_>, err: crate::monad::base::UnquoteError) -> TCErr {
    tc.st.unquote_failed = Some(err);
    TCErr::NotImplemented(UNQUOTE_FAILED)
}

/// What [`throw`] travels as.  Seen at the top level only if an
/// `UnquoteError` was thrown outside any unquote run.
pub(crate) const UNQUOTE_FAILED: &str =
    "an UnquoteError thrown outside an unquote run (reflection::unquote::throw)";

/// `Left err -> typeError $ UnquoteFailed err`, at the end of an unquote run.
/// From here on it is a `TypeError` like any other: an enclosing run's
/// `catchTC` catches it, as upstream's does.
pub(crate) fn at_run_boundary<T>(tc: &mut Tc<'_>, r: TCM<T>) -> TCM<T> {
    match r {
        Err(TCErr::NotImplemented(msg)) if msg == UNQUOTE_FAILED => {
            match tc.st.unquote_failed.take() {
                Some(err) => crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::UnquoteFailed(err),
                ),
                None => Err(TCErr::NotImplemented(msg)),
            }
        }
        r => r,
    }
}

/// The constructor name a builtin is bound to, if it is a constructor.
fn builtin_con(tc: &Tc<'_>, b: agda_syntax::builtin::BuiltinId) -> Option<QNameId> {
    let t = get_builtin(tc.st, b)?;
    match tc.st.terms.term(t) {
        Term::Con(c, _, _) => Some(tc.st.terms.con_head(c).name),
        _ => None,
    }
}

/// ``c `isCon` getBuiltin' b``.
pub(crate) fn is_con(tc: &Tc<'_>, c: QNameId, b: agda_syntax::builtin::BuiltinId) -> bool {
    builtin_con(tc, b) == Some(c)
}

/// ``f `isDef` getBuiltin' b``: the head of the builtin's term, under any
/// lambdas `checkExpr` inserted when the pragma bound it.
pub(crate) fn is_def(tc: &Tc<'_>, f: QNameId, b: agda_syntax::builtin::BuiltinId) -> bool {
    let Some(mut t) = get_builtin(tc.st, b) else {
        return false;
    };
    loop {
        match tc.st.terms.term(t) {
            Term::Def(g, _) => return g == f,
            Term::Lam(_, abs) => t = abs.body,
            _ => return false,
        }
    }
}

/// The constructor head and its `Apply` arguments, if the reduced term is a
/// constructor application with no other eliminations (`allApplyElims`).
fn con_args(tc: &Tc<'_>, t: TermId) -> Option<(QNameId, Vec<TermId>)> {
    let Term::Con(c, _, _) = tc.st.terms.term(t) else {
        return None;
    };
    let mut out = Vec::new();
    for e in tc.st.terms.spine(t) {
        match *e {
            Elim::Apply(_, a) => out.push(a),
            Elim::IApply(_, _, r) => out.push(r),
            Elim::Proj(..) => return None,
        }
    }
    Some((tc.st.terms.con_head(c).name, out))
}

/// The decoder state threaded through: only the depth budget.
#[derive(Clone, Copy)]
pub(crate) struct D(pub u32);

impl D {
    fn next(self, tc: &Tc<'_>) -> TCM<D> {
        super::depth_check(tc, self.0, "unquote")?;
        Ok(D(self.0 + 1))
    }
}

pub(crate) fn un_bool(tc: &mut Tc<'_>, t: TermId) -> TCM<bool> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.is_empty() && is_con(tc, c, B::BuiltinTrue) => Ok(true),
        Some((c, a)) if a.is_empty() && is_con(tc, c, B::BuiltinFalse) => Ok(false),
        _ => Err(unquote_error("unquote: a boolean that is not canonical")),
    }
}

/// `Unquote Integer`, at the sizes this port can index with.
pub(crate) fn un_nat(tc: &mut Tc<'_>, t: TermId) -> TCM<u64> {
    let t = reduce_quoted(tc, t)?;
    match tc.st.terms.view(t) {
        Term::Lit(l) => match &*tc.st.terms.literal(l) {
            Literal::LitNat(n) => u64::try_from(n.clone())
                .map_err(|_| unquote_error("unquote: a natural number too large to use")),
            _ => Err(unquote_error("unquote: an integer that is not canonical")),
        },
        _ => Err(unquote_error("unquote: an integer that is not canonical")),
    }
}

fn un_lit_of(tc: &mut Tc<'_>, t: TermId) -> TCM<Literal> {
    let t = reduce_quoted(tc, t)?;
    match tc.st.terms.view(t) {
        Term::Lit(l) => Ok(tc.st.terms.literal(l).into_owned()),
        _ => Err(unquote_error("unquote: a literal that is not canonical")),
    }
}

pub(crate) fn un_string(tc: &mut Tc<'_>, t: TermId) -> TCM<String> {
    match un_lit_of(tc, t)? {
        Literal::LitString(s) => Ok(s.to_string()),
        _ => Err(unquote_error("unquote: a string that is not canonical")),
    }
}

/// `Unquote QName`.  The name keeps the spelling of the occurrence the
/// literal was made from ([`crate::syntax_internal::Terms::lit_qname`]).
pub(crate) fn un_qname(tc: &mut Tc<'_>, t: TermId) -> TCM<QNameId> {
    let t = reduce_quoted(tc, t)?;
    match tc.st.terms.view(t) {
        Term::Lit(l) => match tc.st.terms.lit_qname_id(l) {
            Some(q) => Ok(q),
            None => Err(unquote_error("unquote: a name that is not canonical")),
        },
        _ => Err(unquote_error("unquote: a literal that is not canonical")),
    }
}

/// `Unquote MetaId`:
///
/// ```haskell
/// Lit (LitMeta m x) -> x <$ do
///   -- We cannot unquote a meta from a different file.
///   unlessM ((Just m ==) <$> currentTopLevelModule) do
///     throwError $ StaleMeta m x
/// ```
///
/// A `LitMeta` is never serialised by this port, but a cone is checked in
/// one state, so one quoted in an imported module reaches this one through
/// that module's definitions.  Metas are numbered in checking order, so the
/// meta was made in the current top-level module exactly when its slot is at
/// or past `top_level_meta_start`.
pub(crate) fn un_meta(tc: &mut Tc<'_>, t: TermId) -> TCM<MetaId> {
    match un_lit_of(tc, t)? {
        Literal::LitMeta(m) => {
            let x = m.meta;
            if (x.id as usize) < tc.st.top_level_meta_start {
                // `throwError $ StaleMeta m x` (`Unquote.hs:461`): not for
                // `catchTC`.
                return Err(throw(tc, crate::monad::base::UnquoteError::StaleMeta(x)));
            }
            Ok(x)
        }
        _ => Err(unquote_error("unquote: a meta that is not canonical")),
    }
}

/// `Unquote Blocker` (`Unquote.hs:442`):
///
/// ```haskell
/// Con c _ es | Just [x] <- allApplyElims es ->
///   choice
///     [ (c `isCon` getBuiltin' builtinAgdaBlockerAny, UnblockOnAny . Set.fromList <$> unquoteN x)
///     , (c `isCon` getBuiltin' builtinAgdaBlockerAll, UnblockOnAll . Set.fromList <$> unquoteN x)
///     , (c `isCon` getBuiltin' builtinAgdaBlockerMeta, UnblockOnMeta <$> unquoteN x)]
///     __IMPOSSIBLE__
/// _ -> throwError $ NonCanonical "blocker" t
/// ```
///
/// A `Blocker` is a tree of user-sized depth, so it is decoded with an
/// explicit stack of frames (bounded by the depth budget).  The smart
/// constructors `Blocker::any`/`all` only flatten and dedup, which leaves the
/// set's meaning unchanged.
pub(crate) fn un_blocker(tc: &mut Tc<'_>, t: TermId) -> TCM<crate::syntax_internal::Blocker> {
    use crate::syntax_internal::Blocker;
    // A frame: `true` for `blockerAny`, the blockers decoded so far, and the
    // rest of its list argument.
    struct Frame {
        any: bool,
        done: Vec<Blocker>,
        rest: TermId,
    }
    let not_canonical = || unquote_error("unquote: a blocker that is not canonical");
    let mut stack: Vec<Frame> = Vec::new();
    let mut todo: Option<TermId> = Some(t);
    loop {
        // Decode `todo`, yielding a finished blocker or pushing a frame.
        let mut result: Option<Blocker> = None;
        if let Some(t) = todo.take() {
            let r = reduce_quoted(tc, t)?;
            let (c, a) = con_args(tc, r).ok_or_else(not_canonical)?;
            if a.len() != 1 {
                return Err(not_canonical());
            }
            if is_con(tc, c, B::BuiltinAgdaBlockerMeta) {
                result = Some(Blocker::UnblockOnMeta(un_meta(tc, a[0])?));
            } else {
                let any = if is_con(tc, c, B::BuiltinAgdaBlockerAny) {
                    true
                } else if is_con(tc, c, B::BuiltinAgdaBlockerAll) {
                    false
                } else {
                    return Err(not_canonical());
                };
                super::depth_check(tc, stack.len() as u32, "unquote blocker")?;
                stack.push(Frame { any, done: Vec::new(), rest: a[0] });
            }
        }
        // Pop every frame whose list is exhausted, until there is another
        // element to decode.
        loop {
            if let Some(b) = result.take() {
                match stack.last_mut() {
                    Some(f) => f.done.push(b),
                    None => return Ok(b),
                }
            }
            let top = stack.last_mut().ok_or_else(not_canonical)?;
            let l = reduce_quoted(tc, top.rest)?;
            match con_args(tc, l) {
                Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinCons) => {
                    top.rest = a[1];
                    todo = Some(a[0]);
                    break;
                }
                Some((c, a)) if a.is_empty() && is_con(tc, c, B::BuiltinNil) => {
                    let f = stack.pop().expect("non-empty");
                    result = Some(if f.any { Blocker::any(f.done) } else { Blocker::all(f.done) });
                }
                _ => return Err(unquote_error("unquote: a list that is not canonical")),
            }
        }
    }
}

pub(crate) fn un_hiding(tc: &mut Tc<'_>, t: TermId) -> TCM<Hiding> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.is_empty() => {
            if is_con(tc, c, B::BuiltinHidden) {
                Ok(Hiding::Hidden)
            } else if is_con(tc, c, B::BuiltinInstance) {
                Ok(Hiding::Instance(Overlappable::NoOverlap))
            } else if is_con(tc, c, B::BuiltinVisible) {
                Ok(Hiding::NotHidden)
            } else {
                crate::monad::base::impossible()
            }
        }
        _ => Err(unquote_error("unquote: a visibility that is not canonical")),
    }
}

fn un_relevance(tc: &mut Tc<'_>, t: TermId) -> TCM<Relevance> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.is_empty() => {
            if is_con(tc, c, B::BuiltinRelevant) {
                Ok(common::relevant())
            } else if is_con(tc, c, B::BuiltinIrrelevant) {
                Ok(common::irrelevant())
            } else {
                crate::monad::base::impossible()
            }
        }
        _ => Err(unquote_error("unquote: a relevance that is not canonical")),
    }
}

pub(crate) fn un_quantity(tc: &mut Tc<'_>, t: TermId) -> TCM<Quantity> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.is_empty() => {
            if is_con(tc, c, B::BuiltinQuantityOmega) {
                Ok(Quantity::Quantityω(common::QωOrigin::QωInferred))
            } else if is_con(tc, c, B::BuiltinQuantity0) {
                Ok(Quantity::Quantity0(common::Q0Origin::Q0Inferred))
            } else {
                crate::monad::base::impossible()
            }
        }
        _ => Err(unquote_error("unquote: a quantity that is not canonical")),
    }
}

/// `Unquote Modality`: relevance and quantity; cohesion and polarity default.
fn un_modality(tc: &mut Tc<'_>, t: TermId) -> TCM<Modality> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinModalityConstructor) => {
            let mut m = common::default_modality();
            m.relevance = un_relevance(tc, a[0])?;
            m.quantity = un_quantity(tc, a[1])?;
            Ok(m)
        }
        _ => Err(unquote_error("unquote: a modality that is not canonical")),
    }
}

/// `Unquote ArgInfo`: origin `Reflected`.
pub(crate) fn un_arg_info(tc: &mut Tc<'_>, t: TermId) -> TCM<ArgInfo> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinArgArgInfo) => {
            let mut i = common::default_arg_info();
            i.hiding = un_hiding(tc, a[0])?;
            i.modality = un_modality(tc, a[1])?;
            i.origin = Origin::Reflected;
            Ok(i)
        }
        _ => Err(unquote_error("unquote: an arg info that is not canonical")),
    }
}

/// `Unquote (Arg a)`.
pub(crate) fn un_arg<T>(
    tc: &mut Tc<'_>,
    t: TermId,
    d: D,
    f: impl FnOnce(&mut Tc<'_>, TermId, D) -> TCM<T>,
) -> TCM<RArg<T>> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinArgArg) => {
            let info = un_arg_info(tc, a[0])?;
            let x = f(tc, a[1], d.next(tc)?)?;
            Ok(RArg { info, x })
        }
        _ => Err(unquote_error("unquote: an arg that is not canonical")),
    }
}

/// `Unquote [a]`, iteratively along the spine of the list.
pub(crate) fn un_list<T>(
    tc: &mut Tc<'_>,
    t: TermId,
    d: D,
    mut f: impl FnMut(&mut Tc<'_>, TermId, D) -> TCM<T>,
) -> TCM<Vec<T>> {
    let mut out = Vec::new();
    let mut cur = t;
    loop {
        let r = reduce_quoted(tc, cur)?;
        match con_args(tc, r) {
            Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinCons) => {
                out.push(f(tc, a[0], d.next(tc)?)?);
                cur = a[1];
            }
            Some((c, a)) if a.is_empty() && is_con(tc, c, B::BuiltinNil) => return Ok(out),
            _ => return Err(unquote_error("unquote: a list that is not canonical")),
        }
    }
}

/// `Unquote (a, b)`, through `SIGMA`'s constructor.
pub(crate) fn un_pair(tc: &mut Tc<'_>, t: TermId) -> TCM<(TermId, TermId)> {
    let t = reduce_quoted(tc, t)?;
    let kit = crate::primitive::build::get_sigma_kit(tc)?
        .ok_or_else(|| unquote_error("unquote: a pair with no SIGMA bound"))?;
    let sigma_con = tc.st.terms.con_head(kit.con).name;
    match con_args(tc, t) {
        Some((c, a)) if a.len() == 2 && c == sigma_con => Ok((a[0], a[1])),
        _ => Err(unquote_error("unquote: a pair that is not canonical")),
    }
}

/// `Unquote (R.Abs a)`, with `hint`: an empty name becomes `"_"`.
fn un_abs<T>(
    tc: &mut Tc<'_>,
    t: TermId,
    d: D,
    f: impl FnOnce(&mut Tc<'_>, TermId, D) -> TCM<T>,
) -> TCM<RAbs<T>> {
    let t = reduce_quoted(tc, t)?;
    match con_args(tc, t) {
        Some((c, a)) if a.len() == 2 && is_con(tc, c, B::BuiltinAbsAbs) => {
            let mut name = un_string(tc, a[0])?;
            if name.is_empty() {
                name = "_".to_owned();
            }
            let body = f(tc, a[1], d.next(tc)?)?;
            Ok(RAbs { name, body })
        }
        _ => Err(unquote_error("unquote: an abstraction that is not canonical")),
    }
}

/// `Unquote Literal`.
pub(crate) fn un_literal(tc: &mut Tc<'_>, t: TermId) -> TCM<Literal> {
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: a literal that is not canonical"));
    };
    if a.len() != 1 {
        return crate::monad::base::impossible();
    }
    let l = un_lit_of(tc, a[0])?;
    // The decoded payload must be of the constructor's variant: upstream's
    // `unquoteN x :: UnquoteM Integer` and friends each insist on their own.
    let ok = if is_con(tc, c, B::BuiltinAgdaLitNat) {
        matches!(l, Literal::LitNat(_))
    } else if is_con(tc, c, B::BuiltinAgdaLitFloat) {
        matches!(l, Literal::LitFloat(_))
    } else if is_con(tc, c, B::BuiltinAgdaLitChar) {
        matches!(l, Literal::LitChar(_))
    } else if is_con(tc, c, B::BuiltinAgdaLitString) {
        matches!(l, Literal::LitString(_))
    } else if is_con(tc, c, B::BuiltinAgdaLitQName) {
        matches!(l, Literal::LitQName(_))
    } else if is_con(tc, c, B::BuiltinAgdaLitMeta) {
        matches!(l, Literal::LitMeta(_))
    } else {
        // `word64` is not among upstream's alternatives: `choice … __IMPOSSIBLE__`.
        return Err(unquote_error("unquote: a word64 literal (no Unquote alternative upstream)"));
    };
    if !ok {
        return Err(unquote_error("unquote: a literal whose payload is not canonical"));
    }
    Ok(l)
}

/// `Unquote R.Sort`.
fn un_sort(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<RSort> {
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: a sort that is not canonical"));
    };
    match a.as_slice() {
        [] if is_con(tc, c, B::BuiltinAgdaSortUnsupported) => Ok(RSort::UnknownS),
        [u] => {
            let u = *u;
            if is_con(tc, c, B::BuiltinAgdaSortSet) {
                Ok(RSort::SetS(un_term(tc, u, d.next(tc)?)?))
            } else if is_con(tc, c, B::BuiltinAgdaSortLit) {
                Ok(RSort::LitS(un_nat(tc, u)?))
            } else if is_con(tc, c, B::BuiltinAgdaSortProp) {
                Ok(RSort::PropS(un_term(tc, u, d.next(tc)?)?))
            } else if is_con(tc, c, B::BuiltinAgdaSortPropLit) {
                Ok(RSort::PropLitS(un_nat(tc, u)?))
            } else if is_con(tc, c, B::BuiltinAgdaSortInf) {
                Ok(RSort::InfS(un_nat(tc, u)?))
            } else {
                crate::monad::base::impossible()
            }
        }
        _ => crate::monad::base::impossible(),
    }
}

/// `ensureDef` / `ensureCon`: `getConstInfo'`, with a name not yet in the
/// signature treated as `defaultAxiom` (for a recursive `unquoteDecl`).
fn is_constructor(tc: &Tc<'_>, x: QNameId) -> bool {
    matches!(
        // `getConstInfo' x`: mode-sensitive; `Left _` is `defaultAxiom`.
        crate::opacity::visible_defn(tc.st, &tc.env, x),
        Some(crate::monad::state::Defn::Constructor(_))
    )
}

fn un_elims(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<RElims> {
    un_list(tc, t, d, |tc, x, d| un_arg(tc, x, d, un_term))
}

/// The binder name [`pick_name`] gives when the domain's head was respelled
/// somewhere, so that upstream's choice (a letter of the occurrence's
/// spelling) is not known here.  Never handed to a program: see
/// [`refuse_unknown_picked_name`].
pub(crate) const PICKED_NAME_UNKNOWN: &str = "pickName-of-a-renamed-name";

/// [`PICKED_NAME_UNKNOWN`] as a binder name, interned once: comparing against
/// it is a word comparison (the clause check in `lhs::final_checks` runs for
/// every clause).
pub(crate) fn picked_name_unknown_symbol() -> agda_utils::Symbol {
    static SYM: std::sync::OnceLock<agda_utils::Symbol> = std::sync::OnceLock::new();
    *SYM.get_or_init(|| agda_utils::intern(PICKED_NAME_UNKNOWN))
}

/// Refuse to let a program read `s` if it shows [`PICKED_NAME_UNKNOWN`]:
/// agda has a different string there.  `s` is a binder name about to be
/// quoted, or a rendering that prints binder names.
pub(crate) fn refuse_unknown_picked_name(s: &str) -> TCM<()> {
    if s.contains(PICKED_NAME_UNKNOWN) {
        return Err(TCErr::NotImplemented(
            "reading back a binder name pickName chose from a name some occurrence of which \
             was renamed (Unquote.hs:201-216 reads the occurrence's nameConcrete, \
             Scope/Monad.hs:397-399; this port keeps one spelling per name)",
        ));
    }
    Ok(())
}

/// `pickName`: the binder name a reflected `pi` with an `"_"` binder gets.
fn pick_name(tc: &Tc<'_>, a: &RTerm) -> TCM<String> {
    Ok(match a {
        RTerm::Pi(..) => "f".to_owned(),
        RTerm::Sort(_) => "A".to_owned(),
        RTerm::Def(d, _) => {
            // `prettyShow (qnameName d)` prints `nameConcrete` of this
            // occurrence of `d`, which an import's `renaming` changes
            // (Succeed/Issue5048: `Nat to Hombre` gives "h").  The handle
            // carries the occurrence's spelling ([`QNameId`]), from the
            // scope checker's `updateConcreteName` through `Def`, `Proj` and
            // `LitQName` to here.
            //
            // Where this run cannot know it, the binder gets a reserved name,
            // [`PICKED_NAME_UNKNOWN`], and the refusal happens where a
            // program reads a binder name back (`QuotingKit::quote_binder_name`,
            // `formatErrorParts`), where it would name a non-visible binder
            // (below) and where it would name a clause's context variable
            // (`lhs::final_checks`).  That is an occurrence read from an
            // interface image that also held another spelling of the name:
            // agda 2.9.0 answers "n" for a type written `N₁.Hombre → Nat`
            // in an IMPORTED module (cold and from the .agdai), "h" in the
            // module itself, because its serialiser keeps the spelling it
            // met first for a `NameId` (`graph::SpelledTable`).
            // `scripts/pickname-oracle.sh` pins both directions.
            let Some(c) = tc.st.terms.qnames().occurrence_spelling(*d) else {
                return Ok(PICKED_NAME_UNKNOWN.to_owned());
            };
            let s = c.to_string();
            let mut cs = s.chars();
            if let Some(c) = cs.next() {
                let cu = u32::from(c);
                let lc = agda_syntax::unicode::data_char::to_lower(cu);
                // `reallyToLower c | toUpper lc /= lc = Just lc`.
                let really = agda_syntax::unicode::data_char::to_upper(lc) != lc;
                let rest_nonempty = cs.next().is_some();
                // `isUpper c` is consulted only for a one-character name.
                // `Data.Char.isUpper` is a general-category test this port has
                // no table for, so outside ASCII that case is refused.
                let is_upper = if rest_nonempty || !really {
                    false
                } else if c.is_ascii() {
                    c.is_ascii_uppercase()
                } else {
                    return Err(TCErr::NotImplemented(
                        "pickName on a one-character non-ASCII name (Data.Char.isUpper)",
                    ));
                };
                if really && (rest_nonempty || is_upper) {
                    if let Some(ch) = char::from_u32(lc) {
                        return Ok(ch.to_string());
                    }
                }
            }
            "_".to_owned()
        }
        _ => "_".to_owned(),
    })
}

/// `Unquote R.Term`.
pub(crate) fn un_term(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<RTerm> {
    let d = d.next(tc)?;
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        // `_ -> throwError $ NonCanonical "term" t` (`Unquote.hs:551`).
        return Err(throw(tc, crate::monad::base::UnquoteError::NonCanonical));
    };
    match a.as_slice() {
        [] if is_con(tc, c, B::BuiltinAgdaTermUnsupported) => Ok(RTerm::Unknown),
        [x] => {
            let x = *x;
            if is_con(tc, c, B::BuiltinAgdaTermSort) {
                Ok(RTerm::Sort(Box::new(un_sort(tc, x, d)?)))
            } else if is_con(tc, c, B::BuiltinAgdaTermLit) {
                Ok(RTerm::Lit(un_literal(tc, x)?))
            } else {
                crate::monad::base::impossible()
            }
        }
        [x, y] => {
            let (x, y) = (*x, *y);
            if is_con(tc, c, B::BuiltinAgdaTermVar) {
                let i = un_nat(tc, x)?;
                let i = u32::try_from(i)
                    .map_err(|_| unquote_error("unquote: a de Bruijn index too large to use"))?;
                Ok(RTerm::Var(i, un_elims(tc, y, d)?))
            } else if is_con(tc, c, B::BuiltinAgdaTermCon) {
                let q = un_qname(tc, x)?;
                // `ensureCon`.
                if !is_constructor(tc, q) {
                    // `throwError $ DefInsteadOfCon x …` (`Unquote.hs:197`).
                    return Err(throw(tc, crate::monad::base::UnquoteError::DefInsteadOfCon));
                }
                Ok(RTerm::Con(q, un_elims(tc, y, d)?))
            } else if is_con(tc, c, B::BuiltinAgdaTermDef) {
                let q = un_qname(tc, x)?;
                // `ensureDef`.
                if is_constructor(tc, q) {
                    // `throwError $ ConInsteadOfDef x …` (`Unquote.hs:186`).
                    return Err(throw(tc, crate::monad::base::UnquoteError::ConInsteadOfDef));
                }
                Ok(RTerm::Def(q, un_elims(tc, y, d)?))
            } else if is_con(tc, c, B::BuiltinAgdaTermMeta) {
                let m = un_meta(tc, x)?;
                Ok(RTerm::Meta(m, un_elims(tc, y, d)?))
            } else if is_con(tc, c, B::BuiltinAgdaTermLam) {
                let h = un_hiding(tc, x)?;
                let b = un_abs(tc, y, d, un_term)?;
                Ok(RTerm::Lam(h, Box::new(b)))
            } else if is_con(tc, c, B::BuiltinAgdaTermPi) {
                let dom = un_arg(tc, x, d, un_term)?;
                let mut b = un_abs(tc, y, d, un_term)?;
                // `mkPi a (R.Abs "_" b) = R.Pi a (R.Abs (pickName (unDom a)) b)`.
                if b.name == "_" {
                    b.name = pick_name(tc, &dom.x)?;
                    // A hidden or instance binder's name is what a named
                    // argument `{h = e}` is matched against
                    // (`insertImplicit'`, `Implicit.hs:229`), so the reserved
                    // name there would bind `{h = e}` to a later `h` where
                    // agda binds this one (pickname-oracle RejNamedPicked).
                    if b.name == PICKED_NAME_UNKNOWN && !common::visible(&dom.info.hiding) {
                        return Err(TCErr::NotImplemented(
                            "a hidden or instance binder named by pickName from a name some \
                             occurrence of which was renamed (Unquote.hs:201-216; a named \
                             argument would be matched against the name)",
                        ));
                    }
                }
                Ok(RTerm::Pi(Box::new(dom), Box::new(b)))
            } else if is_con(tc, c, B::BuiltinAgdaTermExtLam) {
                let cs = un_list(tc, x, d, un_clause)?;
                if cs.is_empty() {
                    // `[] -> throwError $ PatLamWithoutClauses t` (`Unquote.hs:535`).
                    return Err(throw(
                        tc,
                        crate::monad::base::UnquoteError::PatLamWithoutClauses,
                    ));
                }
                Ok(RTerm::ExtLam(cs, un_elims(tc, y, d)?))
            } else {
                crate::monad::base::impossible()
            }
        }
        _ => crate::monad::base::impossible(),
    }
}

/// `Unquote R.Pattern`.
pub(crate) fn un_pattern(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<RPattern> {
    let d = d.next(tc)?;
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: a pattern that is not canonical"));
    };
    let idx = |tc: &mut Tc<'_>, x| -> TCM<u32> {
        let i = un_nat(tc, x)?;
        u32::try_from(i).map_err(|_| unquote_error("unquote: a pattern index too large to use"))
    };
    match a.as_slice() {
        [x] => {
            let x = *x;
            if is_con(tc, c, B::BuiltinAgdaPatVar) {
                Ok(RPattern::VarP(idx(tc, x)?))
            } else if is_con(tc, c, B::BuiltinAgdaPatAbsurd) {
                Ok(RPattern::AbsurdP(idx(tc, x)?))
            } else if is_con(tc, c, B::BuiltinAgdaPatDot) {
                Ok(RPattern::DotP(un_term(tc, x, d)?))
            } else if is_con(tc, c, B::BuiltinAgdaPatProj) {
                Ok(RPattern::ProjP(un_qname(tc, x)?))
            } else if is_con(tc, c, B::BuiltinAgdaPatLit) {
                Ok(RPattern::LitP(un_literal(tc, x)?))
            } else {
                crate::monad::base::impossible()
            }
        }
        [x, y] if is_con(tc, c, B::BuiltinAgdaPatCon) => {
            let q = un_qname(tc, *x)?;
            let ps = un_list(tc, *y, d, |tc, p, d| un_arg(tc, p, d, un_pattern))?;
            Ok(RPattern::ConP(q, ps))
        }
        _ => crate::monad::base::impossible(),
    }
}

/// A telescope entry `(Text, Arg Type)`.
fn un_tel_entry(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<(String, RArg<RTerm>)> {
    let (s, a) = un_pair(tc, t)?;
    let s = un_string(tc, s)?;
    let a = un_arg(tc, a, d, un_term)?;
    Ok((s, a))
}

/// `Unquote R.Clause`.
pub(crate) fn un_clause(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<RClause> {
    let d = d.next(tc)?;
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: a clause that is not canonical"));
    };
    match a.as_slice() {
        [x, y] if is_con(tc, c, B::BuiltinAgdaClauseAbsurd) => {
            let tel = un_list(tc, *x, d, un_tel_entry)?;
            let ps = un_list(tc, *y, d, |tc, p, d| un_arg(tc, p, d, un_pattern))?;
            Ok(RClause::AbsurdClause(tel, ps))
        }
        [x, y, z] if is_con(tc, c, B::BuiltinAgdaClauseClause) => {
            let tel = un_list(tc, *x, d, un_tel_entry)?;
            let ps = un_list(tc, *y, d, |tc, p, d| un_arg(tc, p, d, un_pattern))?;
            let body = un_term(tc, *z, d)?;
            Ok(RClause::Clause(tel, ps, body))
        }
        _ => crate::monad::base::impossible(),
    }
}

/// An `ErrorPart`, decoded only as far as this port renders it: the text of a
/// `strErr`, and `None` for the three parts that need `prettyTCM`.
pub(crate) fn un_error_part(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<Option<String>> {
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: an error part that is not canonical"));
    };
    if a.len() != 1 {
        return crate::monad::base::impossible();
    }
    if is_con(tc, c, B::BuiltinAgdaErrorPartString) {
        Ok(Some(un_string(tc, a[0])?))
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartTerm) {
        let _ = un_term(tc, a[0], d)?;
        Ok(None)
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartPatt) {
        let _ = un_pattern(tc, a[0], d)?;
        Ok(None)
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartName) {
        let _ = un_qname(tc, a[0])?;
        Ok(None)
    } else {
        crate::monad::base::impossible()
    }
}

/// `data ErrorPart = StrPart String | TermPart A.Expr | PattPart A.Pattern |
/// NamePart QName` (`Unquote.hs:318`), before the term and pattern go through
/// `toAbstractWithoutImplicit`.
pub(crate) enum ErrorPart {
    Str(String),
    Term(RTerm),
    Patt,
    Name(QNameId),
}

/// `instance Unquote ErrorPart` (`Unquote.hs:346-356`).
pub(crate) fn un_error_part_full(tc: &mut Tc<'_>, t: TermId, d: D) -> TCM<ErrorPart> {
    let t = reduce_quoted(tc, t)?;
    let Some((c, a)) = con_args(tc, t) else {
        return Err(unquote_error("unquote: an error part that is not canonical"));
    };
    if a.len() != 1 {
        return crate::monad::base::impossible();
    }
    if is_con(tc, c, B::BuiltinAgdaErrorPartString) {
        Ok(ErrorPart::Str(un_string(tc, a[0])?))
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartTerm) {
        Ok(ErrorPart::Term(un_term(tc, a[0], d)?))
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartPatt) {
        let _ = un_pattern(tc, a[0], d)?;
        Ok(ErrorPart::Patt)
    } else if is_con(tc, c, B::BuiltinAgdaErrorPartName) {
        Ok(ErrorPart::Name(un_qname(tc, a[0])?))
    } else {
        crate::monad::base::impossible()
    }
}

/// The argument of an `Apply` elimination, `unElim` upstream.
pub(crate) fn elim_arg(e: Elim) -> TCM<TermId> {
    match e {
        Elim::Apply(_, a) => Ok(a),
        Elim::IApply(_, _, r) => Ok(r),
        Elim::Proj(..) => crate::monad::base::impossible(),
    }
}

/// `t `apply` [defaultArg u]`.
pub(crate) fn apply1(tc: &mut Tc<'_>, f: TermId, u: TermId) -> TermId {
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &[Elim::Apply(info, u)])
}
