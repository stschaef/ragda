//! Macro and `unquote` application: the `A.Macro` and `A.Unquote` subcases
//! of `checkApplication` (`TypeChecking/Rules/Application.hs:175`).

use super::eval::unquote_m;
use crate::monad::base::{Comparison, TCErr, Tc, TCM};
use crate::monad::builtin::get_builtin_;
use crate::syntax_internal::{Term, TermId, Type};
use agda_syntax::abstract_syntax::{self as a, expr};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common::{self, NamedArg};

/// `ImplicitInsertion`.
enum Insertion {
    /// `ImpInsert ds`: this many implicits precede the argument.
    Insert(usize),
    /// `BadImplicits` or `NoSuchName`.
    Bad,
}

/// `insertImplicit'` (`TypeChecking/Implicit.hs:229`) over `(hiding, label)`
/// pairs, the label being `bareNameWithDefault "_" dom`.
fn insert_implicit(a: &NamedArg<a::Expr>, ts: &[(common::Hiding, agda_utils::Symbol)]) -> Insertion {
    if ts.is_empty() {
        return Insertion::Bad;
    }
    // `visible a = ImpInsert $! takeWhile' notVisible ts`.
    if common::visible(&a.info.hiding) {
        return Insertion::Insert(ts.iter().take_while(|(h, _)| !common::visible(h)).count());
    }
    // `takeHiddenUntil p ts`: the prefix before `p` holds, `Nothing` if a
    // visible argument comes first or `p` never holds.
    let take_hidden_until = |p: &dyn Fn(&(common::Hiding, agda_utils::Symbol)) -> bool| match ts
        .iter()
        .position(|t| p(t) || common::visible(&t.0))
    {
        None => None,
        Some(k) if common::visible(&ts[k].0) => None,
        Some(k) => Some(k),
    };
    let r = match a.thing.name.as_ref() {
        Some(nm) => {
            let x = nm.thing.thing;
            take_hidden_until(&|t| t.1 == x && common::same_hiding(&a.info.hiding, &t.0))
        }
        None => take_hidden_until(&|t| common::same_hiding(&a.info.hiding, &t.0)),
    };
    r.map_or(Insertion::Bad, Insertion::Insert)
}

#[derive(Clone, Copy)]
enum Wrap {
    QuoteTerm,
    Quote,
    Keep,
}

/// `A.App (A.defaultAppInfo r) head . defaultNamedArg`.
fn wrap_in(r: agda_syntax::position::Range, head: a::Expr, e: a::Expr) -> a::Expr {
    a::Expr::App(Box::new(expr::App {
        info: agda_syntax::info::default_app_info(r),
        fun: head,
        arg: common::default_named_arg(e),
    }))
}

/// The `A.Macro x` subcase: wrap each argument whose domain is `Term` in
/// `quoteTerm` and each whose domain is `Name` in `quote`, and check
/// `unquote (x macroArgs) otherArgs`.
pub fn check_macro_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    x: &a::name::QName,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    // `TelV tel _ <- telView . defType =<< instantiateDef =<< getConstInfo x`.
    let Some((_, ty, _, _)) = crate::rules::term::const_info(tc, x)? else {
        return crate::rules::term::no_such_def(tc, x);
    };
    let t_term = get_builtin_(tc.st, B::BuiltinAgdaTerm)?;
    let t_name = get_builtin_(tc.st, B::BuiltinQName)?;
    let mut tel: Vec<(common::Hiding, agda_utils::Symbol, Wrap)> = Vec::new();
    let mut cxt = crate::syntax_internal::Tele::empty();
    let mut cur = ty;
    loop {
        let red = tc.add_context_tele(&cxt.clone(), |tc| crate::reduce::reduce(tc, cur.term))?;
        let Term::Pi(dom, cod) = tc.st.terms.view(red) else {
            break;
        };
        let dm = *tc.st.terms.dom(dom);
        let h = tc.st.terms.arg_info(dm.info).hiding;
        let label = crate::rules::application::dom_label(tc, dom, cod.name);
        // `unEl t == tTerm`: upstream's syntactic `Eq Term`, which ignores
        // the spelling of a renamed `Name`
        // (`conversion::same_term_upto_spelling`).
        let w = if crate::conversion::same_term_upto_spelling(tc, dm.value, t_term) {
            Wrap::QuoteTerm
        } else if crate::conversion::same_term_upto_spelling(tc, dm.value, t_name) {
            Wrap::Quote
        } else {
            Wrap::Keep
        };
        tel.push((h, label, w));
        cxt.extend(cod.name, dom);
        cur = crate::rules::term::body_of(tc, cod);
    }
    // `argTel = init $ telToList tel`: the last argument is the hole.
    if tel.pop().is_none() {
        return Err(TCErr::NotImplemented("a macro whose type has no hole argument"));
    }
    // `makeArgs argTel args`.
    let mut macro_args: Vec<NamedArg<a::Expr>> = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < args.len() && j < tel.len() {
        let arg = args[i];
        let ts: Vec<_> = tel[j..].iter().map(|(h, l, _)| (*h, *l)).collect();
        match insert_implicit(arg, &ts) {
            Insertion::Insert(0) => {
                let mut a2 = arg.clone();
                let head = match tel[j].2 {
                    Wrap::QuoteTerm => Some(a::Expr::QuoteTerm(Box::new(
                        agda_syntax::info::expr_no_range(),
                    ))),
                    Wrap::Quote => Some(a::Expr::Quote(Box::new(agda_syntax::info::expr_no_range()))),
                    Wrap::Keep => None,
                };
                if let Some(head) = head {
                    let e = std::mem::replace(
                        &mut a2.thing.thing,
                        a::Expr::Underscore(Box::default()),
                    );
                    // `A.defaultAppInfo (getRange a)`.
                    let r = agda_syntax::position::HasRange::range(arg);
                    a2.thing.thing = wrap_in(r, head, e);
                }
                macro_args.push(a2);
                i += 1;
                j += 1;
            }
            Insertion::Insert(k) => j += k,
            // `BadImplicits -> (arg : args, [])`: fail later in checkHeadApplication.
            Insertion::Bad => break,
        }
    }
    let other_args: Vec<NamedArg<a::Expr>> = args[i..].iter().map(|a| (*a).clone()).collect();
    let inner = a::Expr::def(x.clone()).app(macro_args);
    // `unq = A.App (A.defaultAppInfo $ fuseRange x args) (A.Unquote A.exprNoRange) . defaultNamedArg`.
    let r = agda_syntax::position::fuse_ranges(
        std::iter::once(agda_syntax::position::HasRange::range(x))
            .chain(args.iter().map(|a| agda_syntax::position::HasRange::range(*a))),
    );
    let unq = wrap_in(
        r,
        a::Expr::Unquote(Box::new(agda_syntax::info::expr_no_range())),
        inner,
    );
    let desugared = unq.app(other_args);
    crate::rules::term::check_expr_cmp(tc, cmp, &desugared, t)
}

/// The `A.Unquote` subcase, for a single argument:
///
/// ```haskell
/// (_, hole) <- newValueMeta RunMetaOccursCheck CmpLeq t
/// unquoteM (namedArg arg) hole t
/// return hole
/// ```
///
/// `unquote v a b` (more than one argument) is refused.
pub fn check_unquote_application(
    tc: &mut Tc<'_>,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    match args {
        [arg] => {
            // `unquote_tactic` parks the tactic while an instance candidate
            // is being considered (`ifM (useTC stConsideringInstance) …`).
            // `(_, hole) <- newValueMeta RunMetaOccursCheck CmpLeq t` (`Rules/Application.hs:216`):
            // eta-expanding, so a hole of singleton type is solved before the tactic runs.
            let (_, hole) = crate::meta_vars::new_value_meta_eta(tc, t)?;
            unquote_m(tc, &arg.thing.thing, hole, t)?;
            Ok(hole)
        }
        [] => Err(TCErr::NotImplemented("a naked unquote (NakedUnquote)")),
        [arg, rest @ ..] => check_unquote_application_tel(tc, arg, rest, t),
    }
}

/// The `arg : args` half of the `A.Unquote` subcase (`Rules/Application.hs:218`):
///
/// ```haskell
/// -- Example: unquote v a b : A
/// --  Create meta H : (x : X) (y : Y x) → Z x y for the hole
/// --  Check a : X, b : Y a
/// --  Run the tactic on H
/// --  Check H a b : A
/// tel    <- metaTel args                    -- (x : X) (y : Y x)
/// target <- addContext tel newTypeMeta_     -- Z x y
/// let holeType = telePi_ tel target         -- (x : X) (y : Y x) → Z x y
/// let hd       = namedArg arg
/// (Just vs, EmptyTel) <- first allApplyElims <$> checkArguments_ CmpLeq ExpandLast hd args tel
/// (_, hole) <- newValueMeta RunMetaOccursCheck CmpLeq holeType
/// unquoteM hd hole holeType
/// let rho = reverse (map' unArg vs) ++# IdS  -- [x := a, y := b]
/// coerce CmpEq (apply hole vs) (applySubst rho target) t -- H a b : A
/// ```
fn check_unquote_application_tel(
    tc: &mut Tc<'_>,
    arg: &NamedArg<a::Expr>,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    use crate::syntax_internal::{Elim, Tele, TeleEntry, Tier};
    // `metaTel args`: one fresh type meta per argument, each made in the
    // context of the ones before it (`addContext ("x", dom)`), with the
    // argument's `ArgInfo` (`domFromArg`).  Iterative: the context is
    // re-entered from the telescope built so far for each entry.
    let mut tel = Tele::empty();
    for a in args {
        let ty = tc.add_context_tele(&tel.clone(), crate::rules::term::new_type_meta)?;
        let dom = crate::rules::term::mk_dom(tc, &a.info, ty);
        tel.entries.push(TeleEntry {
            name: agda_utils::intern("x"),
            dom,
        });
    }
    // `target <- addContext tel newTypeMeta_`.
    let target = tc.add_context_tele(&tel.clone(), crate::rules::term::new_type_meta)?;
    // `holeType = telePi_ tel target`.
    let hole_type = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, target);
    let hd = &arg.thing.thing;
    // `checkArguments_ CmpLeq ExpandLast hd args tel`: `checkArgumentsE`
    // against `telePi tel __DUMMY_TYPE__` with no expected result type, under
    // `postponeInstanceConstraints`.  The dummy is `target` here: a meta is
    // not a `Pi`, so nothing trailing is inserted either way, and nothing
    // reads it.
    let st = crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        crate::rules::application::check_arguments_e(
            tc,
            crate::rules::ExpandHidden::ExpandLast,
            hd,
            args,
            hole_type,
            None,
        )
    })?;
    // `Left _ -> __IMPOSSIBLE__`: the type is a telescope of metas, never blocked.
    let Ok(st) = st else {
        return crate::monad::base::impossible();
    };
    // `noHeadConstraints cas`: a lock argument is `NotSupported`.
    if !st.locks.is_empty() {
        return Err(TCErr::NotImplemented(
            "unquote with a lock argument (noHeadConstraints' NotSupported)",
        ));
    }
    // `(Just vs, EmptyTel) <- first allApplyElims <$> …`: every argument
    // consumed one `Pi` of `tel`, so `vs` has `|tel|` entries.  The
    // irrefutable match fails otherwise; refused here.
    let mut vs: Vec<TermId> = Vec::with_capacity(st.elims.len());
    for e in &st.elims {
        match e {
            Elim::Apply(_, v) => vs.push(*v),
            _ => {
                return Err(TCErr::NotImplemented(
                    "unquote with arguments that are not all applications (allApplyElims)",
                ))
            }
        }
    }
    if vs.len() != tel.len() || matches!(tc.st.terms.view(st.fun_type.term), Term::Pi(..)) {
        return Err(TCErr::NotImplemented(
            "unquote whose arguments do not exactly fill the meta telescope",
        ));
    }
    // `(_, hole) <- newValueMeta RunMetaOccursCheck CmpLeq holeType`.
    let (_, hole) = crate::meta_vars::new_value_meta_eta(tc, hole_type)?;
    // `unquoteM hd hole holeType`.
    unquote_m(tc, hd, hole, hole_type)?;
    // `rho = reverse vs ++# IdS`.
    let rho = {
        let mut r = vs.clone();
        r.reverse();
        crate::substitute::parallel_s(&mut tc.st.terms, &r)
    };
    let target_vs = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, target);
    // `apply hole vs`, with the arguments' own `ArgInfo`.
    let hole_vs = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hole, &st.elims);
    // `coerce CmpEq (apply hole vs) (applySubst rho target) t`.
    crate::conversion::coerce(tc, Comparison::CmpEq, hole_vs, target_vs, t)
}
