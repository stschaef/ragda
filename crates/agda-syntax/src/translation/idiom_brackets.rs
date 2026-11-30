//! Mirrors `Agda.Syntax.IdiomBrackets`: the desugaring of idiom brackets.
//!
//! `⦇ f a b ⦈` becomes `pure f <*> a <*> b`, `⦇⦈` becomes `empty`, and
//! `⦇ e₁ | e₂ ⦈` becomes `⦇ e₁ ⦈ <|> ⦇ e₂ ⦈`.  As with
//! [`super::do_notation`], the result is *concrete* syntax naming `pure`,
//! `_<*>_`, `empty` and `_<|>_` as bare identifiers, which the ordinary
//! expression path then resolves in the brackets' own scope -- so whichever
//! instances of those names are in scope are the ones used, and this module
//! never picks one.
//!
//! Deviation: the folds are loops, not `foldl`/`foldr1` recursion; the
//! argument lists are user-sized.

use crate::common::{default_arg_info, default_named_arg};
use crate::concrete as c;
use crate::concrete::name::{QName as CQName, simple_binary_operator, simple_name};
use crate::position::Range;
use crate::scope::base::ResolvedName;
use crate::scope::monad::{ScopeError, ScopeM, ScopeResult};

fn qualified(module_: Option<&CQName>, n: crate::concrete::name::Name) -> CQName {
    match module_ {
        None => CQName::QName(n),
        Some(m) => m.clone().qualify(n),
    }
}

fn app(r: &Range, f: c::Expr, a: c::Expr) -> c::Expr {
    c::Expr::App(
        r.clone(),
        Box::new(c::App {
            fun: f,
            arg: default_named_arg(a),
        }),
    )
}

fn ident(q: &CQName) -> c::Expr {
    c::Expr::Ident(Box::new(q.clone()))
}

fn error(r: &Range, msg: impl Into<String>) -> ScopeError {
    ScopeError::IdiomBracketError(r.clone(), msg.into())
}

/// `parseIdiomBracketsSeq`.
///
/// ```haskell
/// parseIdiomBracketsSeq r mod es = do
///   let qEmpty = maybe QName qualify mod $ simpleName "empty"
///       qPlus  = maybe QName qualify mod $ simpleBinaryOperator "<|>"
///       ePlus a b = App r (App r (Ident qPlus) (defaultNamedArg a)) (defaultNamedArg b)
///   case es of
///     []       -> ensureInScope qEmpty >> return (Ident qEmpty)
///     [e]      -> parseIdiomBrackets r mod e
///     es@(_:_) -> do
///       ensureInScope qPlus
///       es' <- mapM (parseIdiomBrackets r mod) es
///       return $ foldr1 ePlus es'
/// ```
pub fn parse_idiom_brackets_seq(
    sm: &mut ScopeM<'_>,
    r: &Range,
    module_: Option<&CQName>,
    es: Vec<c::Expr>,
) -> ScopeResult<c::Expr> {
    let q_empty = qualified(module_, simple_name("empty"));
    let q_plus = qualified(module_, simple_binary_operator("<|>"));
    match es.len() {
        0 => {
            ensure_in_scope(sm, r, &q_empty)?;
            Ok(ident(&q_empty))
        }
        1 => parse_idiom_brackets(sm, r, module_, es.into_iter().next().expect("one")),
        _ => {
            ensure_in_scope(sm, r, &q_plus)?;
            let mut es2 = Vec::with_capacity(es.len());
            for e in es {
                es2.push(parse_idiom_brackets(sm, r, module_, e)?);
            }
            // `foldr1 ePlus`: right-nested.
            let mut acc = es2.pop().expect("at least two");
            while let Some(e) = es2.pop() {
                acc = app(r, app(r, ident(&q_plus), e), acc);
            }
            Ok(acc)
        }
    }
}

/// `parseIdiomBrackets`.
///
/// ```haskell
/// parseIdiomBrackets r mod e = do
///   let qPure = maybe QName qualify mod $ simpleName "pure"
///       qAp   = maybe QName qualify mod $ simpleBinaryOperator "<*>"
///       ePure   = App r (Ident qPure) . defaultNamedArg
///       eAp a b = App r (App r (Ident qAp) (defaultNamedArg a)) (defaultNamedArg b)
///   mapM_ ensureInScope [qPure, qAp]
///   case e of
///     RawApp _ es -> do
///       e :| es <- appViewM =<< parseApplication es
///       return $ foldl eAp (ePure e) es
///     _ -> return $ ePure e
/// ```
fn parse_idiom_brackets(
    sm: &mut ScopeM<'_>,
    r: &Range,
    module_: Option<&CQName>,
    e: c::Expr,
) -> ScopeResult<c::Expr> {
    let q_pure = qualified(module_, simple_name("pure"));
    let q_ap = qualified(module_, simple_binary_operator("<*>"));
    ensure_in_scope(sm, r, &q_pure)?;
    ensure_in_scope(sm, r, &q_ap)?;
    let e_pure = |x: c::Expr| app(r, ident(&q_pure), x);
    match e {
        c::Expr::RawApp(r0, es) => {
            let parsed = match crate::concrete::operators::parse_application(&sm.scope, *es) {
                Ok(p) => p,
                Err(info) => {
                    return Err(super::concrete_to_abstract::operator_error_in_expr(sm, r0, *info))
                }
            };
            let parts = app_view_m(r, parsed)?;
            let mut it = parts.into_iter();
            let mut acc = e_pure(it.next().expect("List1"));
            for a in it {
                acc = app(r, app(r, ident(&q_ap), acc), a);
            }
            Ok(acc)
        }
        e => Ok(e_pure(e)),
    }
}

/// `appViewM`.
///
/// ```haskell
/// appViewM = \case
///     e@App{}         -> let AppView e' es = appView e in (e' :|) <$> mapM onlyVisible es
///     OpApp _ op _ es -> (Ident op <|) <$> mapM (ordinary <=< noPlaceholder <=< onlyVisible) es
///     e               -> return $ singleton e
/// ```
///
/// This port's parser also produces [`c::Expr::KnownOpApp`], the same
/// operator application with its highlighting aspects resolved; it is
/// `OpApp` here.
fn app_view_m(r: &Range, e: c::Expr) -> ScopeResult<Vec<c::Expr>> {
    use crate::common::MaybePlaceholder;
    let only_visible = |a: &dyn OnlyVisible| -> ScopeResult<()> {
        if a.is_default() {
            Ok(())
        } else {
            Err(error(
                r,
                "Only regular arguments are allowed in idiom brackets (no implicit or instance arguments)",
            ))
        }
    };
    let op_args = |op: CQName, args: c::OpAppArgs| -> ScopeResult<Vec<c::Expr>> {
        let mut out = vec![ident(&op)];
        for a in args {
            only_visible(&a)?;
            match a.thing.thing {
                MaybePlaceholder::Placeholder(_) => {
                    return Err(error(r, "Naked sections are not allowed in idiom brackets"))
                }
                MaybePlaceholder::NoPlaceholder(_, c::OpApp::Ordinary(x)) => out.push(x),
                MaybePlaceholder::NoPlaceholder(_, c::OpApp::SyntaxBindingLambda(..)) => {
                    return Err(error(r, "Binding syntax is not allowed in idiom brackets"))
                }
            }
        }
        Ok(out)
    };
    match e {
        e @ c::Expr::App(..) => {
            let v = e.app_view();
            let mut out = vec![v.head];
            for a in v.args {
                only_visible(&a)?;
                out.push(a.thing.thing);
            }
            Ok(out)
        }
        c::Expr::OpApp(_, d) => op_args(d.name, d.args),
        c::Expr::KnownOpApp(d) => op_args(d.name, d.args),
        e => Ok(vec![e]),
    }
}

/// `ensureInScope`.
///
/// ```haskell
/// ensureInScope q = do
///   r <- resolveName q
///   case r of
///     UnknownName -> idiomBracketError $
///       prettyShow q ++ " needs to be in scope to use idiom brackets " ++
///       prettyShow leftIdiomBrkt ++ " ... " ++ prettyShow rightIdiomBrkt
///     _ -> return ()
/// ```
fn ensure_in_scope(sm: &mut ScopeM<'_>, r: &Range, q: &CQName) -> ScopeResult<()> {
    match sm.resolve_name(q)? {
        ResolvedName::UnknownName => Err(error(
            r,
            format!("{q} needs to be in scope to use idiom brackets ⦇ ... ⦈"),
        )),
        _ => Ok(()),
    }
}


/// `defaultNamedArg () == fmap (() <$) a`: default `ArgInfo` and no name.
trait OnlyVisible {
    fn is_default(&self) -> bool;
}

impl<T> OnlyVisible for crate::common::NamedArg<T> {
    fn is_default(&self) -> bool {
        self.info == default_arg_info() && self.thing.name.is_none()
    }
}
