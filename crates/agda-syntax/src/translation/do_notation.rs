//! Mirrors `Agda.Syntax.DoNotation`: the desugaring of `do` blocks.
//!
//! A `do` block is not a form the type checker ever sees.  The scope checker
//! rewrites it into ordinary *concrete* syntax — applications of whatever
//! `_>>=_` and `_>>_` happen to be in scope, plus lambdas, pattern lambdas
//! and `let` — and then scope-checks *that*.  Upstream's own example:
//!
//! ```text
//!   foo = do
//!     x ← m₁
//!     m₂
//!     just y ← m₃
//!       where nothing → m₄
//!     let z = t
//!     m₅
//! ```
//!
//! desugars to
//!
//! ```text
//!   foo =
//!     m₁ >>= λ x →
//!     m₂ >>
//!     m₃ >>= λ where
//!       just y → let z = t in m₅
//!       nothing → m₄
//! ```
//!
//! # Why the desugaring is to *concrete* syntax, and why that is the whole
//! # soundness argument
//!
//! The bind operator is emitted as a bare [`c::Expr::Ident`] of the concrete
//! name `_>>=_`, and it is the ordinary
//! [`super::concrete_to_abstract::to_abstract_expr`] that resolves it.  So it
//! is resolved **in the scope of the `do` block**, against the same scope
//! every other identifier in that block sees — a local `_>>=_` shadowing a
//! builtin one wins, exactly as upstream, because the port never consults a
//! builtin table here at all.  There is no name to get wrong: picking the
//! wrong bind is not a mistake this code *can* make, because it never picks.
//!
//! That matters more than it looks.  Both binds typecheck in a monomorphic
//! test, so a wrong choice is a silent change of meaning rather than an
//! error; `scripts/do-oracle.sh` pins it with a pair whose *value* differs
//! depending on which `_>>=_` was used.
//!
//! # Deviation from the Haskell original: iterative, not recursive
//!
//! `desugarDo` upstream recurses once per statement.  A `do` block's
//! statement list is user-sized, so [`desugar_do`] here folds the list from
//! the back instead: the last statement becomes the seed, and each earlier
//! statement wraps what has been built so far.  Same result, constant stack.
//! (Upstream's `desugarDo0` guard against an empty tail cannot fire in the
//! fold form: the seed consumes the last statement, so every statement the
//! loop sees has a non-empty continuation by construction.)

use agda_utils::List1;

use crate::common::{Catchall, Hiding, default_erased, default_named_arg};
use crate::concrete as c;
use crate::concrete::name::{QName as CQName, simple_binary_operator};
use crate::position::{HasRange, Range, SetRange, fuse_range};
use crate::scope::base::ResolvedName;
use crate::scope::monad::{ScopeError, ScopeM, ScopeResult};

/// The message upstream's `failure` raises.
const LAST_STMT_MSG: &str =
    "The last statement in a 'do' block must be an expression or an absurd match.";

/// `desugarDoNotation`.
///
/// `module_` is the qualifier of a qualified `do` block (`M.do …`), which
/// scopes the two operators to `M`.
///
/// `r` is the range of the whole `do` block.  Every `doNotationError` is a
/// `typeError` raised under the block's `traceCall (ScopeCheckExpr e)`, so
/// that is where upstream reports it.
pub fn desugar_do_notation(
    sm: &mut ScopeM<'_>,
    r: &Range,
    module_: Option<&CQName>,
    ss: List1<c::DoStmt>,
) -> ScopeResult<c::Expr> {
    let qualified = |n| match module_ {
        None => CQName::QName(n),
        Some(m) => m.clone().qualify(n),
    };
    let q_bind = qualified(simple_binary_operator(">>="));
    let q_then = qualified(simple_binary_operator(">>"));

    // "Only check the operation we actually need.  One could imagine to fall
    // back on _>>=_ if _>>_ is not in scope, but if we are desugaring to _>>_
    // at all I think we should throw an error rather than silently switching
    // to _>>=_. / Ulf"
    //
    // The last `DoThen` is *not* a use of `_>>_` — it is the body — hence
    // `List1.init`.
    if ss.iter().any(|s| matches!(s, c::DoStmt::DoBind(..))) {
        ensure_in_scope(sm, r, &q_bind)?;
    }
    if ss
        .init()
        .iter()
        .any(|s| matches!(s, c::DoStmt::DoThen(_)))
    {
        ensure_in_scope(sm, r, &q_then)?;
    }

    desugar_do(sm, r, &q_bind, &q_then, ss)
}

/// `ensureInScope`.
fn ensure_in_scope(sm: &mut ScopeM<'_>, r: &Range, q: &CQName) -> ScopeResult<()> {
    match sm.resolve_name(q)? {
        ResolvedName::UnknownName => Err(ScopeError::DoNotationError(
            r.clone(),
            format!("{q} needs to be in scope to desugar 'do' block"),
        )),
        _ => Ok(()),
    }
}

/// `desugarDo`, as a right fold (see the module header).
fn desugar_do(
    sm: &mut ScopeM<'_>,
    block: &Range,
    q_bind: &CQName,
    q_then: &CQName,
    ss: List1<c::DoStmt>,
) -> ScopeResult<c::Expr> {
    let mut stmts = ss.into_vec();
    let last = stmts.pop().expect("List1 is non-empty");

    // The seed: upstream's three `_ :| []` arms.
    let mut acc = match last {
        // "The last statement must be a DoThen."
        c::DoStmt::DoThen(e) => e,
        // "Or an absurd bind."
        c::DoStmt::DoBind(r, b) if b.clauses.is_empty() => {
            match c::is_absurd_p(&b.pattern) {
                Some((r2, Hiding::NotHidden)) => app_op(
                    q_bind.clone().set_range(r),
                    b.expr,
                    c::Expr::AbsurdLam(r2, Hiding::NotHidden),
                ),
                // A hidden absurd pattern, or no absurd pattern at all.
                _ => return Err(last_stmt_error(block)),
            }
        }
        // "Otherwise, sorry."
        _ => return Err(last_stmt_error(block)),
    };

    for st in stmts.into_iter().rev() {
        acc = match st {
            c::DoStmt::DoThen(e) => app_op(q_then.clone(), e, acc),
            c::DoStmt::DoLet(r, ds) => c::Expr::Let(
                r,
                Box::new(c::Let {
                    decls: ds,
                    body: Some(acc),
                }),
            ),
            c::DoStmt::DoBind(r, b) => {
                let c::DoBind {
                    pattern,
                    expr,
                    clauses,
                } = *b;
                // "`DoBind` requires more work since we want to generate
                // plain lambdas when possible."
                //
                // A single name with no `where` clauses could still be a
                // *pattern* bind (`refl ← pure eq`), so which one it is is a
                // scope question: a constructor or pattern synonym means a
                // pattern lambda, anything else means a plain lambda.
                match single_name(&pattern) {
                    Some(x) if clauses.is_empty() => {
                        let res = sm.resolve_name(&CQName::QName(x.clone()))?;
                        let is_match = matches!(
                            res,
                            ResolvedName::ConstructorName(..) | ResolvedName::PatternSynResName(_)
                        );
                        if is_match {
                            matching_bind(q_bind, r, pattern, expr, acc, Vec::new())
                        } else {
                            non_matching_bind(q_bind, r, x, expr, acc)
                        }
                    }
                    _ => matching_bind(q_bind, r, pattern, expr, acc, clauses.into_vec()),
                }
            }
        };
    }
    Ok(acc)
}

/// `failure`, at the `do` block (`envRange`).
fn last_stmt_error(block: &Range) -> ScopeError {
    ScopeError::DoNotationError(block.clone(), LAST_STMT_MSG.to_owned())
}

/// `singleName`.
fn single_name(p: &c::Pattern) -> Option<c::name::Name> {
    match p {
        c::Pattern::IdentP(_, q) => match &**q {
            CQName::QName(x) => Some(x.clone()),
            CQName::Qual(..) => None,
        },
        _ => None,
    }
}

/// `matchingBind`: bind to a pattern lambda.
///
/// The lambda's own range is that of the `where` clauses, not of the whole
/// bind — upstream's comment: "to make highlighting of overlapping patterns
/// not highlight the rest of the do-block".  With no `where` clauses that is
/// [`Range::None`], which is what `getRange []` gives upstream too.
fn matching_bind(
    q_bind: &CQName,
    r: Range,
    p: c::Pattern,
    e: c::Expr,
    body: c::Expr,
    cs: Vec<c::LamClause>,
) -> c::Expr {
    let lam_range = cs.as_slice().range();
    let main = c::LamClause {
        lhs: Box::new([p]),
        rhs: c::RHS::RHS(body),
        catchall: Catchall::NoCatchall,
    };
    let clauses = List1::cons(main, cs).map(add_parens);
    app_op(
        q_bind.clone().set_range(r),
        e,
        c::Expr::ExtendedLam(
            lam_range,
            Box::new(c::ExtendedLam {
                erased: default_erased(),
                clauses,
            }),
        ),
    )
}

/// `addParens`: a clause's left-hand side becomes one parenthesised pattern.
///
/// Without this, `just y → …` in a bind would reach the operator parser as
/// two juxtaposed patterns in a pattern-lambda LHS, where the pattern lambda
/// reads them as *two arguments* rather than one applied constructor.
fn add_parens(mut cl: c::LamClause) -> c::LamClause {
    let ps = std::mem::take(&mut cl.lhs).into_vec();
    let r = ps.as_slice().range();
    let ps = List1::from_vec(ps).expect("a pattern-lambda clause has at least one pattern");
    cl.lhs = Box::new([c::Pattern::ParenP(r, Box::new(c::raw_app_p(ps)))]);
    cl
}

/// `nonMatchingBind`: bind to a plain lambda.
fn non_matching_bind(
    q_bind: &CQName,
    r: Range,
    x: c::name::Name,
    e: c::Expr,
    body: c::Expr,
) -> c::Expr {
    let lam_range = fuse_range(&x, &body);
    let bx = c::LamBinding::DomainFree(Box::new(default_named_arg(c::Binder::from_name(x))));
    app_op(
        q_bind.clone().set_range(r),
        e,
        c::Expr::Lam(
            lam_range,
            Box::new(c::Lam {
                bindings: List1::singleton(bx),
                body,
            }),
        ),
    )
}

/// `appOp`: `q (e1) (e2)`, already *parsed* as an application.
///
/// The parentheses are upstream's, and they are load-bearing rather than
/// cosmetic: they put each operand in `TopCtx` so that a `do` statement which
/// is itself an operator application does not re-associate with `_>>=_`
/// (upstream issue #3152).  The application nodes are [`c::Expr::App`], not
/// [`c::Expr::RawApp`], so the mixfix parser does not run on them again — the
/// head stays the operator we chose and the two operands stay its arguments.
fn app_op(q: CQName, e1: c::Expr, e2: c::Expr) -> c::Expr {
    let par = |e: c::Expr| {
        let r = e.range();
        c::Expr::Paren(r, Box::new(e))
    };
    let f = c::Expr::Ident(Box::new(q));
    [par(e1), par(e2)].into_iter().fold(f, |fun, arg| {
        let r = fuse_range(&fun, &arg);
        c::Expr::App(
            r,
            Box::new(c::App {
                fun,
                arg: default_named_arg(arg),
            }),
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ident(s: &str) -> c::Expr {
        c::Expr::Ident(Box::new(CQName::QName(c::name::simple_name(s))))
    }

    /// `appOp` must produce a *parsed* application whose head is the operator
    /// and whose two arguments are parenthesised, in order.
    #[test]
    fn app_op_is_a_parsed_application_of_the_operator() {
        let q = CQName::QName(simple_binary_operator(">>="));
        let e = app_op(q, ident("m"), ident("k"));
        let c::Expr::App(_, outer) = e else {
            panic!("expected an application, got {e:?}")
        };
        assert!(matches!(outer.arg.thing.thing, c::Expr::Paren(_, _)));
        let c::Expr::App(_, inner) = outer.fun else {
            panic!("expected a nested application")
        };
        assert!(matches!(inner.arg.thing.thing, c::Expr::Paren(_, _)));
        match inner.fun {
            c::Expr::Ident(q) => assert_eq!(format!("{q}"), "_>>=_"),
            e => panic!("expected the operator at the head, got {e:?}"),
        }
    }

    /// The qualifier of a qualified `do` block reaches both operators.
    #[test]
    fn a_qualified_do_qualifies_both_operators() {
        let m = CQName::QName(c::name::simple_name("M"));
        let q = m.qualify(simple_binary_operator(">>="));
        assert_eq!(format!("{q}"), "M._>>=_");
    }

    /// `addParens` collapses a multi-pattern LHS into exactly one pattern.
    #[test]
    fn add_parens_collapses_the_lhs_to_one_pattern() {
        let cl = c::LamClause {
            lhs: Box::new([
                c::Pattern::IdentP(
                    true,
                    Box::new(CQName::QName(c::name::simple_name("just"))),
                ),
                c::Pattern::IdentP(true, Box::new(CQName::QName(c::name::simple_name("y")))),
            ]),
            rhs: c::RHS::RHS(ident("e")),
            catchall: Catchall::NoCatchall,
        };
        let cl = add_parens(cl);
        assert_eq!(cl.lhs.len(), 1);
        match &cl.lhs[0] {
            c::Pattern::ParenP(_, p) => assert!(matches!(**p, c::Pattern::RawAppP(..))),
            p => panic!("expected a parenthesised pattern, got {p:?}"),
        }
    }

    /// A one-pattern LHS keeps its single pattern, wrapped but not applied.
    #[test]
    fn add_parens_on_a_single_pattern_does_not_make_a_raw_app() {
        let cl = c::LamClause {
            lhs: Box::new([c::Pattern::IdentP(
                true,
                Box::new(CQName::QName(c::name::simple_name("x"))),
            )]),
            rhs: c::RHS::RHS(ident("e")),
            catchall: Catchall::NoCatchall,
        };
        let cl = add_parens(cl);
        assert_eq!(cl.lhs.len(), 1);
        match &cl.lhs[0] {
            c::Pattern::ParenP(_, p) => assert!(matches!(**p, c::Pattern::IdentP(..))),
            p => panic!("expected a parenthesised pattern, got {p:?}"),
        }
    }

    /// `singleName` sees through neither a qualifier nor anything but
    /// `IdentP`: both are pattern binds, not plain lambdas.
    #[test]
    fn single_name_only_fires_on_an_unqualified_ident_pattern() {
        let x = c::name::simple_name("x");
        assert!(single_name(&c::Pattern::IdentP(true, Box::new(CQName::QName(x.clone())))).is_some());
        let q = CQName::Qual(
            c::name::simple_name("M"),
            std::sync::Arc::new(CQName::QName(x.clone())),
        );
        assert!(single_name(&c::Pattern::IdentP(true, Box::new(q))).is_none());
        assert!(single_name(&c::Pattern::WildP(Range::None)).is_none());
    }
}
