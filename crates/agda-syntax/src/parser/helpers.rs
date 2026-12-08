//! Mirrors `Agda.Syntax.Parser.Helpers`: the semantic actions of the grammar.
//!
//! Everything here is a direct port of `src/full/Agda/Syntax/Parser/Helpers.hs`.
//! The functions do real work — validating left-hand sides, turning binder
//! lists into telescopes, checking `where` blocks, assembling pragmas and
//! figuring out the top-level module — and they carry the user-facing error
//! messages that the ~1800 golden `.err` files in `test/Fail/` compare against.
//! The message strings are therefore reproduced **verbatim**; do not reword
//! them.
//!
//! # Deviation from the Haskell original
//!
//! * The Haskell functions live in the `Parser` monad, which is
//!   `StateT ParseState (Either ParseError)`.  Only four capabilities of that
//!   monad are actually used here: raising an error at the current position,
//!   raising an error at a given position, recording a warning, and pushing an
//!   attribute onto `parseAttributes`.  They are abstracted into [`ParseCtx`],
//!   which the recursive-descent parser in [`crate::parser::grammar`]
//!   implements.  Behaviour is unchanged; what is gained is that every helper
//!   is testable without a lexer, and that `helpers` does not depend on the
//!   concrete shape of the parser state.
//! * `Parser a` becomes `ParseResult<A> = Result<A, ParseError>`; the state
//!   threading is explicit in the `&mut dyn ParseCtx` argument.
//! * `LamBinds' a` keeps its shape but is spelled [`LamBinds`] with a type
//!   parameter defaulted to `Vec<LamBinding>`, since that is the only
//!   instantiation the grammar uses.
//! * Finished child lists are `Box<[T]>` rather than `Vec<T>` wherever the
//!   list is never appended to again after construction.  Lists that the
//!   grammar keeps extending stay `Vec<T>` until they are handed to a syntax
//!   node.

use crate::common::*;
use crate::common::pretty::pretty_show;
use crate::concrete::attribute::{
    expr_to_attribute, is_quantity_attribute, is_relevance_attribute,
    is_tactic_attribute, set_pristine_attribute, Attr, Attribute,
};
use crate::concrete::attribute::LensAttribute;
use crate::concrete::is_allowed_before_module;
use crate::concrete::name::{string_name_parts, Name, NamePart, QName};
use crate::concrete::{is_pattern, is_pattern_shape};
use crate::concrete::pattern::{has_ellipsis, has_with_patterns};
use crate::concrete::*;
use crate::concrete::RewriteEqn;
use crate::notation::RString;
use crate::parser::monad::{ParseError, ParseWarning};
use crate::parser::tokens::{Keyword, QualifiableToken, QualifiedToken, Symbol as Sym, Token};
use crate::position::{
    fuse_range, get_range, HasRange, Interval, Position, Range, SetRange, SrcFile,
};
use agda_utils::{intern, List1, Symbol};
use std::sync::OnceLock;

/// `Parser a`, minus the state.
pub type ParseResult<T> = Result<T, ParseError>;

/* -------------------------------------------------------------------------- */
/* The slice of the parser monad that the semantic actions need               */
/* -------------------------------------------------------------------------- */

/// The capabilities of `Agda.Syntax.Parser.Monad.Parser` that the semantic
/// actions use.
///
/// Implemented by [`crate::parser::grammar::Parser`].
pub trait ParseCtx {
    /// `parseError`: an error at the position of the last token read.
    fn parse_error_msg(&mut self, msg: String) -> ParseError;

    /// `parseErrorAt`: an error at a given position.
    fn parse_error_at_msg(&mut self, pos: Position, msg: String) -> ParseError;

    /// `parseWarning`.
    fn parse_warning(&mut self, w: ParseWarning);

    /// `modify' \ st -> st { parseAttributes = attr : parseAttributes st }`.
    fn record_attribute(&mut self, a: Attr);

    /// The start of the *next* token, if there is one.
    ///
    /// Upstream is LALR, so by the time Happy runs a reduction's semantic
    /// action it has already read the lookahead token, and `parseError` in
    /// that action reports at the lookahead rather than at what was reduced.
    /// Recursive descent has not advanced yet, so an error raised from the
    /// equivalent place lands one token earlier.  Productions that upstream
    /// raises from a *reduce* use this to match; productions it raises from a
    /// *shift* must not, because there the current position is already right.
    fn lookahead_start(&mut self) -> Option<Position>;

    /// The file being parsed; needed to turn a `Position` back into a range.
    fn src_file(&self) -> SrcFile;
}

/// `parseError msg`, as a `Result`.
pub fn parse_error<T>(ctx: &mut dyn ParseCtx, msg: impl Into<String>) -> ParseResult<T> {
    let e = ctx.parse_error_msg(msg.into());
    Err(e)
}

/// `parseError' mpos msg`: `parseErrorAt` or `parseError` as appropriate.
pub fn parse_error_at<T>(
    ctx: &mut dyn ParseCtx,
    pos: Option<Position>,
    msg: impl Into<String>,
) -> ParseResult<T> {
    match pos {
        None => parse_error(ctx, msg),
        Some(p) => {
            let e = ctx.parse_error_at_msg(p, msg.into());
            Err(e)
        }
    }
}

/// `parseErrorRange r msg`: report at the beginning of `r`.
pub fn parse_error_range<T>(
    ctx: &mut dyn ParseCtx,
    r: &Range,
    msg: impl Into<String>,
) -> ParseResult<T> {
    parse_error_at(ctx, r.start(), msg)
}

/// `parseErrorRange` on anything with a range.
pub fn parse_error_of<T, A: HasRange + ?Sized>(
    ctx: &mut dyn ParseCtx,
    a: &A,
    msg: impl Into<String>,
) -> ParseResult<T> {
    let r = a.range();
    parse_error_range(ctx, &r, msg)
}

/* -------------------------------------------------------------------------- */
/* The top-level module                                                       */
/* -------------------------------------------------------------------------- */

/// `figureOutTopLevelModule`.
///
/// Insert a top-level module if there is none, and fix up the case where the
/// declarations of the top-level module are not indented (which is allowed as
/// a special case).
pub fn figure_out_top_level_module(ds00: Vec<Declaration>) -> Module {
    // First, we grab the leading OPTIONS pragmas.
    let mut option_pragmas: Vec<Pragma> = Vec::new();
    let mut rest = ds00.into_iter();
    let mut ds: Vec<Declaration> = Vec::new();
    for d in rest.by_ref() {
        match d {
            Declaration::Pragma(p) if matches!(*p, Pragma::OptionsPragma(..)) => {
                option_pragmas.push(*p)
            }
            other => {
                ds.push(other);
                break;
            }
        }
    }
    ds.extend(rest);

    // Then, we look for a top-level module and insert one if we cannot find one.
    //
    // Case 1 (issue #7988): if the first module is a qualified one, this must
    // be the top-level module.  Otherwise we only look at the modules that
    // come after the declarations allowed before the top-level module.
    let split = match ds.iter().position(is_module) {
        Some(i) if module_name_is_qualified(&ds[i]) => Some(i),
        _ => span_allowed_before_module(&ds).filter(|&i| i < ds.len() && is_module(&ds[i])),
    };

    let (name, decls) = match split {
        // Case 1 and 2: regular file layout, imports followed by one module.
        Some(i) => {
            let mut ds2: Vec<Declaration> = ds.split_off(i);
            let mut ds0 = ds;
            let m = match ds2.remove(0) {
                Declaration::Module(range, md) => {
                    let ModuleDecl {
                        erased,
                        name,
                        telescope,
                        decls: ds1,
                    } = *md;
                    // Move unindented declarations into the top-level module.
                    let (ds1, ds2new) = rectify_non_indented_decls(ds1.into_vec(), ds2);
                    ds2 = ds2new;
                    let m = name.clone();
                    ds0.push(Declaration::Module(
                        range,
                        Box::new(ModuleDecl {
                            erased,
                            name,
                            telescope,
                            decls: ds1.into_boxed_slice(),
                        }),
                    ));
                    m
                }
                _ => unreachable!("figureOutTopLevelModule: not a module"),
            };
            ds0.extend(ds2);
            (m, ds0)
        }
        // Case 3 (issue #2229): a top-level module declaration is missing.
        // Put everything (except OPTIONS pragmas) into an anonymous module.
        None => {
            // Issue #2574: the anonymous module acts as a jump target, so it
            // needs a range: the beginning of the file.
            // `r = beginningOfFile $ getRange ds` (`Helpers.hs:91`): the start
            // of the *file*, not of the first declaration.  The difference is
            // observable: `toAbstract (TopLevel …)`'s issue-#1077 check
            // (`ConcreteToAbstract.hs:1519`) tells this inserted module from
            // a user-written `module _ where` by comparing its range against
            // exactly this value.
            let r = get_range(ds.as_slice()).beginning_of_its_file();
            let m = QName::QName(Name::no_name(r.clone()));
            let d = Declaration::Module(
                r,
                Box::new(ModuleDecl {
                    erased: default_erased(),
                    name: m.clone(),
                    telescope: Box::new([]),
                    decls: ds.into_boxed_slice(),
                }),
            );
            (m, vec![d])
        }
    };

    Module {
        name,
        pragmas: option_pragmas.into_boxed_slice(),
        decls: decls.into_boxed_slice(),
    }
}

/// Helper for [`figure_out_top_level_module`]: move unindented declarations
/// into the top-level module.  This is when an empty first module (`ds1`) is
/// followed by unindented declarations (`ds2`).  If both are non-empty this
/// will be an error in the scope checker; we let it through here.
fn rectify_non_indented_decls(
    ds1: Vec<Declaration>,
    ds2: Vec<Declaration>,
) -> (Vec<Declaration>, Vec<Declaration>) {
    if ds1.is_empty() {
        (ds2, Vec::new())
    } else {
        (ds1, ds2)
    }
}

/// `isModule`.
pub fn is_module(d: &Declaration) -> bool {
    matches!(d, Declaration::Module(..))
}

fn module_name_is_qualified(d: &Declaration) -> bool {
    match d {
        Declaration::Module(_, md) => md.name.is_qualified(),
        _ => false,
    }
}

/// `spanAllowedBeforeModule`, as an index: the first declaration that is not
/// allowed before the top-level module.
///
/// The predicate itself is `Agda.Syntax.Concrete.isAllowedBeforeModule`, and
/// lives with the syntax it inspects.
fn span_allowed_before_module(ds: &[Declaration]) -> Option<usize> {
    Some(
        ds.iter()
            .position(|d| !is_allowed_before_module(d))
            .unwrap_or(ds.len()),
    )
}

/* -------------------------------------------------------------------------- */
/* Names                                                                      */
/* -------------------------------------------------------------------------- */

/// `mkValidName`: build a [`Name`] out of a raw string, rejecting the ones the
/// lexer would not have produced as a single identifier.
///
/// `constructor` says whether a part of the name may be the token
/// `constructor`: the keyword may appear as the only `NamePart` of the last
/// segment of a qualified name, because `Foo.constructor` refers to the
/// constructor of the record `Foo`.
///
/// The `Err` payload is the user-facing message; the caller turns it into a
/// parse error at the right position.
pub fn mk_valid_name(constructor_: bool, r: Range, s: &str) -> Result<Name, String> {
    let xs = string_name_parts(s);

    // The keyword `constructor` may only be the *only* part of the segment.
    let constructor = if xs.len() == 1 { constructor_ } else { false };

    for x in xs.iter() {
        is_valid_id(constructor, *x, s)?;
    }
    if !alternating(xs.as_slice()) {
        return Err("a name cannot contain two consecutive underscores".to_string());
    }
    Ok(Name::Name {
        range: r,
        in_scope: crate::concrete::name::NameInScope::InScope,
        parts: xs,
    })
}

/// The `isValidId` of `mkValidName`: re-lex a name part and check that it
/// comes back as a single identifier.
fn is_valid_id(con: bool, part: NamePart, whole: &str) -> Result<(), String> {
    let y = match part {
        NamePart::Hole => return Ok(()),
        NamePart::Id(y) => y,
    };
    let x = y.as_str();
    let err = || format!("in the name {whole}, the part {x} is not valid");

    // Upstream runs the lexer on `x <> " "` in the initial state and inspects
    // the single token that comes back.
    match crate::parser::lexer::lex_one_token(&format!("{x} ")) {
        Err(_) => Err(err()),
        Ok(Token::TokId(..)) => Ok(()),
        Ok(Token::TokEOF(_)) => Err(err()),
        Ok(Token::TokKeyword(Keyword::KwConstructor, _)) if con => Ok(()),
        Ok(t) => Err(format!("{} because it is {}", err(), why_not_valid(&t))),
    }
}

/// The explanations attached to `in the name .., the part .. is not valid`.
fn why_not_valid(t: &Token) -> &'static str {
    match t {
        Token::TokQId(_) => "qualified",
        Token::TokQual_(QualifiedToken { token, .. }) => match token {
            QualifiableToken::QualDo => "a qualified do-block",
            QualifiableToken::QualOpenIdiom(_) => "a qualified idiom bracket",
            QualifiableToken::QualEmptyIdiom => "a qualified empty idiom bracket",
        },
        Token::TokKeyword(..) => "a keyword",
        Token::TokLiteral(_) => "a literal",
        Token::TokSymbol(s, _) => match s {
            Sym::SymSemi => "used to separate declarations",
            Sym::SymBar => "used for with-arguments",
            Sym::SymColon => "part of declaration syntax",
            Sym::SymArrow => "the function arrow",
            Sym::SymEqual => "part of declaration syntax",
            Sym::SymLambda => "used for lambda-abstraction",
            Sym::SymUnderscore => "used for anonymous identifiers",
            Sym::SymQuestionMark => "a meta variable",
            Sym::SymAs => "used for as-patterns",
            Sym::SymOpenParen => "used to parenthesize expressions",
            Sym::SymCloseParen => "used to parenthesize expressions",
            Sym::SymOpenIdiomBracket(_) => "an idiom bracket",
            Sym::SymCloseIdiomBracket(_) => "an idiom bracket",
            Sym::SymEmptyIdiomBracket => "an empty idiom bracket",
            Sym::SymDoubleOpenBrace(_) => "used for instance arguments",
            Sym::SymDoubleCloseBrace(_) => "used for instance arguments",
            Sym::SymOpenBrace => "used for hidden arguments",
            Sym::SymCloseBrace => "used for hidden arguments",
            Sym::SymOpenPragma => "used for pragmas",
            Sym::SymClosePragma => "used for pragmas",
            Sym::SymEllipsis => "used for function clauses",
            Sym::SymDotDot => "a modality",
            Sym::SymEndComment => "the end-of-comment brace",
            // `__IMPOSSIBLE__` upstream: the lexer cannot produce these from a
            // single name part.
            Sym::SymDot
            | Sym::SymVirtualSemi
            | Sym::SymOpenVirtualBrace
            | Sym::SymCloseVirtualBrace => unreachable!("mkValidName: impossible symbol"),
        },
        _ => unreachable!("mkValidName: impossible token"),
    }
}

/// We know that there are no two `Id`s in a row; check there are no two holes.
fn alternating(xs: &[NamePart]) -> bool {
    !xs.windows(2)
        .any(|w| w[0] == NamePart::Hole && w[1] == NamePart::Hole)
}

/// `mkName' constructor (i, s)`.
pub fn mk_name_(
    ctx: &mut dyn ParseCtx,
    constructor: bool,
    i: Interval,
    s: &str,
) -> ParseResult<Name> {
    let r = Range::interval(ctx.src_file(), i);
    match mk_valid_name(constructor, r, s) {
        Ok(n) => Ok(n),
        // Upstream raises this from the semantic action of a REDUCE
        // (`Id : id {%% mkName $1 }`), by which point Happy has read the
        // lookahead, so `parseError` reports at the *next* token.  See
        // `ParseCtx::lookahead_start`.
        Err(msg) => match ctx.lookahead_start() {
            Some(p) => parse_error_at(ctx, Some(p), msg),
            None => parse_error(ctx, msg),
        },
    }
}

/// `mkName`.
pub fn mk_name(ctx: &mut dyn ParseCtx, i: Interval, s: &str) -> ParseResult<Name> {
    mk_name_(ctx, false, i, s)
}

/// `mkQName`: a qualified name from the list of parts the lexer produced.
///
/// # Panics
/// On an empty list, where upstream has `__IMPOSSIBLE__`: the lexer never
/// gives us an empty list of parts.
pub fn mk_qname(ctx: &mut dyn ParseCtx, ss: &[(Interval, Symbol)]) -> ParseResult<QName> {
    let (last, init) = ss.split_last().expect("mkQName: empty list of name parts");
    if init.is_empty() {
        let x1 = mk_name_(ctx, true, last.0, last.1.as_str())?;
        return Ok(QName::QName(x1));
    }
    // A qualified name is one token, and an invalid part of it is reported
    // at that token's start (`test/Fail/AnonymousRecConstrParse1`,
    // `Invalid-name-part2`, `Issue4132`), not at the lookahead as an
    // unqualified one is.
    let at = ss[0].0.start;
    let part = |ctx: &mut dyn ParseCtx, constructor: bool, i: Interval, s: &str| {
        let r = Range::interval(ctx.src_file(), i);
        mk_valid_name(constructor, r, s).or_else(|msg| parse_error_at(ctx, Some(at), msg))
    };
    let mut xs0 = Vec::with_capacity(init.len());
    for (i, s) in init {
        xs0.push(part(ctx, false, *i, s.as_str())?);
    }
    let x1 = part(ctx, true, last.0, last.1.as_str())?;
    let mut q = QName::QName(x1);
    for x in xs0.into_iter().rev() {
        q = QName::Qual(x, std::sync::Arc::new(q));
    }
    Ok(q)
}

/// `mkDomainFree_`.
pub fn mk_domain_free_(
    f: impl FnOnce(NamedArg<Binder>) -> NamedArg<Binder>,
    p: Option<Pattern>,
    n: Name,
) -> NamedArg<Binder> {
    f(default_named_arg(Binder {
        pattern: p.map(Box::new),
        name_origin: BinderNameOrigin::UserBinderName,
        name: BoundName::from_name(n),
    }))
}

/// `mkRString`.
pub fn mk_rstring(ctx: &dyn ParseCtx, i: Interval, s: &str) -> RString {
    Ranged::new(Range::interval(ctx.src_file(), i), intern(s))
}

/// `mkRText`.
///
/// Upstream this produces a `Ranged Text`; here the payload of the only two
/// users (`FOREIGN` and `COMPILE`) is a backend name, which
/// `crate::common::BackendName` interns.
pub fn mk_rtext(ctx: &dyn ParseCtx, i: Interval, s: &str) -> Ranged<BackendName> {
    Ranged::new(Range::interval(ctx.src_file(), i), intern(s))
}

/// `pragmaQName`: a qualified name from a string in a pragma.
///
/// The range of each name component is the range of the whole string; upstream
/// has a `TODO: precise ranges!` here, which we keep so the two agree.
pub fn pragma_qname(ctx: &mut dyn ParseCtx, i: Interval, s: &str) -> ParseResult<QName> {
    let parts: Vec<(Interval, Symbol)> = s.split('.').map(|p| (i, intern(p))).collect();
    mk_qname(ctx, &parts)
}

/// `mkNamedArg`: the `{x = y}` form of a named binder.
pub fn mk_named_arg(
    ctx: &mut dyn ParseCtx,
    x: Option<QName>,
    y: Result<QName, Range>,
) -> ParseResult<NamedArg<BoundName>> {
    let lbl = match x {
        None => Some(WithOrigin::new(
            Origin::UserWritten,
            unranged(intern("_")),
        )),
        Some(QName::QName(x)) => Some(WithOrigin::new(
            Origin::UserWritten,
            Ranged::new(x.range(), intern(&x.to_string())),
        )),
        Some(_) => return parse_error(ctx, "expected unqualified variable name"),
    };
    let var = match y {
        Ok(QName::QName(y)) => BoundName::new(y, no_fixity_()),
        Ok(_) => return parse_error(ctx, "expected unqualified variable name"),
        Err(r) => BoundName::new(Name::no_name(r), no_fixity_()),
    };
    Ok(default_arg(Named {
        name: lbl,
        thing: var,
    }))
}

/// `parsePolarity`.  Unknown polarities are replaced with the default polarity.
pub fn parse_polarity(
    ctx: &mut dyn ParseCtx,
    i: Interval,
    s: &str,
) -> ParseResult<Ranged<Occurrence>> {
    let r = Range::interval(ctx.src_file(), i);
    let o = match s {
        "_" => Occurrence::Unused,
        "++" => Occurrence::StrictPos,
        "+" => Occurrence::JustPos,
        "-" => Occurrence::JustNeg,
        "*" => Occurrence::Mixed,
        _ => {
            ctx.parse_warning(ParseWarning::UnknownPolarity(r.clone(), s.to_string()));
            Occurrence::Mixed
        }
    };
    Ok(Ranged::new(r, o))
}

/// `recoverLayout`: paste the pieces of a `FOREIGN` pragma back together,
/// restoring the whitespace that the lexer dropped.
pub fn recover_layout(xs: &[(Interval, String)]) -> String {
    let Some((first, _)) = xs.first() else {
        return String::new();
    };
    let c0 = first.start.col;
    let mut out = String::new();
    let mut cur = first.start;
    for (i, s) in xs {
        padding(&mut out, cur, i.start, c0);
        out.push_str(s);
        cur = i.end;
    }
    out
}

fn padding(out: &mut String, from: Position, to: Position, c0: u32) {
    if from.line < to.line {
        for _ in 0..(to.line - from.line) {
            out.push('\n');
        }
        for _ in 0..to.col.saturating_sub(c0) {
            out.push(' ');
        }
    } else if from.line == to.line {
        for _ in 0..to.col.saturating_sub(from.col) {
            out.push(' ');
        }
    } else {
        unreachable!("recoverLayout: pieces out of order");
    }
}

/// `ensureUnqual`.
pub fn ensure_unqual(ctx: &mut dyn ParseCtx, q: QName) -> ParseResult<Name> {
    match q {
        QName::QName(x) => Ok(x),
        q @ QName::Qual(..) => {
            let r = q.range();
            parse_error_range(ctx, &r, "Qualified name not allowed here")
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Lambda bindings                                                            */
/* -------------------------------------------------------------------------- */

/// `LamBinds' a`: the result of parsing `LamBinds`.
#[derive(Clone, Debug)]
pub struct LamBinds<A = Vec<LamBinding>> {
    /// A number of domain-free or typed bindings or record patterns.
    pub bindings: A,
    /// Followed by possibly a final absurd pattern.
    pub absurd: Option<Hiding>,
}

/// `mkAbsurdBinding`.
pub fn mk_absurd_binding(h: Hiding) -> LamBinds {
    LamBinds {
        bindings: Vec::new(),
        absurd: Some(h),
    }
}

/// `mkLamBinds`.
pub fn mk_lam_binds<A>(bs: A) -> LamBinds<A> {
    LamBinds {
        bindings: bs,
        absurd: None,
    }
}

/// `forallPi`: build a `forall x y z -> ...` pi type.
pub fn forall_pi(bs: List1<LamBinding>, e: Expr) -> Expr {
    Expr::Pi(bs.map(add_type), Box::new(e))
}

/// `addType`: convert a lambda binding to a typed binding, giving an untyped
/// one the type `_`.
pub fn add_type(b: LamBinding) -> TypedBinding {
    match b {
        LamBinding::DomainFull(b) => *b,
        LamBinding::DomainFree(x) => {
            let r = x.range();
            TypedBinding::TBind(
                r.clone(),
                Box::new(TBind {
                    binders: List1::singleton(*x),
                    ty: Expr::Underscore(r, None),
                }),
            )
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Erasure attributes                                                         */
/* -------------------------------------------------------------------------- */

/// `onlyErased`: the value of the first erasure attribute, if any, else the
/// default value of type `Erased`.
///
/// Raises warnings for all attributes except erasure attributes, and for
/// multiple erasure attributes.  `as` is in **reverse** order, as everywhere
/// else that attributes are passed around.
pub fn only_erased(ctx: &mut dyn ParseCtx, as_: &[Attr]) -> ParseResult<Erased> {
    let mut es: Vec<Erased> = Vec::new();
    let mut rs: Vec<Range> = Vec::new();
    for a in as_.iter().rev() {
        if let Some(e) = only_erased_one(ctx, a) {
            es.push(e);
            rs.push(a.range.clone());
        }
    }
    let mut it = es.into_iter();
    match it.next() {
        None => Ok(default_erased()),
        Some(e) => {
            let rest: Vec<Erased> = it.collect();
            if !rest.is_empty() {
                // `getRange es` in the Haskell is the range of the *tail*.
                let r = crate::position::fuse_ranges(rs.into_iter().skip(1));
                ctx.parse_warning(ParseWarning::MultipleAttributes(
                    r,
                    Some("erasure".to_string()),
                ));
            }
            Ok(e)
        }
    }
}

fn only_erased_one(ctx: &mut dyn ParseCtx, a: &Attr) -> Option<Erased> {
    let unsup = |ctx: &mut dyn ParseCtx, s: &str| {
        ctx.parse_warning(ParseWarning::UnsupportedAttribute(
            a.range.clone(),
            Some(s.to_string()),
        ));
        None
    };
    match &a.attr {
        Attribute::RelevanceAttribute(_) => unsup(ctx, "Relevance"),
        Attribute::CohesionAttribute(_) => unsup(ctx, "Cohesion"),
        Attribute::LockAttribute(_) => unsup(ctx, "Lock"),
        // Upstream `Helpers.hs:320`: `RewriteAttribute{} -> unsup "Rewrite"`.
        Attribute::RewriteAttribute(_) => unsup(ctx, "Rewrite"),
        Attribute::TacticAttribute(_) => unsup(ctx, "Tactic"),
        Attribute::PolarityAttribute(_) => unsup(ctx, "Polarity"),
        Attribute::QuantityAttribute(q) => match erased_from_quantity(q) {
            None => unsup(ctx, "Linearity"),
            Some(e) => Some(e),
        },
    }
}

/* -------------------------------------------------------------------------- */
/* Extended and absurd lambdas                                                */
/* -------------------------------------------------------------------------- */

/// `extLam`: construct an extended lambda.
///
/// `symbol_range` is the range of the lambda symbol together with `where` or
/// the braces; `attrs` is in reverse order; `cs` is in reverse order.
pub fn ext_lam(
    ctx: &mut dyn ParseCtx,
    symbol_range: Range,
    attrs: &[Attr],
    cs: List1<LamClause>,
) -> ParseResult<Expr> {
    let e = only_erased(ctx, attrs)?;
    let mut v = cs.into_vec();
    v.reverse();
    let cs = List1::from_vec(v).expect("extLam: non-empty");
    let r = fuse_ranges3(&symbol_range, &e.range(), &cs.range());
    Ok(Expr::ExtendedLam(
        r,
        Box::new(ExtendedLam {
            erased: e,
            clauses: cs,
        }),
    ))
}

/// `extOrAbsLam`: construct an extended or absurd lambda.
pub fn ext_or_abs_lam(
    ctx: &mut dyn ParseCtx,
    lambda_range: Range,
    attrs: &[Attr],
    cs: Result<(Vec<LamBinding>, Hiding), List1<Expr>>,
) -> ParseResult<Expr> {
    match cs {
        // It is of the form `\ { p1 ... () }`.
        Err(es) => {
            let e = only_erased(ctx, attrs)?;
            let esr = es.range();
            let cl = mk_absurd_lam_clause(ctx, Catchall::NoCatchall, es)?;
            let r = fuse_ranges3(&lambda_range, &e.range(), &esr);
            Ok(Expr::ExtendedLam(
                r,
                Box::new(ExtendedLam {
                    erased: e,
                    clauses: List1::singleton(cl),
                }),
            ))
        }
        Ok((bs, h)) => {
            for a in attrs.iter().rev() {
                ctx.parse_warning(ParseWarning::UnsupportedAttribute(a.range.clone(), None));
            }
            let r = fuse_range(&lambda_range, &bs);
            match List1::from_vec(bs) {
                None => Ok(Expr::AbsurdLam(r, h)),
                Some(bs) => Ok(Expr::Lam(
                    r.clone(),
                    Box::new(Lam {
                        bindings: bs,
                        body: Expr::AbsurdLam(r, h),
                    }),
                )),
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Reinterpreting expressions as binders                                      */
/* -------------------------------------------------------------------------- */

/// `exprAsNamesAndPatterns`: interpret an expression as a list of names and
/// (not yet parsed) as-patterns.
pub fn expr_as_names_and_patterns(e: &Expr) -> Option<List1<(Name, Option<Expr>)>> {
    let tele = expr_as_tele(e);
    let mut out = Vec::with_capacity(tele.len());
    for e in tele {
        out.push(expr_as_name_and_pattern(e)?);
    }
    List1::from_vec(out)
}

fn expr_as_tele(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::RawApp(_, es) => es.iter().collect(),
        e => vec![e],
    }
}

/// `exprAsNameAndPattern`.
pub fn expr_as_name_and_pattern(e: &Expr) -> Option<(Name, Option<Expr>)> {
    match e {
        Expr::Ident(q) => match &**q {
            QName::QName(x) => Some((x.clone(), None)),
            _ => None,
        },
        Expr::Underscore(r, _) => Some((
            crate::concrete::name::simple_hole().set_range(r.clone()),
            None,
        )),
        Expr::As(_, a) => Some((a.name.clone(), Some(a.expr.clone()))),
        Expr::Paren(r, e) => Some((
            crate::concrete::name::simple_hole().set_range(r.clone()),
            Some((**e).clone()),
        )),
        _ => None,
    }
}

/// `exprAsNameOrHiddenNames`: interpret an expression as a name or a list of
/// hidden / instance names.
pub fn expr_as_name_or_hidden_names(e: &Expr) -> Option<List1<NamedArg<(Name, Option<Expr>)>>> {
    match e {
        Expr::HiddenArg(_, n) if n.name.is_none() => {
            Some(expr_as_names_and_patterns(&n.thing)?
                .map(|x| with_hidden(default_named_arg(x))))
        }
        Expr::InstanceArg(_, n) if n.name.is_none() => {
            Some(expr_as_names_and_patterns(&n.thing)?
                .map(|x| with_instance(default_named_arg(x))))
        }
        e => Some(List1::singleton(default_named_arg(
            expr_as_name_and_pattern(e)?,
        ))),
    }
}

/// `boundNamesOrAbsurd`.
#[allow(clippy::type_complexity)]
pub fn bound_names_or_absurd(
    ctx: &mut dyn ParseCtx,
    es: List1<Expr>,
) -> ParseResult<Result<List1<NamedArg<Binder>>, List1<Expr>>> {
    if es.iter().any(is_absurd) {
        return Ok(Err(es));
    }
    let mut good = Vec::with_capacity(es.len());
    for e in es.iter() {
        match expr_as_name_and_pattern(e) {
            None => return parse_error(ctx, "expected sequence of bound identifiers"),
            Some(x) => good.push(x),
        }
    }
    let mut out = Vec::with_capacity(good.len());
    for (n, me) in good {
        let p = match me {
            None => None,
            Some(e) => Some(expr_to_pattern(ctx, e)?),
        };
        out.push(default_named_arg(Binder {
            pattern: p.map(Box::new),
            name_origin: BinderNameOrigin::UserBinderName,
            name: BoundName::from_name(n),
        }));
    }
    Ok(Ok(
        List1::from_vec(out).expect("boundNamesOrAbsurd: non-empty")
    ))
}

fn is_absurd(e: &Expr) -> bool {
    match e {
        Expr::Absurd(_) => true,
        Expr::HiddenArg(_, n) => is_absurd(&n.thing),
        Expr::InstanceArg(_, n) => is_absurd(&n.thing),
        Expr::Paren(_, e) => is_absurd(e),
        Expr::As(_, a) => is_absurd(&a.expr),
        Expr::RawApp(_, es) => es.iter().any(is_absurd),
        _ => false,
    }
}

/* -------------------------------------------------------------------------- */
/* with / rewrite / do                                                        */
/* -------------------------------------------------------------------------- */

/// `exprToAssignment`: match a pattern-matching "assignment" statement
/// `p <- e`.
#[allow(clippy::type_complexity)]
pub fn expr_to_assignment(
    ctx: &mut dyn ParseCtx,
    e: &Expr,
) -> ParseResult<Option<(Pattern, Range, Expr)>> {
    let Expr::RawApp(_, es) = e else {
        return Ok(None);
    };
    let Some(i) = es.iter().position(is_left_arrow) else {
        return Ok(None);
    };
    let (es1, rest) = es.as_slice().split_at(i);
    let arr = &rest[0];
    let es2 = &rest[1..];
    if let Some(arr2) = es2.iter().find(|x| is_left_arrow(x)) {
        let r = arr2.range();
        return parse_error_range(
            ctx,
            &r,
            format!("Unexpected {}", pretty_show(arr2)),
        );
    }
    // Issue #5365: handle pathological cases like `do <-` and `do x <-`.
    if es1.is_empty() || es2.is_empty() {
        let r = e.range();
        return parse_error_range(
            ctx,
            &r,
            format!("Incomplete binding {}", pretty_show(e)),
        );
    }
    let p = expr_to_pattern(ctx, raw_app(list1_from_slice(es1)))?;
    Ok(Some((p, arr.range(), raw_app(list1_from_slice(es2)))))
}

/// `<-` or `←`.  Issue #5465: the unicode form has to be compared as a string.
fn is_left_arrow(e: &Expr) -> bool {
    let Expr::Ident(q) = e else {
        return false;
    };
    let QName::QName(Name::Name { parts, .. }) = &**q else {
        return false;
    };
    match parts.as_slice() {
        // Compare interned symbols, not their text.  `Symbol::as_str` goes
        // through `resolve`, which takes a global `RwLock` read; this runs once
        // per element of every `do` statement's `RawApp`, so the two spellings
        // are interned once and the check becomes an integer compare.
        [NamePart::Id(a)] => {
            static ARROWS: OnceLock<(Symbol, Symbol)> = OnceLock::new();
            let (ascii, unicode) =
                ARROWS.get_or_init(|| (intern("<-"), intern("\u{2190}")));
            a == ascii || a == unicode
        }
        _ => false,
    }
}

/// One group of a `with` block: either rewrite equations, or the named
/// expressions of a `with`/`using` group.  Upstream this is an
/// `Either [RewriteEqn] [List1 (Named Name Expr)]`.
type WithGroup = Result<Vec<RewriteEqn>, Vec<List1<Named<Name, Expr>>>>;

/// `buildWithBlock`.
#[allow(clippy::type_complexity)]
pub fn build_with_block(
    ctx: &mut dyn ParseCtx,
    rees: Vec<Result<RewriteEqn, List1<Named<Name, Expr>>>>,
) -> ParseResult<(Vec<RewriteEqn>, Vec<Named<Name, Expr>>)> {
    let groups = group_by_either(rees);
    let mut it = groups.into_iter().peekable();
    let rs: Vec<RewriteEqn> = match it.peek() {
        Some(Ok(_)) => match it.next() {
            Some(Ok(rs)) => rs,
            _ => unreachable!(),
        },
        _ => Vec::new(),
    };
    let rest: Vec<_> = it.collect();
    let es = final_with(ctx, rest)?;
    Ok((rs, es))
}

/// `getRange` of one `Either (List1 a) (List1 (List1 b))` group.
///
/// `HasRange` is not implemented for `Result` here, so the two sides are
/// fused by hand; upstream simply uses the `Either` instance.
fn final_with(
    ctx: &mut dyn ParseCtx,
    mut groups: Vec<WithGroup>,
) -> ParseResult<Vec<Named<Name, Expr>>> {
    if groups.is_empty() {
        return Ok(Vec::new());
    }
    if groups.len() == 1 {
        if let Err(ees) = groups.remove(0) {
            return Ok(ees.into_iter().flat_map(|x| x.into_vec()).collect());
        }
        unreachable!("buildWithBlock: leading rewrites already stripped");
    }
    match &groups[0] {
        Err(_) => {
            let r = get_range(&groups[1..]);
            parse_error_range(
                ctx,
                &r,
                "Cannot use rewrite / pattern-matching with after a with-abstraction.",
            )
        }
        Ok(_) => unreachable!("buildWithBlock: two rewrite groups in a row"),
    }
}

/// `buildWithStmt`.
#[allow(clippy::type_complexity)]
pub fn build_with_stmt(
    ctx: &mut dyn ParseCtx,
    nes: List1<Named<Name, Expr>>,
) -> ParseResult<Vec<Result<RewriteEqn, List1<Named<Name, Expr>>>>> {
    let mut ws = Vec::with_capacity(nes.len());
    for e in nes {
        ws.push(build_single_with_stmt(ctx, e)?);
    }
    Ok(group_by_either(ws)
        .into_iter()
        .map(|g| match g {
            Ok(inverts) => Ok(RewriteEqn::Invert(
                (),
                List1::from_vec(inverts).expect("groupByEither: non-empty"),
            )),
            Err(es) => Err(List1::from_vec(es).expect("groupByEither: non-empty")),
        })
        .collect())
}

/// `buildUsingStmt`.
pub fn build_using_stmt(ctx: &mut dyn ParseCtx, es: List1<Expr>) -> ParseResult<RewriteEqn> {
    let mut assignments = Vec::with_capacity(es.len());
    for e in es.iter() {
        match expr_to_assignment(ctx, e)? {
            None => {
                let r = es.range();
                return parse_error_range(ctx, &r, "Expected assignments");
            }
            Some((pat, _, expr)) => assignments.push((pat, expr)),
        }
    }
    Ok(RewriteEqn::LeftLet(
        List1::from_vec(assignments).expect("buildUsingStmt: non-empty"),
    ))
}

/// `buildSingleWithStmt`.
#[allow(clippy::type_complexity)]
pub fn build_single_with_stmt(
    ctx: &mut dyn ParseCtx,
    e: Named<Name, Expr>,
) -> ParseResult<Result<Named<Name, (Pattern, Expr)>, Named<Name, Expr>>> {
    match expr_to_assignment(ctx, &e.thing)? {
        Some((pat, _, expr)) => Ok(Ok(Named {
            name: e.name,
            thing: (pat, expr),
        })),
        None => Ok(Err(e)),
    }
}

/// `defaultBuildDoStmt`.
pub fn default_build_do_stmt(
    ctx: &mut dyn ParseCtx,
    e: Expr,
    cs: Vec<LamClause>,
) -> ParseResult<DoStmt> {
    if cs.is_empty() {
        Ok(DoStmt::DoThen(e))
    } else {
        let r = e.range();
        parse_error_range(
            ctx,
            &r,
            "Only pattern matching do-statements can have where clauses.",
        )
    }
}

/// `buildDoStmt`.
pub fn build_do_stmt(ctx: &mut dyn ParseCtx, e: Expr, cs: Vec<LamClause>) -> ParseResult<DoStmt> {
    match e {
        Expr::Let(r, b) if b.body.is_none() && cs.is_empty() => Ok(DoStmt::DoLet(r, b.decls)),
        e @ Expr::RawApp(..) => match expr_to_assignment(ctx, &e)? {
            Some((pat, r, expr)) => Ok(DoStmt::DoBind(
                r,
                Box::new(DoBind {
                    pattern: pat,
                    expr,
                    clauses: cs.into_boxed_slice(),
                }),
            )),
            None => default_build_do_stmt(ctx, e, cs),
        },
        e => default_build_do_stmt(ctx, e, cs),
    }
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// `exprToLHS`: turn an expression into a left-hand side.
///
/// Upstream this returns a partially applied `LHS` constructor; here it
/// returns the pattern, and the caller assembles the `LHS`.
pub fn expr_to_lhs(ctx: &mut dyn ParseCtx, e: Expr) -> ParseResult<Pattern> {
    expr_to_pattern(ctx, e)
}

/// `exprToPattern`.  Fails if the expression is not a valid pattern.
///
/// Takes its argument by value so that `is_pattern` can *move* the boxed
/// payloads into the `Pattern`: `Expr::Ident(x) => Pattern::IdentP(true, x)`
/// reuses the `Box<QName>` rather than allocating a fresh one.  That is what
/// `is_pattern`'s by-value signature is for, and a borrowing caller had to
/// defeat it with a deep `clone`, paying one allocation per node of every
/// function-clause left-hand side, lambda clause, `do` binder and as-pattern.
///
/// The price is one extra allocation-free traversal by [`is_pattern_shape`],
/// which is also what keeps the failing `Expr` alive for the error message.
pub fn expr_to_pattern(ctx: &mut dyn ParseCtx, e: Expr) -> ParseResult<Pattern> {
    if !is_pattern_shape(&e) {
        let r = e.range();
        let shown = pretty_show(&e);
        return parse_error_range(ctx, &r, format!("Not a valid pattern: {shown}"));
    }
    // `is_pattern_shape` agrees with `is_pattern` by construction; the
    // `is_pattern_shape_agrees_with_is_pattern` test in `concrete` pins it.
    Ok(is_pattern(e).expect("is_pattern_shape agreed"))
}

/// `exprToName`.  Fails if the expression is not a valid identifier.
pub fn expr_to_name(ctx: &mut dyn ParseCtx, e: &Expr) -> ParseResult<Name> {
    if let Expr::Ident(q) = e {
        if let QName::QName(x) = &**q {
            return Ok(x.clone());
        }
    }
    let r = e.range();
    parse_error_range(
        ctx,
        &r,
        format!("Not a valid identifier: {}", pretty_show(e)),
    )
}

/// `maybeNamed`: when the given expression is `e1 = e2`, turn it into a named
/// expression.
///
/// Called inside an implicit argument `{e}` or `{{e}}`, where an equality must
/// be a named argument rather than a cubical partial match.
pub fn maybe_named(ctx: &mut dyn ParseCtx, e: Expr) -> ParseResult<Named_<Expr>> {
    match e {
        Expr::Equal(_, ref eq) => {
            if let Expr::Ident(q) = &eq.lhs {
                if let QName::QName(x) = &**q {
                    let lbl = WithOrigin::new(
                        Origin::UserWritten,
                        Ranged::new(eq.lhs.range(), intern(&x.to_raw_name())),
                    );
                    return Ok(named(lbl, eq.rhs.clone()));
                }
            }
            // We could also allow `Underscore`, but names of arguments cannot
            // be `_`.
            let r = e.range();
            parse_error_range(
                ctx,
                &r,
                format!("Not a valid named argument: {}", pretty_show(&e)),
            )
        }
        e => Ok(unnamed(e)),
    }
}

/// `patternSynArgs`.
///
/// Issue #7136: written in a defensive pattern-matching style, to be robust
/// against future parser changes.
pub fn pattern_syn_args(
    ctx: &mut dyn ParseCtx,
    xs: Vec<NamedArg<Binder>>,
) -> ParseResult<Vec<WithHiding<Name>>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(pattern_syn_arg(ctx, x)?);
    }
    Ok(out)
}

fn pattern_syn_arg(ctx: &mut dyn ParseCtx, x: NamedArg<Binder>) -> ParseResult<WithHiding<Name>> {
    let shown = pretty_show(&x);
    macro_rules! abort {
        ($s:expr) => {{
            let msg = format!("Illegal pattern synonym argument  {shown}\n({}.)", $s);
            return parse_error(ctx, msg);
        }};
    }
    let no_ann = |s: &str| format!("{s} annotations not allowed in pattern synonym arguments");

    let ai = x.info.clone();
    let mn = x.thing.name.clone();
    let b = x.thing.thing;

    // Invariant: fixity is not used here, and neither is finiteness.
    debug_assert!(b.name.fixity.is_null());
    debug_assert!(!b.name.is_finite);

    if b.pattern.is_some() {
        abort!("Arguments to pattern synonyms cannot be patterns themselves");
    }
    if !b.name.tactic.is_empty() {
        abort!(no_ann("Tactic"));
    }
    let n = b.name.name;
    // Allow `{n = n}` for backwards compatibility with Agda 2.6.
    let named_ok = match &mn {
        None => true,
        Some(mn) => mn.thing.thing.as_str() == n.to_raw_name(),
    };
    if !named_ok {
        abort!("Arguments to pattern synonyms cannot be named");
    }
    if matches!(ai.annotation.lock, Lock::IsLock(_)) {
        abort!(no_ann("Lock"));
    }
    let m = &ai.modality;
    if !is_relevant(&m.relevance) {
        abort!("Arguments to pattern synonyms must be relevant");
    }
    if !is_quantity_omega(&m.quantity) {
        abort!(no_ann("Quantity"));
    }
    if m.polarity.ann != ModalPolarity::MixedPolarity {
        abort!(no_ann("Polarity"));
    }
    if m.cohesion != Cohesion::Continuous {
        abort!(no_ann("Cohesion"));
    }
    Ok(WithHiding { hiding: ai.hiding, thing: n })
}

/// `mkLamClause`.
pub fn mk_lam_clause(
    ctx: &mut dyn ParseCtx,
    catchall: Catchall,
    es: Vec<Expr>,
    rhs: RHS,
) -> ParseResult<LamClause> {
    let mut ps = Vec::with_capacity(es.len());
    for e in es {
        ps.push(expr_to_pattern(ctx, e)?);
    }
    Ok(LamClause {
        lhs: ps.into_boxed_slice(),
        rhs,
        catchall,
    })
}

/// `mkAbsurdLamClause`.
pub fn mk_absurd_lam_clause(
    ctx: &mut dyn ParseCtx,
    catchall: Catchall,
    es: List1<Expr>,
) -> ParseResult<LamClause> {
    mk_lam_clause(ctx, catchall, es.into_vec(), RHS::AbsurdRHS)
}

/// `RHSOrTypeSigs`.
#[derive(Clone, Debug)]
pub enum RHSOrTypeSigs {
    JustRHS(RHS),
    TypeSigsRHS(Expr),
}

/// `patternToNames`.
pub fn pattern_to_names(ctx: &mut dyn ParseCtx, p: &Pattern) -> ParseResult<List1<Arg<Name>>> {
    match p {
        Pattern::IdentP(_, q) => {
            if let QName::QName(i) = &**q {
                return Ok(List1::singleton(default_arg(i.clone())));
            }
        }
        Pattern::WildP(r) => return Ok(List1::singleton(default_arg(Name::no_name(r.clone())))),
        Pattern::DotP(kwr, d) => {
            if let Expr::Ident(q) = &d.expr {
                if let QName::QName(i) = &**q {
                    return Ok(List1::singleton(make_irrelevant(kwr, default_arg(i.clone()))));
                }
            }
        }
        Pattern::RawAppP(_, ps) => {
            let mut out: Vec<Arg<Name>> = Vec::new();
            for p in ps.iter() {
                out.extend(pattern_to_names(ctx, p)?.into_vec());
            }
            return Ok(List1::from_vec(out).expect("patternToNames: non-empty"));
        }
        _ => {}
    }
    parse_error(
        ctx,
        format!(
            "Illegal name in type signature: {}",
            pretty_show(p)
        ),
    )
}

/// `patternToArgPattern`: interpret a leading dot as irrelevance.
pub fn pattern_to_arg_pattern(p: Pattern) -> Arg<Pattern> {
    match p {
        // Peek by reference: only the two rewriting arms need to own the
        // payload, so the common fallthrough hands the existing `Box` straight
        // back instead of unboxing and reallocating an identical one.
        Pattern::DotP(kwr, d) => match &d.expr {
            Expr::Ident(_) | Expr::Underscore(..) => {
                let DotP {
                    range,
                    proj: _,
                    expr,
                } = *d;
                let _ = range;
                match expr {
                    Expr::Ident(x) => {
                        make_irrelevant(&kwr, default_arg(Pattern::IdentP(true, x)))
                    }
                    Expr::Underscore(r, _) => {
                        make_irrelevant(&kwr, default_arg(Pattern::WildP(r)))
                    }
                    _ => unreachable!("checked by the outer match"),
                }
            }
            _ => default_arg(Pattern::DotP(kwr, d)),
        },
        p => default_arg(p),
    }
}

/// `funClauseOrTypeSigs`.
#[allow(clippy::type_complexity)]
pub fn fun_clause_or_type_sigs(
    ctx: &mut dyn ParseCtx,
    attrs: &[Attr],
    lhs_pattern: Pattern,
    with: Vec<Result<RewriteEqn, List1<Named<Name, Expr>>>>,
    mrhs: RHSOrTypeSigs,
    wh: WhereClause,
) -> ParseResult<List1<Declaration>> {
    let (rs, es) = build_with_block(ctx, with)?;
    let mut lhs = LHS {
        original_pattern: lhs_pattern,
        rewrite_eqn: rs.into_boxed_slice(),
        with_expr: es
            .into_iter()
            .map(|e| Named {
                name: e.name,
                thing: observe_modifiers(e.thing),
            })
            .collect(),
    };
    match mrhs {
        RHSOrTypeSigs::JustRHS(rhs) => {
            if let Some(re) = have_tactic_attr(attrs) {
                let r = re.range();
                ctx.parse_warning(ParseWarning::MisplacedAttributes(
                    r,
                    "Ignoring tactic attribute, illegal in function clauses".to_string(),
                ));
            }
            // Issue #7989: extract irrelevance info from the lhs pattern.
            let Arg { info, thing: p } = pattern_to_arg_pattern(std::mem::replace(
                &mut lhs.original_pattern,
                Pattern::WildP(Range::None),
            ));
            // Issue #7988: allow attributes in a function clause.
            let info = apply_attrs(ctx, attrs, info)?;
            lhs.original_pattern = p;
            Ok(List1::singleton(Declaration::FunClause(Box::new(
                FunClause {
                    info,
                    lhs,
                    rhs,
                    where_clause: wh,
                    catchall: Catchall::NoCatchall,
                },
            ))))
        }
        RHSOrTypeSigs::TypeSigsRHS(e) => {
            if !matches!(wh, WhereClause::NoWhere) {
                return parse_error(ctx, "A type signature cannot have a where clause");
            }
            if has_ellipsis(&lhs.original_pattern) {
                return parse_error(ctx, "The ellipsis ... cannot have a type signature");
            }
            if !lhs.with_expr.is_empty() {
                return parse_error(ctx, "Illegal: with in type signature");
            }
            if !lhs.rewrite_eqn.is_empty() {
                return parse_error(ctx, "Illegal: rewrite in type signature");
            }
            if has_with_patterns(&lhs.original_pattern) {
                return parse_error(ctx, "Illegal: with patterns in type signature");
            }
            let names = pattern_to_names(ctx, &lhs.original_pattern)?;
            let tac = get_tactic_attr(attrs);
            let mut out = Vec::with_capacity(names.len());
            for Arg { info, thing: x } in names {
                let info = apply_attrs(ctx, attrs, info)?;
                out.push(type_sig(info, tac.clone(), x, e.clone()));
            }
            Ok(List1::from_vec(out).expect("funClauseOrTypeSigs: non-empty"))
        }
    }
}

/// `typeSig`.
pub fn type_sig(i: ArgInfo, tac: TacticAttribute, n: Name, e: Expr) -> Declaration {
    Declaration::TypeSig(Box::new(TypeSig {
        info: i,
        tactic: tac,
        name: n,
        ty: Expr::Generalized(Box::new(e)),
    }))
}

/* -------------------------------------------------------------------------- */
/* Relevance                                                                  */
/* -------------------------------------------------------------------------- */

/// `makeIrrelevant`.
pub fn make_irrelevant<A: HasRange + ?Sized, B: LensRelevance>(a: &A, mut b: B) -> B {
    b.set_relevance(Relevance::Irrelevant(OriginIrrelevant::OIrrDot(a.range())));
    b
}

/// `makeShapeIrrelevant`.
pub fn make_shape_irrelevant<A: HasRange + ?Sized, B: LensRelevance>(a: &A, mut b: B) -> B {
    b.set_relevance(Relevance::ShapeIrrelevant(
        OriginShapeIrrelevant::OShIrrDotDot(a.range()),
    ));
    b
}

/// `defaultIrrelevantArg`.
pub fn default_irrelevant_arg<A: HasRange + ?Sized, B>(a: &A, b: B) -> Arg<B> {
    make_irrelevant(a, default_arg(b))
}

/// `defaultShapeIrrelevantArg`.
pub fn default_shape_irrelevant_arg<A: HasRange + ?Sized, B>(a: &A, b: B) -> Arg<B> {
    make_shape_irrelevant(a, default_arg(b))
}

/// `makeIrrelevantM`.
pub fn make_irrelevant_m<A: HasRange + ?Sized, B: LensRelevance>(
    ctx: &mut dyn ParseCtx,
    a: &A,
    b: B,
) -> ParseResult<B> {
    assert_pristine_relevance(ctx, a, &b)?;
    Ok(make_irrelevant(a, b))
}

/// `makeShapeIrrelevantM`.
pub fn make_shape_irrelevant_m<A: HasRange + ?Sized, B: LensRelevance>(
    ctx: &mut dyn ParseCtx,
    a: &A,
    b: B,
) -> ParseResult<B> {
    assert_pristine_relevance(ctx, a, &b)?;
    Ok(make_shape_irrelevant(a, b))
}

/// `assertPristineRelevance`.
pub fn assert_pristine_relevance<A: HasRange + ?Sized, B: LensRelevance>(
    ctx: &mut dyn ParseCtx,
    a: &A,
    b: &B,
) -> ParseResult<()> {
    if !b.get_relevance().null() {
        let r = a.range();
        return parse_error_range(ctx, &r, "Conflicting relevance information");
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Attributes                                                                 */
/* -------------------------------------------------------------------------- */

/// `toAttribute`: parse an attribute.  Unknown attributes cause a warning and
/// are ignored.
/// `rewAttribute`: the `@rewrite` attribute.
///
/// `rewrite` is a keyword, so it never reaches `ExprOrAttr` as an identifier
/// and needs its own production -- upstream `Parser.y:519` carries exactly
/// that comment.
pub fn rew_attribute(ctx: &mut dyn ParseCtx, r: Range) -> ParseResult<Option<Attr>> {
    let attr = Attr {
        range: r.clone(),
        name: "rewrite".into(),
        attr: Attribute::RewriteAttribute(RewriteAnn::IsRewrite(r)),
    };
    ctx.record_attribute(attr.clone());
    Ok(Some(attr))
}

pub fn to_attribute(ctx: &mut dyn ParseCtx, r: Range, e: &Expr) -> ParseResult<Option<Attr>> {
    let s = pretty_show(e);
    match expr_to_attribute(r.clone(), e, &s) {
        None => {
            ctx.parse_warning(ParseWarning::UnknownAttribute(r, s));
            Ok(None)
        }
        Some(a) => {
            let attr = Attr {
                range: r,
                name: s.into(),
                attr: a,
            };
            ctx.record_attribute(attr.clone());
            Ok(Some(attr))
        }
    }
}

/// `applyAttr`: apply one attribute to a thing (usually an `Arg`).
///
/// Fails if the attribute is already set in the thing to something other than
/// its default value.
pub fn apply_attr<A: LensAttribute>(ctx: &mut dyn ParseCtx, attr: &Attr, a: A) -> ParseResult<A> {
    match set_pristine_attribute(&attr.attr, a) {
        Some(a) => Ok(a),
        None => error_conflicting_attribute(ctx, attr),
    }
}

/// `applyAttrsDropTactic`: like [`apply_attrs`], but warns about and drops any
/// `@(tactic ...)` attribute.  `rattrs` is in reverse order.
pub fn apply_attrs_drop_tactic<A: LensAttribute>(
    ctx: &mut dyn ParseCtx,
    rattrs: &[Attr],
    arg: A,
) -> ParseResult<A> {
    let (tactics, attrs): (Vec<&Attr>, Vec<&Attr>) = rattrs.iter().partition(|a| is_tactic(a));
    if !tactics.is_empty() {
        let r = crate::position::fuse_ranges(tactics.iter().map(|a| a.range.clone()));
        ctx.parse_warning(ParseWarning::MisplacedAttributes(
            r,
            "Ignoring misplaced @(tactic ...) attribute".to_string(),
        ));
    }
    let attrs: Vec<Attr> = attrs.into_iter().cloned().collect();
    apply_attrs(ctx, &attrs, arg)
}

fn is_tactic(a: &Attr) -> bool {
    !is_tactic_attribute(&a.attr).is_empty()
}

/// `applyAttrs`: apply attributes to a thing (usually an `Arg`).
///
/// Expects a **reversed** list of attributes.  Fails if one of the attributes
/// is already set in the thing to something other than its default value.
pub fn apply_attrs<A: LensAttribute>(
    ctx: &mut dyn ParseCtx,
    rattrs: &[Attr],
    arg: A,
) -> ParseResult<A> {
    let attrs: Vec<&Attr> = rattrs.iter().rev().collect();
    check_for_unique_attribute(ctx, |a| is_quantity_attribute(a).is_some(), &attrs)?;
    check_for_unique_attribute(ctx, |a| is_relevance_attribute(a).is_some(), &attrs)?;
    check_for_unique_attribute(ctx, |a| !is_tactic_attribute(a).is_empty(), &attrs)?;
    let mut arg = arg;
    for a in attrs {
        arg = apply_attr(ctx, a, arg)?;
    }
    Ok(arg)
}

/// `applyAttrs1`.
pub fn apply_attrs1<A: LensAttribute>(
    ctx: &mut dyn ParseCtx,
    rattrs: &List1<Attr>,
    arg: A,
) -> ParseResult<A> {
    apply_attrs(ctx, rattrs.as_slice(), arg)
}

/// `setTacticAttr`: set the tactic attribute of a binder.
pub fn set_tactic_attr(as_: &[Attr], b: NamedArg<Binder>) -> NamedArg<Binder> {
    if as_.is_empty() {
        return b;
    }
    let t = get_tactic_attr(as_);
    if t.is_empty() {
        return b;
    }
    update_named_arg(
        |mut b: Binder| {
            b.name.tactic = t;
            b
        },
        b,
    )
}

/// `getTacticAttr`.
pub fn get_tactic_attr(as_: &[Attr]) -> TacticAttribute {
    TacticAttribute(have_tactic_attr(as_).map(Box::new))
}

/// `haveTacticAttr`: the tactic attribute, if present.
pub fn have_tactic_attr(as_: &[Attr]) -> Option<Ranged<Expr>> {
    // Borrow rather than cloning every attribute to find at most one: the
    // previous shape deep-cloned all N `Attribute`s (each tactic attribute
    // owns a boxed `Expr`) into a `Vec` just to take one element.
    let mut ts = as_.iter().filter_map(|a| match &a.attr {
        Attribute::TacticAttribute(t) => Some(&**t),
        _ => None,
    });
    let first = ts.next().cloned();
    // `checkForUniqueAttribute` has already rejected more than one.
    debug_assert!(
        ts.next().is_none(),
        "haveTacticAttr: multiple tactic attributes"
    );
    first
}

/// `checkForUniqueAttribute`: report a parse error if two attributes in the
/// list are of the same kind, and so present conflicting information.
pub fn check_for_unique_attribute(
    ctx: &mut dyn ParseCtx,
    p: impl Fn(&Attribute) -> bool,
    attrs: &[&Attr],
) -> ParseResult<()> {
    let p_attrs: Vec<&Attr> = attrs.iter().copied().filter(|a| p(&a.attr)).collect();
    if p_attrs.len() >= 2 {
        return error_conflicting_attributes(ctx, &p_attrs);
    }
    Ok(())
}

/// `errorConflictingAttribute`.
pub fn error_conflicting_attribute<T>(ctx: &mut dyn ParseCtx, a: &Attr) -> ParseResult<T> {
    let r = a.range.clone();
    parse_error_range(
        ctx,
        &r,
        format!("Conflicting attribute: {}", pretty_attr(a)),
    )
}

/// `errorConflictingAttributes`.  Precondition: the list is not empty.
pub fn error_conflicting_attributes<T>(ctx: &mut dyn ParseCtx, as_: &[&Attr]) -> ParseResult<T> {
    if let [a] = as_ {
        return error_conflicting_attribute(ctx, a);
    }
    let r = crate::position::fuse_ranges(as_.iter().map(|a| a.range.clone()));
    let names: Vec<String> = as_.iter().map(|a| pretty_attr(a)).collect();
    parse_error_range(
        ctx,
        &r,
        format!("Conflicting attributes: {}", names.join(" ")),
    )
}

/// `prettyAttr`.
pub fn pretty_attr(a: &Attr) -> String {
    format!("@{}", a.name)
}

/// `applyAttributes`: apply some attributes to some binders.
///
/// `attrs` can contain a `tactic` attribute.  If the attributes to be set are
/// not at their default value in `ai`, this fails.
pub fn apply_attributes(
    ctx: &mut dyn ParseCtx,
    attrs: &[Attr],
    ai: ArgInfo,
    bs: List1<NamedArg<Binder>>,
) -> ParseResult<List1<NamedArg<Binder>>> {
    let ai2 = apply_attrs(ctx, attrs, ai)?;
    Ok(bs.map(|mut b| {
        b.set_arg_info(ai2.clone());
        set_tactic_attr(attrs, b)
    }))
}

/* -------------------------------------------------------------------------- */
/* Brackets                                                                   */
/* -------------------------------------------------------------------------- */

/// The bracket operations the grammar needs from the parser state.
///
/// Upstream `openBracket` / `closeBracket` live in
/// `Agda.Syntax.Parser.Monad`, since they manipulate `parseBrackets`.
pub trait BracketCtx: ParseCtx {
    /// `openBracket`.
    fn open_bracket(&mut self, tok: &Token) -> ParseResult<Range>;
    /// `closeBracket`.
    fn close_bracket(&mut self, tok: &Token) -> ParseResult<Range>;
}

/// `unqualifyToken`: turn a `QualifiedToken` into a properly qualified name
/// and the range of its keyword.
///
/// If the qualified token is an opening bracket, this also calls
/// `openBracket`.
pub fn unqualify_token(
    ctx: &mut dyn BracketCtx,
    t: &QualifiedToken,
) -> ParseResult<(QName, Range)> {
    let q = mk_qname(ctx, &t.parts)?;
    let r = match t.token {
        QualifiableToken::QualOpenIdiom(u) => {
            ctx.open_bracket(&Token::TokSymbol(Sym::SymOpenIdiomBracket(u), t.keyword))?
        }
        _ => Range::interval(ctx.src_file(), t.keyword),
    };
    Ok((q, r))
}

/// `closeTwoBraces`: close a double brace from a pair of single closing
/// braces.
///
/// This implements the rule that the braces must be adjacent, and additionally
/// acts as `closeBracket`, generating the proper error if the opening braces
/// were Unicode.
pub fn close_two_braces(
    ctx: &mut dyn BracketCtx,
    i1: Interval,
    i2: Interval,
) -> ParseResult<Range> {
    if i2.end.pos - i1.start.pos > 2 {
        let r = Range::interval(ctx.src_file(), i2);
        return parse_error_range(ctx, &r, "Expecting '}}', found separated '}'s.");
    }
    // We call `closeBracket` with a fake token so as not to duplicate its
    // (hairy) mismatched-bracket logic.
    let ivl = Interval::new(i1.start, i2.end);
    ctx.close_bracket(&Token::TokSymbol(Sym::SymDoubleCloseBrace(false), ivl))
}

/* -------------------------------------------------------------------------- */
/* Small utilities                                                            */
/* -------------------------------------------------------------------------- */

/// `rawApp`: a flat application, which is *not* resolved into an operator
/// application here.  A one-element list is that element.
///
/// This is `Agda.Syntax.Concrete.rawApp`, repeated here only as a re-export so
/// that the grammar has one import to make.
pub use crate::concrete::raw_app;

/// `groupByEither`: group a list of `Either`s into runs.
pub fn group_by_either<A, B>(xs: Vec<Result<A, B>>) -> Vec<Result<Vec<A>, Vec<B>>> {
    let mut out: Vec<Result<Vec<A>, Vec<B>>> = Vec::new();
    for x in xs {
        match (x, out.last_mut()) {
            (Ok(a), Some(Ok(g))) => g.push(a),
            (Err(b), Some(Err(g))) => g.push(b),
            (Ok(a), _) => out.push(Ok(vec![a])),
            (Err(b), _) => out.push(Err(vec![b])),
        }
    }
    out
}

fn list1_from_slice(es: &[Expr]) -> List1<Expr> {
    List1::from_vec(es.to_vec()).expect("list1_from_slice: non-empty")
}

fn fuse_ranges3(a: &Range, b: &Range, c: &Range) -> Range {
    a.fuse(b).fuse(c)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alternating_rejects_two_holes() {
        let hole = NamePart::Hole;
        let id = NamePart::Id(intern("+"));
        assert!(alternating(&[hole, id, hole]));
        assert!(alternating(&[id, hole, id]));
        assert!(!alternating(&[hole, hole]));
        assert!(!alternating(&[id, hole, hole, id]));
    }

    #[test]
    fn group_by_either_makes_maximal_runs() {
        let xs: Vec<Result<i32, i32>> = vec![Ok(1), Ok(2), Err(3), Ok(4), Err(5), Err(6)];
        let gs = group_by_either(xs);
        assert_eq!(gs.len(), 4);
        assert_eq!(gs[0], Ok(vec![1, 2]));
        assert_eq!(gs[1], Err(vec![3]));
        assert_eq!(gs[2], Ok(vec![4]));
        assert_eq!(gs[3], Err(vec![5, 6]));
    }

    #[test]
    fn recover_layout_restores_newlines_and_indentation() {
        // Two pieces, the second on the next line, indented two columns past
        // the column of the first.
        let i1 = Interval::new(Position::new(1, 1, 3), Position::new(4, 1, 6));
        let i2 = Interval::new(Position::new(10, 2, 5), Position::new(13, 2, 8));
        let s = recover_layout(&[(i1, "abc".to_string()), (i2, "def".to_string())]);
        assert_eq!(s, "abc\n  def");
    }

    #[test]
    fn recover_layout_of_nothing_is_empty() {
        assert_eq!(recover_layout(&[]), "");
    }
}
