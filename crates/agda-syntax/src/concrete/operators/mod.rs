//! Mirrors `Agda.Syntax.Concrete.Operators`: the mixfix operator parser.
//!
//! Agda's grammar of expressions is not fixed.  The ordinary parser reads a
//! juxtaposition `e1 e2 .. en` as a flat [`Expr::RawApp`] without deciding
//! which of the `ei` are operators; this module builds a grammar out of the
//! fixity and `syntax` declarations that are in scope at that point and
//! re-parses the flat list into an [`Expr::OpApp`] tree.
//!
//! # The generated grammar
//!
//! Writing `↑` for "the parser one precedence level up", each precedence level
//! `l` contributes
//!
//! ```text
//! node(l)      ::= ↑ | nonAssoc | preRights | postLefts
//! nonAssoc     ::= ↑ op(infix, non-assoc) ↑
//! preRights    ::= preRight (preRights | ↑)
//! preRight     ::= op(prefix) | ↑ op(infix, right-assoc)
//! postLefts    ::= (postLefts | ↑) postLeft
//! postLeft     ::= op(postfix) | op(infix, left-assoc) ↑
//! ```
//!
//! and the whole expression parser is
//!
//! ```text
//! top          ::= node(l0) | node(unrelated_0) | node(unrelated_1) | ...
//! app          ::= nonfix nonfix*
//! nonfix       ::= atom | op(closed) | section
//! ```
//!
//! with `node(l0)` the lowest declared level, whose `↑` is the next level up,
//! and the topmost level's `↑` being `app`.  Two consequences fall out of this
//! shape and are worth stating because they surprise users:
//!
//! * `postLefts` is *left recursive*.  That is the whole reason
//!   [`monad`] implements Johnson's memoising parser rather than a
//!   backtracking one.
//! * at one level, prefix operators compose with prefix operators and postfix
//!   with postfix, but a prefix and a postfix operator of the *same* level
//!   cannot be mixed (`- n !` with both at level 20 has no parse), because
//!   `preRights` and `postLefts` are separate alternatives of `node(l)`.
//!
//! # Ambiguity
//!
//! The generated grammar is genuinely ambiguous — `if_then_` and
//! `if_then_else_` both match a prefix of `if x then if x then x else x` — and
//! Agda's contract is that it finds **every** parse and reports an error if
//! there is more than one.  Nothing in this module or in [`monad`] stops at the
//! first result; see the note on [`monad::St::memoise`] about subsumption
//! checking being deliberately absent.
//!
//! # Deviation from the Haskell original
//!
//! * The parser is not a value built from combinators; the grammar is reified
//!   as [`Grammar`] (a `Vec` of levels and a `Vec` of notation sections,
//!   referring to each other by index) and interpreted by the mutually
//!   recursive functions below.  See [`monad`] for why, and for the argument
//!   that the complexity behaviour is unchanged.
//! * Values are passed around as [`V<E>`] — an `Rc`-shared [`Val`], a *record
//!   of the expression to build* rather than the expression — so that
//!   forwarding a parsed subexpression through a continuation, storing it in
//!   the memo table, replaying it and making it an operand of a larger
//!   notation are all pointer copies.  [`Expr`] is a `Box`-tree, so building
//!   eagerly would copy each operand into its parent, and a result would cost
//!   its own size; since the parser produces a quadratic number of
//!   intermediate results on an `infixr` chain, that made the whole parse
//!   cubic.  [`Val`] restores upstream's sharing, and [`force`] does the
//!   building once, on the results that survive.  See [`Val`] for the
//!   measurements.
//! * Upstream's laziness means that when a parse is ambiguous only the two
//!   trees actually printed are built.  We build all of them, at [`force`].
//!   For a pathologically ambiguous input (`test/Fail/Issue3677.agda`) that is
//!   nine trees rather than two.
//! * `TypeError`/`ScopeM` live in the type checker, which does not depend on
//!   this crate.  The four errors this module raises are [`OperatorError`],
//!   wrapped in [`OperatorInformation`] exactly as upstream wraps them; the
//!   type checker should map them onto its own `TypeError` constructors.
//! * `Bench.billTo` (`billToParser`) is not ported; there is no benchmarking
//!   subsystem yet.
//! * `Agda.Utils.Trie` is not ported.  `partListsInExpr` is a
//!   `Trie NamePart ()` built by `Trie.everyPrefix` and only ever queried with
//!   `Trie.member`, i.e. it is exactly "the set of all prefixes of the name
//!   part lists occurring in the expression"; that set is stored directly.

pub mod monad;
pub mod parser;

use crate::abstract_syntax::name::{self as a, KindOfName};
use crate::common::{
    named_arg, no_placeholder, set_named_arg, DisplayLHS, MaybePlaceholder, NamedArg,
    PositionInName,
};
use crate::concrete::name::{Name, NamePart, QName};
use crate::concrete::pattern::{lhs_core_add_spine, pattern_app_view, pattern_qnames};
use crate::concrete::{Expr, LHSCore, LHSHead, LHSProj, List2, Pattern};
use crate::fixity::{Associativity, FixityLevel, PrecedenceLevel};
use crate::notation::{
    notation_kind, string_parts, NewNotation, Notation, NotationKind, NotationPart,
    NotationSection,
};
use agda_utils::{intern, List1, Symbol};

use monad::{Cont, MemoKey, Pos, PrecedenceKey, St};
use parser::{
    app, atom_p, mk_arg, mk_arg_v, op_p, placeholder, ExprView, Input, IsExpr, OpMatch,
    ParseSections, NK,
};

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* The interface to the scope                                                 */
/* -------------------------------------------------------------------------- */

/// Everything the operator parser needs to know about the scope.
///
/// This is the seam where `Agda.Syntax.Scope.Operator` will plug in.  Upstream,
/// `buildParsers` calls `getOperatorScope namesInExpr <$> getScope` to narrow
/// the scope to the names the expression could possibly mention, and then
/// `localNames` and `getDefinedNames` to read the narrowed scope; the three
/// methods here are those three operations, with the narrowing folded into each
/// (the `names_in_expr` argument) so that an implementation is free to cache it
/// or not.
///
/// `names_in_expr` is the set of every [`QName`] occurring in the expression
/// being parsed, including the name of the function whose left-hand side is
/// being parsed, if any.
pub trait NotationsInScope {
    /// `osHasOps . getOperatorScope`: does any name part of the expression
    /// occur in an operator or notation in scope?
    ///
    /// When this is false the expression can only be a plain application, and
    /// [`parse_application`] does not build a parser at all.
    fn has_operators(&self, names_in_expr: &BTreeSet<QName>) -> bool;

    /// `localNames`: all names in scope (first component) and all their
    /// operators/notations (second component).
    ///
    /// For `ExprKind::IsPattern NoDisplayLHS` only constructor-like names are
    /// returned, plus `top`.  The notations must already have had
    /// `useDefaultFixity` applied.
    fn local_names(
        &self,
        names_in_expr: &BTreeSet<QName>,
        kind: ExprKind,
        top: Option<&QName>,
    ) -> (Vec<QName>, Vec<NewNotation>);

    /// `getDefinedNames`: the notations of every name in scope whose
    /// [`KindOfName`] is one of `kinds`, grouped by name and merged with
    /// `mergeNotations`.
    fn defined_names(
        &self,
        names_in_expr: &BTreeSet<QName>,
        kinds: &[KindOfName],
    ) -> Vec<List1<NewNotation>>;

    /// `simpleNames` of `getOperatorScope`: the unqualified simple names among
    /// the operator scope's global names, then its local ones
    /// (`TypeChecking/Errors.hs`, `OperatorInformation`).
    fn simple_names_for_operators(&self, _names_in_expr: &BTreeSet<QName>) -> Vec<String> {
        Vec::new()
    }

    /// This scope with whatever the three methods above compute from
    /// `names_in_expr` computed once: `buildParsers` runs `getOperatorScope`
    /// once and hands the result to `buildParsersFromOperatorScope`
    /// (`Concrete/Operators.hs:541-546`).  `None`: nothing to share.
    fn prepare<'s>(&'s self, _names_in_expr: &BTreeSet<QName>) -> Option<Box<dyn NotationsInScope + 's>> {
        None
    }
}

/// Should expressions or patterns be parsed?
///
/// Deviation: `ExprKind` belongs to `Agda.Syntax.Common`, which has not grown
/// it yet (`DisplayLHS`, its argument, is already there).  It should move to
/// [`crate::common`] and this definition be deleted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprKind {
    IsExpr,
    IsPattern(DisplayLHS),
}

impl ExprKind {
    /// `isKindPattern`.
    pub fn is_pattern(self) -> bool {
        matches!(self, ExprKind::IsPattern(_))
    }
}

/// `conLikeNameKinds`, from `Agda.Syntax.Scope.Base`.
pub const CON_LIKE_NAME_KINDS: &[KindOfName] = &[
    KindOfName::ConName,
    KindOfName::CoConName,
    KindOfName::PatternSynName,
];

/// `defNameKinds`, from `Agda.Syntax.Scope.Base`.
pub const DEF_NAME_KINDS: &[KindOfName] = &[
    KindOfName::DataName,
    KindOfName::RecName,
    KindOfName::FunName,
    KindOfName::AxiomName,
    KindOfName::PrimName,
    KindOfName::OtherDefName,
];

/// The kinds `buildParsersFromOperatorScope` asks for when computing `cons`.
const CONS_KINDS: &[KindOfName] = &[
    KindOfName::ConName,
    KindOfName::CoConName,
    KindOfName::FldName,
    KindOfName::PatternSynName,
];

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// Are we parsing a left-hand side or a pattern synonym?  For error reporting
/// only.  `LHSOrPatSyn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LHSOrPatSyn {
    IsLHS,
    IsPatSyn,
}

/// The errors the operator parser raises.
///
/// Upstream these are constructors of `TypeError`; see the module deviation
/// note.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OperatorError {
    /// `NoParseForApplication`.
    NoParseForApplication(List2<Expr>),
    /// `AmbiguousParseForApplication`: the input, and at least two fully
    /// parenthesised parses.
    AmbiguousParseForApplication(List2<Expr>, List1<Expr>),
    /// `NoParseForLHS`: the offending subpatterns found while classifying the
    /// parses, and the pattern.
    NoParseForLHS(LHSOrPatSyn, Vec<Pattern>, Pattern),
    /// `AmbiguousParseForLHS`.
    AmbiguousParseForLHS(LHSOrPatSyn, Pattern, List2<Pattern>),
}

/// An [`OperatorError`] together with the grammar it was raised against.
///
/// `OperatorInformation` upstream, which prints the "Operators used in the
/// grammar:" table under the error proper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorInformation {
    /// All operators, notations and sections that were used to generate the
    /// grammar.
    pub sections: Vec<NotationSection<a::Name>>,
    pub error: OperatorError,
    /// `simpleNames` of the operator scope, for the "Identifiers used in the
    /// grammar that overlap with the operators" list; filled for
    /// `NoParseForApplication` only (see [`render_no_parse_for_application`]).
    pub simple_names: Vec<String>,
}

type Res<T> = Result<T, Box<OperatorInformation>>;

/// `prettyTCM (OperatorInformation sects (OpScope _ globals locals) err)` for
/// `err = NoParseForApplication es` (`TypeChecking/Errors.hs:1048,1171-1285`),
/// or `None` for any other operator error.
///
/// `simple_names` is `simpleNames` of the error's operator scope:
/// `mapMaybe (isSimpleName <=< isUnqualified) (Map.keys globals) ++
/// mapMaybe isSimpleName (keys locals)`.
///
/// The table is upstream's three `Boxes` columns.  Each section is one row
/// (the `strut` pads the first two columns to the height of the third), so the
/// words come out row by row exactly as below; the column padding is
/// whitespace.  Lines are separated by `\n` and padded with spaces so that the
/// layout is the same as well, up to the trailing-space trim (`rtrim`).
pub fn render_no_parse_for_application(
    info: &OperatorInformation,
    simple_names: &[String],
) -> Option<String> {
    let OperatorError::NoParseForApplication(es) = &info.error else {
        return None;
    };
    let raw = Expr::RawApp(crate::position::Range::None, Box::new(es.clone()));
    let head = format!("Could not parse the application {}", crate::common::pretty::pretty_show(&raw));
    // `fsep (pwords "Could not parse the application" ++ [pretty $ C.RawApp
    // noRange es])` (`Errors.hs:1048`) is a document: its regions are noted
    // for the line it lays out to ([`crate::common::pretty::note_annotations`]).
    // The table under it is `Boxes` text, which has none.
    {
        use crate::common::pretty::{fsep, pwords, AnnText, Pretty};
        let mut ws = pwords("Could not parse the application");
        ws.push(raw.pretty());
        let t = AnnText::of_doc(&fsep(ws));
        if t.text == head {
            crate::common::pretty::note_annotations(&t);
        }
    }
    render_operator_information(info, head, simple_names)
}

/// `prettyTCM (OperatorInformation sects (OpScope _ globals locals) err)`
/// (`TypeChecking/Errors.hs:1171`) for every operator error: `prettyTCM err`
/// (`Errors.hs:1048-1160`) and the grammar's table under it.
///
/// `NoParseForApplication`'s own line is kept as [`render_no_parse_for_application`]
/// has always printed it.
pub fn render_operator_error(info: &OperatorInformation) -> Option<String> {
    use crate::common::pretty::{fsep, nest, pwords, render, text, vcat, Doc, Pretty};
    let raw_app = |es: &List2<Expr>| Expr::RawApp(crate::position::Range::None, Box::new(es.clone()));
    let lhs_or_pat_syn = |l: &LHSOrPatSyn| {
        pwords(match l {
            LHSOrPatSyn::IsLHS => "left-hand side",
            LHSOrPatSyn::IsPatSyn => "pattern synonym right-hand side",
        })
    };
    let head: Doc = match &info.error {
        OperatorError::NoParseForApplication(_) => {
            return render_no_parse_for_application(info, &info.simple_names);
        }
        // ```haskell
        // AmbiguousParseForApplication es es' -> fsep (
        //   pwords "Don't know how to parse" ++ [pretty_es <> "."] ++
        //   pwords "Could mean any one of:"
        //   ) $$ nest 2 (vcat $ fmap pretty' es')
        // ```
        OperatorError::AmbiguousParseForApplication(es, alts) => {
            let d = raw_app(es).pretty();
            let r1 = render(&d);
            let mut ws = pwords("Don't know how to parse");
            ws.push(d.beside(text(".")));
            ws.extend(pwords("Could mean any one of:"));
            let alts: Vec<Doc> = alts
                .iter()
                .map(|e| {
                    let d2 = e.pretty();
                    if render(&d2) == r1 {
                        unambiguous(e)
                    } else {
                        d2
                    }
                })
                .collect();
            fsep(ws).above(nest(2, vcat(alts)))
        }
        // ```haskell
        // NoParseForLHS lhsOrPatSyn errs p -> vcat
        //   [ fsep $ pwords "Could not parse the" ++ prettyLhsOrPatSyn ++ [pretty p]
        //   , prettyErrs ]
        // prettyErrs = case errs of
        //   []     -> empty
        //   p0 : _ -> fsep $ pwords "Problematic expression:" ++ [pretty p0]
        // ```
        OperatorError::NoParseForLHS(l, errs, p) => {
            let mut ws = pwords("Could not parse the");
            ws.extend(lhs_or_pat_syn(l));
            ws.push(p.pretty());
            let mut lines = vec![fsep(ws)];
            if let Some(p0) = errs.first() {
                let mut ws = pwords("Problematic expression:");
                ws.push(p0.pretty());
                lines.push(fsep(ws));
            }
            vcat(lines)
        }
        // ```haskell
        // AmbiguousParseForLHS lhsOrPatSyn p ps -> do
        //   d <- pretty p
        //   vcat $
        //     [ fsep $ pwords "Don't know how to parse" ++ [pure d <> "."] ++
        //              pwords "Could mean any one of:" ]
        //     ++ map (nest 2 . pretty' d) (List2.toList ps)
        // ```
        OperatorError::AmbiguousParseForLHS(_, p, ps) => {
            let d = p.pretty();
            let r1 = render(&d);
            let mut ws = pwords("Don't know how to parse");
            ws.push(d.beside(text(".")));
            ws.extend(pwords("Could mean any one of:"));
            let mut lines = vec![fsep(ws)];
            for q in ps.iter() {
                let d2 = q.pretty();
                let d2 = if render(&d2) == r1 { unambiguous_p(q.clone()).pretty() } else { d2 };
                lines.push(nest(2, d2));
            }
            vcat(lines)
        }
    };
    render_operator_information(info, crate::common::pretty::render_noted(&head), &info.simple_names)
}

/// `unambiguous` of `AmbiguousParseForApplication` (`Errors.hs:1066`):
///
/// ```haskell
/// unambiguous e@(C.OpApp r op _ xs)
///   | all (isOrdinary . namedArg) xs =
///     pretty $ foldl (C.App r) (C.Ident op) $ (fmap . fmap . fmap) fromOrdinary xs
///   | any (isPlaceholder . namedArg) xs = pretty e <+> "(section)"
/// unambiguous e = pretty e
/// ```
fn unambiguous(e: &Expr) -> crate::common::pretty::Doc {
    use crate::common::MaybePlaceholder as MP;
    use crate::common::pretty::{text, Pretty};
    use crate::concrete::OpApp;
    if let Expr::OpApp(r, d) = e {
        let ordinary = |a: &crate::common::NamedArg<MP<OpApp<Expr>>>| {
            matches!(&a.thing.thing, MP::NoPlaceholder(_, OpApp::Ordinary(_)))
        };
        if d.args.iter().all(ordinary) {
            let mut acc = Expr::Ident(Box::new(d.name.clone()));
            for a in d.args.iter() {
                let a = a.clone().map(|n| {
                    n.map(|m| match m {
                        MP::NoPlaceholder(_, OpApp::Ordinary(x)) => x,
                        _ => unreachable!("checked: every argument is ordinary"),
                    })
                });
                acc = Expr::App(r.clone(), Box::new(crate::concrete::App { fun: acc, arg: a }));
            }
            return acc.pretty();
        }
        if d.args.iter().any(|a| matches!(&a.thing.thing, MP::Placeholder(_))) {
            return e.pretty().beside_sp(text("(section)"));
        }
    }
    e.pretty()
}

/// `unambiguousP` of `AmbiguousParseForLHS` (`Errors.hs:1160`): "the entire
/// pattern is shown, not just the ambiguous part, so we need to dig in order
/// to find the OpAppP's."
///
/// ```haskell
/// unambiguousP (C.AppP x y)         = C.AppP (unambiguousP x) $ (fmap.fmap) unambiguousP y
/// unambiguousP (C.HiddenP r x)      = C.HiddenP r $ fmap unambiguousP x
/// unambiguousP (C.InstanceP r x)    = C.InstanceP r $ fmap unambiguousP x
/// unambiguousP (C.ParenP r x)       = C.ParenP r $ unambiguousP x
/// unambiguousP (C.AsP r n x)        = C.AsP r n $ unambiguousP x
/// unambiguousP (C.OpAppP r op _ xs) = foldl C.AppP (C.IdentP True op) xs
/// unambiguousP e                    = e
/// ```
fn unambiguous_p(p: Pattern) -> Pattern {
    use crate::concrete::{AppP, AsP};
    match p {
        Pattern::AppP(a) => {
            let AppP { fun, arg } = *a;
            Pattern::AppP(Box::new(AppP { fun: unambiguous_p(fun), arg: arg.map(|n| n.map(unambiguous_p)) }))
        }
        Pattern::HiddenP(r, x) => Pattern::HiddenP(r, Box::new(x.map(unambiguous_p))),
        Pattern::InstanceP(r, x) => Pattern::InstanceP(r, Box::new(x.map(unambiguous_p))),
        Pattern::ParenP(r, x) => Pattern::ParenP(r, Box::new(unambiguous_p(*x))),
        Pattern::AsP(r, a) => {
            let AsP { name, pattern } = *a;
            Pattern::AsP(r, Box::new(AsP { name, pattern: unambiguous_p(pattern) }))
        }
        Pattern::OpAppP(_, o) => {
            let mut acc = Pattern::IdentP(true, Box::new(o.name.clone()));
            for x in o.args.iter() {
                acc = Pattern::AppP(Box::new(AppP { fun: acc, arg: x.clone() }));
            }
            acc
        }
        p => p,
    }
}

/// The part of `OperatorInformation`'s printer under the error proper:
///
/// ```haskell
/// prettyTCM err $+$ fsep (pwords "Operators used in the grammar:") $$ nest 2 …
/// ```
fn render_operator_information(info: &OperatorInformation, head: String, simple_names: &[String]) -> Option<String> {
    let mut out = format!("{head}\nOperators used in the grammar:");
    // `properSects = filter (not . closedWithoutHoles) sects`.
    // `trimLeft = dropWhile isAHole`, `trimRight = dropWhileEnd isAHole`.
    fn trim(ps: &[NotationPart], left: bool, right: bool) -> &[NotationPart] {
        let mut ps = ps;
        if left {
            let l = ps.iter().take_while(|p| p.is_a_hole()).count();
            ps = &ps[l..];
        }
        if right {
            let r = ps.iter().rev().take_while(|p| p.is_a_hole()).count();
            ps = &ps[..ps.len() - r];
        }
        ps
    }
    let trimmed = |s: &NotationSection<a::Name>| -> Vec<NotationPart> {
        let ps = &s.notation.notation;
        match s.kind {
            NotationKind::InfixNotation => trim(ps, true, true).to_vec(),
            NotationKind::PrefixNotation => trim(ps, false, true).to_vec(),
            NotationKind::PostfixNotation => trim(ps, true, false).to_vec(),
            _ => ps.clone(),
        }
    };
    // `closedWithoutHoles sect = sectKind sect == NonfixNotation && null
    // [ () | HolePart{} <- trimLeft $ trimRight $ notation (sectNotation sect) ]`.
    let proper: Vec<&NotationSection<a::Name>> = info
        .sections
        .iter()
        .filter(|s| {
            !(s.kind == NotationKind::NonfixNotation
                && !trim(&s.notation.notation, true, true)
                    .iter()
                    .any(|p| matches!(p, NotationPart::HolePart { .. })))
        })
        .collect();
    let mut rows: Vec<(String, [String; 3], Vec<String>)> = Vec::new();
    for s in &proper {
        let nota = &s.notation;
        // `qualifyFirstIdPart (foldr (\x s -> nameToRawName x ++ "." ++ s) ""
        // (init (qnameParts (notaName nota))))`, after `spacesBetweenAdjacentIds`.
        let parts = nota.name.qname_parts();
        let qual: String = parts.as_slice()[..parts.len() - 1]
            .iter()
            .map(|x| format!("{}.", x.to_raw_name()))
            .collect();
        let ps = trimmed(s);
        let mut text = String::new();
        let mut qualified = false;
        let mut prev_id = false;
        for p in &ps {
            match p {
                NotationPart::IdPart(x) => {
                    if prev_id {
                        text.push(' ');
                    }
                    if !qualified {
                        text.push_str(&qual);
                        qualified = true;
                    }
                    text.push_str(&x.thing.to_string());
                    prev_id = true;
                }
                _ => {
                    text.push('_');
                    prev_id = false;
                }
            }
        }
        let kind = match s.kind {
            NotationKind::PrefixNotation => "prefix",
            NotationKind::PostfixNotation => "postfix",
            NotationKind::NonfixNotation => "closed",
            NotationKind::InfixNotation => match nota.fixity.assoc {
                Associativity::NonAssoc => "infix",
                Associativity::LeftAssoc => "infixl",
                Associativity::RightAssoc => "infixr",
            },
            _ => return None,
        };
        let level = match &s.level {
            None => String::new(),
            Some(FixityLevel::Unrelated) => ", unrelated".to_owned(),
            Some(FixityLevel::Related(l)) => {
                format!(", level {}", agda_utils::float::to_string_without_dot_zero(l.0))
            }
        };
        let col2 = format!(
            "({kind} {}{}{level})",
            if nota.is_operator { "operator" } else { "notation" },
            if s.is_section { " section" } else { "" },
        );
        // `"[" <> vcat ([prettyName n <> "," | n <- names] ++ [prettyName name <> "]"])`.
        let ns: Vec<String> = nota
            .names
            .iter()
            .map(|n| format!("{} ({})", n.concrete, n.binding_site))
            .collect();
        let k = ns.len();
        let lines: Vec<String> = ns
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                let open = if i == 0 { "[" } else { " " };
                let close = if i + 1 == k { "]" } else { "," };
                format!("{open}{n}{close}")
            })
            .collect();
        rows.push((nota.name.to_string(), [text, col2, String::new()], lines));
    }
    // `sortBy (compare `on` prettyShow . notaName . sectNotation)`.
    rows.sort_by(|a, b| a.0.cmp(&b.0));
    if rows.is_empty() {
        out.push_str("\n  None");
    } else {
        let w1 = rows.iter().map(|r| r.1[0].chars().count()).max().unwrap_or(0);
        let w2 = rows.iter().map(|r| r.1[1].chars().count()).max().unwrap_or(0);
        for (_, cols, lines) in &rows {
            for (i, l) in lines.iter().enumerate() {
                let (c1, c2) = if i == 0 {
                    (cols[0].as_str(), cols[1].as_str())
                } else {
                    ("", "")
                };
                let line = format!(
                    "{c1}{} {c2}{} {l}",
                    " ".repeat(w1 - c1.chars().count()),
                    " ".repeat(w2 - c2.chars().count())
                );
                out.push_str("\n  ");
                out.push_str(line.trim_end());
            }
        }
    }
    // `relevantSimpleNames = sort $ filter (hasElem operatorParts) simpleNames`.
    let op_parts: BTreeSet<String> = proper
        .iter()
        .flat_map(|s| string_parts(&s.notation.notation))
        .map(|x| x.to_string())
        .collect();
    let mut relevant: Vec<&String> = simple_names.iter().filter(|x| op_parts.contains(*x)).collect();
    relevant.sort();
    if !relevant.is_empty() {
        out.push_str("\nIdentifiers used in the grammar that overlap with the operators:\n  ");
        out.push_str(&relevant.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" "));
    }
    Some(out)
}

/* -------------------------------------------------------------------------- */
/* The reified grammar                                                        */
/* -------------------------------------------------------------------------- */

/// Which parser plays the role of "an expression of higher precedence".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Higher {
    /// One of [`Grammar::levels`].
    Level(usize),
    /// `pApp`.
    App,
}

/// One `mkP` call: a single precedence level of the grammar.
#[derive(Debug)]
struct Level {
    /// Memoisation key, `RightPK l` for a declared level and `LeftPK k` for the
    /// `k`th operator of unrelated precedence.
    key: PrecedenceKey,
    higher: Higher,
    /// Is `higher` one of the alternatives of this level?
    include_higher: bool,
    /// `filter (isInfix NonAssoc) ops`.
    non_assoc: Vec<usize>,
    /// `filter isPrefix ops`, the first half of `preRight`.
    pre_prefix: Vec<usize>,
    /// `filter (isInfix RightAssoc) ops`, the second half of `preRight`.
    pre_infix: Vec<usize>,
    /// `filter isPostfix ops`, the first half of `postLeft`.
    post_postfix: Vec<usize>,
    /// `filter (isInfix LeftAssoc) ops`, the second half of `postLeft`.
    post_infix: Vec<usize>,
}

impl Level {
    fn has_pre_right(&self) -> bool {
        !(self.pre_prefix.is_empty() && self.pre_infix.is_empty())
    }
    fn has_post_left(&self) -> bool {
        !(self.post_postfix.is_empty() && self.post_infix.is_empty())
    }
}

/// The interned renderings of one `IdPart` of a notation: qualified by the
/// notation's module prefix (which only the first identifier part gets), and
/// bare.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PartSym {
    pub qualified: Symbol,
    pub bare: Symbol,
}

/// Everything `opP` needs about one notation section, precomputed.
#[derive(Debug)]
pub(crate) struct SectInfo {
    /// `notaName`.
    pub name: QName,
    /// `notaNames`.
    pub names: List1<a::Name>,
    /// `notaIsOperator`.
    pub is_operator: bool,
    /// `notationKind (notation n)`: the kind of the *underlying* notation, not
    /// of the section.
    pub kind: NotationKind,
    /// `withoutExternalHoles`: the notation with its leading and trailing
    /// normal holes removed.
    pub body: Vec<NotationPart>,
    /// Index-aligned with `body`; only meaningful at `IdPart` positions.
    pub body_parts: Vec<PartSym>,
    /// The single leading hole, if the notation has one.
    pub leading_hole: Option<NamedArg<crate::common::Ranged<usize>>>,
    /// The single trailing hole, if the notation has one.
    pub trailing_hole: Option<NamedArg<crate::common::Ranged<usize>>>,
    /// `lastHole`: the largest hole number, or `-1` if there are none.
    pub last_hole: isize,
    /// `isOp && parseSections == ParseSections`: may the internal holes of this
    /// notation be written as `_`?
    pub split_holes: bool,
}

/// The reified grammar.  Upstream's `InternalParsers`, defunctionalised.
#[derive(Debug)]
pub(crate) struct Grammar {
    pub sections: Vec<SectInfo>,
    levels: Vec<Level>,
    /// The alternatives of `pTop`.
    top: Vec<Higher>,
    /// `nonWithSections`: the alternatives of `pNonfix` besides `pAtom`.
    nonfix: Vec<usize>,
    atom: AtomTest,
}

/// `isAtom`.
#[derive(Debug, Default)]
struct AtomTest {
    kind_is_pattern: bool,
    con_parts: BTreeSet<QName>,
    con_names: BTreeSet<QName>,
    all_parts: BTreeSet<QName>,
    all_names: BTreeSet<QName>,
}

impl AtomTest {
    /// If a string is a part of a notation, it cannot be used as an identifier,
    /// unless it is also used as an identifier.  See Agda issue #307.
    fn is_atom(&self, x: &QName) -> bool {
        if self.kind_is_pattern && !x.is_qualified() {
            !self.con_parts.contains(x) || self.con_names.contains(x)
        } else {
            !self.all_parts.contains(x) || self.all_names.contains(x)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The run-time context                                                       */
/* -------------------------------------------------------------------------- */

/// One way of parsing a prefix of the input — *not yet built*.
///
/// # Why this is not just the expression
///
/// Upstream's parser stores `e` itself in the memo table, and building
/// `x ∷ rest` costs one thunk because Haskell *shares* `rest`: the new node
/// points at the old one.  `Expr` is a `Box` tree, so the same construction in
/// Rust has to copy `rest`, at a cost proportional to its size.
///
/// That difference is not a constant factor.  In an `infixr` chain of `n`
/// operands, `preRights` is entered at every one of the `n` positions and has
/// `Θ(n - i)` distinct parses at position `i`, each of size `Θ(n - i)` — so
/// copying every result as it is produced is `Θ(n³)`, and `Succeed/Issue1108.agda`
/// (`n = 3803`) does not finish.  Upstream is `Θ(n²)` *thunks*, and most of
/// them are never forced.
///
/// `Val` restores that: a result is an `Rc`-shared DAG node recording the
/// build that has not been performed, so producing one is `O(1)` and sharing
/// a sub-result is an `Rc` bump.  [`force`] performs the build, and is called
/// only on the results that reach the end of the input — which is exactly
/// which thunks Haskell forces.  The values built are identical, so the
/// parses, their order and the ambiguity count are all unchanged.
#[derive(Debug)]
pub(crate) enum Val<E> {
    /// A token taken straight from the input: `pAtom`, and nothing else.
    ///
    /// Shared with the input token stream ([`parser::Tok`]), so producing one
    /// is a refcount bump rather than a copy of whatever the token happens to
    /// contain — which, for the last operand of a nested application, is the
    /// whole rest of the expression.
    Done(Rc<E>),
    /// A deferred [`OpMatch::build`].
    Op {
        /// Index into [`Grammar::sections`].
        sect: usize,
        kind: NK,
        m: OpMatch<Rc<Val<E>>>,
        /// The outer operand on the left, for [`NK::In`] and [`NK::Post`].
        left: Option<MaybePlaceholder<Rc<Val<E>>>>,
        /// The outer operand on the right, for [`NK::In`] and [`NK::Pre`].
        right: Option<MaybePlaceholder<Rc<Val<E>>>>,
    },
    /// A deferred `appP` fold: `List.foldl' app head args`.
    App {
        head: Rc<Val<E>>,
        args: Rc<ArgList<Rc<Val<E>>>>,
    },
    /// A deferred chain of `preRight` applications, `f_0 (f_1 (… (f_m y)))`
    /// with `fs = [f_m, …, f_0]`.  See [`PreRightList`].
    PreRights {
        fs: Rc<PreRightList<E>>,
        y: Rc<Val<E>>,
    },
}

/// Memoised values.  See the module deviation note on `Rc`, and [`Val`].
pub(crate) type V<E> = Rc<Val<E>>;

/// Perform the deferred builds.
///
/// Deliberately *not* memoised: a `Val` reached twice from one surviving
/// result would be built twice.  That cannot happen — the DAG under a single
/// parse is a tree, because each operand slot is filled by exactly one
/// sub-parse — and the alternative (an interior mutable cache) would cost a
/// cell per node for nothing.
///
/// Recurses as deep as the result is tall; the pipeline already runs the
/// parser on a large stack for the recursive-descent parser's sake, and
/// `Expr`'s own `Drop` recurses just as far.
pub(crate) fn force<E: IsExpr>(g: &Grammar, v: V<E>) -> E {
    // Taken by value, so that the last reference to a node can be *moved*
    // into the answer rather than copied.  That matters for `Val::Done`: its
    // payload is an input token, and an input token can be the entire rest of
    // the expression (`f t (f t (…))`).  Copying it here, once per nesting
    // level, is what made `test/Succeed/Issue1108-2.agda` quadratic.
    //
    // A node that is still shared is copied *shallowly* -- every field is an
    // `Rc` -- which happens only when the parse was ambiguous and two surviving
    // results have a sub-parse in common.  The DAG under a *single* result is a
    // tree (each operand slot is filled by exactly one sub-parse), so in the
    // unambiguous case every `try_unwrap` below succeeds.
    let v = Rc::try_unwrap(v).unwrap_or_else(|rc| rc.shallow_clone());
    match v {
        Val::Done(e) => Rc::try_unwrap(e).unwrap_or_else(|rc| (*rc).clone()),
        Val::Op {
            sect,
            kind,
            m,
            left,
            right,
        } => {
            let m = m.map_operands(|x| force(g, x));
            let outer = |o: Option<MaybePlaceholder<V<E>>>| {
                o.map(|x| match x {
                    MaybePlaceholder::Placeholder(p) => MaybePlaceholder::Placeholder(p),
                    MaybePlaceholder::NoPlaceholder(s, v) => {
                        MaybePlaceholder::NoPlaceholder(s, force(g, v))
                    }
                })
            };
            m.build(&g.sections[sect], kind, outer(left), outer(right))
        }
        Val::App { head, args } => {
            let xs = args.to_vec();
            // The cons cells are shared between alternative parses, so
            // `to_vec` copies the handles rather than consuming the spine.
            // Releasing the spine here is what makes those handles unique, and
            // so what lets `force` below move each argument instead of copying
            // it.
            drop(args);
            let mut acc = force(g, head);
            for x in xs {
                acc = app(acc, crate::common::update_named_arg(|v| force(g, v), x));
            }
            acc
        }
        // Rebuild exactly the `Val::Op` spine the wrapped continuations used to
        // build eagerly, innermost first, and force that.  Done once, for the
        // one result that reached the end of the input.
        Val::PreRights { fs, y } => {
            let mut v: V<E> = y;
            for f in fs.iter() {
                v = Rc::new(f.clone().apply_right(v));
            }
            // As in the `App` arm: the list is shared between parses, so the
            // spine just built holds copies of its operand handles.  Release
            // the list before forcing, so they are unique.
            drop(fs);
            force(g, v)
        }
    }
}

impl<E> Val<E> {
    /// Copy the node itself, sharing everything under it.
    ///
    /// Hand-written rather than `#[derive(Clone)]` on purpose: a derive would
    /// pick up an `E: Clone` bound and invite someone to make the `Done` arm
    /// deep later, which is exactly the copy this representation exists to
    /// avoid.  Every arm below is a fixed number of refcount bumps.
    fn shallow_clone(&self) -> Val<E> {
        match self {
            Val::Done(e) => Val::Done(Rc::clone(e)),
            Val::Op {
                sect,
                kind,
                m,
                left,
                right,
            } => Val::Op {
                sect: *sect,
                kind: *kind,
                m: m.clone(),
                left: left.clone(),
                right: right.clone(),
            },
            Val::App { head, args } => Val::App {
                head: Rc::clone(head),
                args: Rc::clone(args),
            },
            Val::PreRights { fs, y } => Val::PreRights {
                fs: Rc::clone(fs),
                y: Rc::clone(y),
            },
        }
    }
}

/// [`force`] on one argument of an application.
fn force_arg<E: IsExpr>(g: &Grammar, a: NamedArg<V<E>>) -> NamedArg<E> {
    crate::common::update_named_arg(|v| force(g, v), a)
}
/// The parser state.
pub(crate) type S<E> = St<Run<E>, V<E>>;
/// A continuation consuming a `T`.
pub(crate) type K<E, T> = Cont<Run<E>, V<E>, T>;

/// The read-only context of one parse: the grammar and the tokenised input.
pub(crate) struct Run<E: IsExpr> {
    pub g: Rc<Grammar>,
    pub input: Input<E>,
}

/* -------------------------------------------------------------------------- */
/* The interpreter                                                            */
/* -------------------------------------------------------------------------- */

/// An operator that has been parsed but is still missing one operand.
///
/// This is what upstream's `preRight`/`postLeft` parsers return as a function
/// `MaybePlaceholder e -> e`; see the deviation note on
/// [`parser::op_p`](parser::op_p).
#[derive(Clone, Debug)]
struct Partial<E> {
    sect: usize,
    kind: NK,
    /// The operand that *is* known: the left one for a `preRight`, the right
    /// one for a `postLeft`.  `None` for a genuine prefix/postfix operator.
    other: Option<MaybePlaceholder<V<E>>>,
    m: OpMatch<V<E>>,
}

impl<E: IsExpr> Partial<E> {
    /// Supply the missing operand on the right (`preRight`).
    fn apply_right(self, y: V<E>) -> Val<E> {
        let Partial {
            sect,
            kind,
            other,
            m,
        } = self;
        Val::Op {
            sect,
            kind,
            m,
            left: other,
            right: Some(no_placeholder(y)),
        }
    }

    /// Supply the missing operand on the left (`postLeft`).
    fn apply_left(self, x: V<E>) -> Val<E> {
        let Partial {
            sect,
            kind,
            other,
            m,
        } = self;
        Val::Op {
            sect,
            kind,
            m,
            left: Some(no_placeholder(x)),
            right: other,
        }
    }
}

/// `pTop`.
pub(crate) fn p_top<E: IsExpr + 'static>(run: &Run<E>, st: &mut S<E>, pos: Pos, k: K<E, V<E>>) {
    st.memoise(run, MemoKey::TopK, pos, k, |run, st, pos, k| {
        for i in 0..run.g.top.len() {
            let alt = run.g.top[i];
            p_higher(run, st, alt, pos, k.clone());
        }
    })
}

fn p_higher<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    h: Higher,
    pos: Pos,
    k: K<E, V<E>>,
) {
    match h {
        Higher::App => p_app(run, st, pos, k),
        Higher::Level(i) => p_level(run, st, i, pos, k),
    }
}

/// `mkP`: one precedence level.
fn p_level<E: IsExpr + 'static>(run: &Run<E>, st: &mut S<E>, i: usize, pos: Pos, k: K<E, V<E>>) {
    let key = run.g.levels[i].key;
    st.memoise(run, MemoKey::NodeK(key), pos, k, move |run, st, pos, k| {
        let lv = &run.g.levels[i];
        if lv.include_higher {
            p_higher(run, st, lv.higher, pos, k.clone());
        }
        if !lv.non_assoc.is_empty() {
            p_non_assoc(run, st, i, pos, k.clone());
        }
        if lv.has_pre_right() {
            p_pre_rights(run, st, i, pos, k.clone());
        }
        if lv.has_post_left() {
            p_post_lefts(run, st, i, pos, k);
        }
    })
}

/// `nonAssoc = (\x f y -> f x y) <$> higher <*> choiceIn ops <*> higher`.
fn p_non_assoc<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    k: K<E, V<E>>,
) {
    let higher = run.g.levels[i].higher;
    p_higher(
        run,
        st,
        higher,
        pos,
        Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, x: &V<E>| {
            for j in 0..run.g.levels[i].non_assoc.len() {
                let sect = run.g.levels[i].non_assoc[j];
                let x = x.clone();
                let k = k.clone();
                op_p(
                    run,
                    st,
                    sect,
                    p1,
                    Rc::new(move |run: &Run<E>, st: &mut S<E>, p2, m: &OpMatch<V<E>>| {
                        let x = x.clone();
                        let m = m.clone();
                        let k = k.clone();
                        p_higher(
                            run,
                            st,
                            higher,
                            p2,
                            Rc::new(move |run: &Run<E>, st: &mut S<E>, p3, y: &V<E>| {
                                let e = Val::Op {
                                    sect,
                                    kind: NK::In,
                                    m: m.clone(),
                                    left: Some(no_placeholder(x.clone())),
                                    right: Some(no_placeholder(y.clone())),
                                };
                                k(run, st, p3, &Rc::new(e));
                            }),
                        );
                    }),
                );
            }
        }),
    );
}

/// `preRights = preRight <*> (noPlaceholder <$> (preRights <|> higher))`.
///
/// Not memoised: upstream uses `memoiseIfPrinting`, which is the identity when
/// parsing.  Termination is not at risk because `preRight` consumes at least
/// one token (a notation always has at least one identifier part).
fn p_pre_rights<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    k: K<E, V<E>>,
) {
    p_pre_rights_acc(run, st, i, pos, None, k)
}

/// The `preRight`s parsed so far on one `preRights` path, innermost first.
///
/// # Deviation from the Haskell original
///
/// `preRights` is `preRight <*> (preRights <|> higher)`, and the natural CPS
/// reading — the one this module had — wraps the continuation once per
/// iteration: level `j` calls `\p y -> k_{j-1} p (f_j y)`.  Delivering one
/// result to the innermost level then walks all `j` wrappers and allocates a
/// `Val` at each.  `preRights` is deliberately *not* memoised (upstream's
/// `memoiseIfPrinting` is the identity when parsing), so every suffix position
/// starts its own walk, and an `n`-element right-associative chain invoked the
/// wrapper `n(n-1)` times — measured exactly: 3 998 000 for `n = 2000` — and
/// retained a freshly built, unshared `Val` spine per suffix.
///
/// Carrying the parsed `preRight`s in a shared list instead, and applying them
/// once in [`force`], calls `k` directly and keeps one cons cell per level.
/// The same parses are produced in the same order: level `j`'s list is level
/// `j-1`'s with `f_j` on the front, and folding it from the front over the
/// operand rebuilds exactly `f_0 (f_1 (… (f_m y)))`, which is the value the
/// wrapper chain computed.
#[derive(Debug)]
pub(crate) struct PreRightList<E> {
    /// The innermost `preRight` of this path.
    f: Partial<E>,
    /// The ones outside it, shared with every longer path through this point.
    rest: Option<Rc<PreRightList<E>>>,
}

impl<E> PreRightList<E> {
    /// The operators, innermost first.
    fn iter(&self) -> impl Iterator<Item = &Partial<E>> {
        let mut cur = Some(self);
        std::iter::from_fn(move || {
            let n = cur?;
            cur = n.rest.as_deref();
            Some(&n.f)
        })
    }
}

impl<E> Drop for PreRightList<E> {
    /// Unlink iteratively: the list is as long as the chain is deep.
    fn drop(&mut self) {
        let mut cur = self.rest.take();
        while let Some(rc) = cur {
            match Rc::try_unwrap(rc) {
                Ok(mut n) => cur = n.rest.take(),
                // Shared: the other holders keep the tail alive.
                Err(_) => break,
            }
        }
    }
}

fn p_pre_rights_acc<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    acc: Option<Rc<PreRightList<E>>>,
    k: K<E, V<E>>,
) {
    p_pre_right(
        run,
        st,
        i,
        pos,
        Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, f: &Partial<E>| {
            let acc = Rc::new(PreRightList { f: f.clone(), rest: acc.clone() });
            p_pre_rights_acc(run, st, i, p1, Some(acc.clone()), k.clone());
            let higher = run.g.levels[i].higher;
            let (acc, k) = (acc.clone(), k.clone());
            p_higher(
                run,
                st,
                higher,
                p1,
                Rc::new(move |run: &Run<E>, st: &mut S<E>, p2, y: &V<E>| {
                    let e = Val::PreRights {
                        fs: acc.clone(),
                        y: y.clone(),
                    };
                    k(run, st, p2, &Rc::new(e));
                }),
            );
        }),
    );
}

/// `preRight = choicePre prefixOps <|> ((\x f -> f x) <$> higher <*> choiceIn rightAssocOps)`.
fn p_pre_right<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    k: K<E, Partial<E>>,
) {
    // choicePre
    for j in 0..run.g.levels[i].pre_prefix.len() {
        let sect = run.g.levels[i].pre_prefix[j];
        let kind = run.g.sections[sect].kind;
        let k = k.clone();
        if kind == NotationKind::InfixNotation || kind == NotationKind::PostfixNotation {
            // flip ($) <$> placeholder Beginning <*> opP n In
            if placeholder(&run.input, pos, PositionInName::Beginning) {
                op_p(
                    run,
                    st,
                    sect,
                    pos + 1,
                    Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                        k(
                            run,
                            st,
                            p,
                            &Partial {
                                sect,
                                kind: NK::In,
                                other: Some(MaybePlaceholder::Placeholder(
                                    PositionInName::Beginning,
                                )),
                                m: m.clone(),
                            },
                        )
                    }),
                );
            }
        } else {
            op_p(
                run,
                st,
                sect,
                pos,
                Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                    k(
                        run,
                        st,
                        p,
                        &Partial {
                            sect,
                            kind: NK::Pre,
                            other: None,
                            m: m.clone(),
                        },
                    )
                }),
            );
        }
    }
    // higher <**> choiceIn rightAssocOps
    if !run.g.levels[i].pre_infix.is_empty() {
        let higher = run.g.levels[i].higher;
        p_higher(
            run,
            st,
            higher,
            pos,
            Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, x: &V<E>| {
                for j in 0..run.g.levels[i].pre_infix.len() {
                    let sect = run.g.levels[i].pre_infix[j];
                    let x = x.clone();
                    let k = k.clone();
                    op_p(
                        run,
                        st,
                        sect,
                        p1,
                        Rc::new(move |run: &Run<E>, st: &mut S<E>, p2, m: &OpMatch<V<E>>| {
                            k(
                                run,
                                st,
                                p2,
                                &Partial {
                                    sect,
                                    kind: NK::In,
                                    other: Some(no_placeholder(x.clone())),
                                    m: m.clone(),
                                },
                            )
                        }),
                    );
                }
            }),
        );
    }
}

/// `postLefts = (noPlaceholder <$> (postLefts <|> higher)) <**> postLeft`.
///
/// Left recursive; memoised, which is what makes it terminate.
fn p_post_lefts<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    k: K<E, V<E>>,
) {
    let key = run.g.levels[i].key;
    st.memoise(
        run,
        MemoKey::PostLeftsK(key),
        pos,
        k,
        move |run, st, pos, k| {
            let cont: K<E, V<E>> =
                Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, x: &V<E>| {
                    let x = x.clone();
                    let k = k.clone();
                    p_post_left(
                        run,
                        st,
                        i,
                        p1,
                        Rc::new(move |run: &Run<E>, st: &mut S<E>, p2, f: &Partial<E>| {
                            let e = f.clone().apply_left(x.clone());
                            k(run, st, p2, &Rc::new(e));
                        }),
                    );
                });
            p_post_lefts(run, st, i, pos, cont.clone());
            let higher = run.g.levels[i].higher;
            p_higher(run, st, higher, pos, cont);
        },
    );
}

/// `postLeft = choicePost postfixOps <|> (flip <$> choiceIn leftAssocOps <*> higher)`.
fn p_post_left<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    i: usize,
    pos: Pos,
    k: K<E, Partial<E>>,
) {
    // choicePost
    for j in 0..run.g.levels[i].post_postfix.len() {
        let sect = run.g.levels[i].post_postfix[j];
        let kind = run.g.sections[sect].kind;
        let k = k.clone();
        if kind == NotationKind::InfixNotation || kind == NotationKind::PrefixNotation {
            // flip <$> opP n In <*> placeholder End
            op_p(
                run,
                st,
                sect,
                pos,
                Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                    if placeholder(&run.input, p, PositionInName::End) {
                        k(
                            run,
                            st,
                            p + 1,
                            &Partial {
                                sect,
                                kind: NK::In,
                                other: Some(MaybePlaceholder::Placeholder(PositionInName::End)),
                                m: m.clone(),
                            },
                        )
                    }
                }),
            );
        } else {
            op_p(
                run,
                st,
                sect,
                pos,
                Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                    k(
                        run,
                        st,
                        p,
                        &Partial {
                            sect,
                            kind: NK::Post,
                            other: None,
                            m: m.clone(),
                        },
                    )
                }),
            );
        }
    }
    // choiceIn leftAssocOps <**> higher
    for j in 0..run.g.levels[i].post_infix.len() {
        let sect = run.g.levels[i].post_infix[j];
        let higher = run.g.levels[i].higher;
        let k = k.clone();
        op_p(
            run,
            st,
            sect,
            pos,
            Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, m: &OpMatch<V<E>>| {
                let m = m.clone();
                let k = k.clone();
                p_higher(
                    run,
                    st,
                    higher,
                    p1,
                    Rc::new(move |run: &Run<E>, st: &mut S<E>, p2, y: &V<E>| {
                        k(
                            run,
                            st,
                            p2,
                            &Partial {
                                sect,
                                kind: NK::In,
                                other: Some(no_placeholder(y.clone())),
                                m: m.clone(),
                            },
                        )
                    }),
                );
            }),
        );
    }
}

/// A persistent, reversed list of arguments.
///
/// Deviation: `argsP` is `many (mkArg <$> p)` and `appP` folds the resulting
/// list.  Folding incrementally would rebuild the accumulated application at
/// every step; keeping the arguments in a shared cons list and folding once,
/// in [`force`], costs one `Rc` bump per argument instead.
#[derive(Debug)]
pub(crate) enum ArgList<E> {
    Nil,
    Cons(NamedArg<E>, Rc<ArgList<E>>),
}

impl<E: Clone> ArgList<E> {
    /// The arguments in the order they were written.
    fn to_vec(&self) -> Vec<NamedArg<E>> {
        let mut v = Vec::new();
        let mut cur = self;
        while let ArgList::Cons(x, next) = cur {
            v.push(x.clone());
            cur = next;
        }
        v.reverse();
        v
    }
}

/// `pApp = memoise AppK $ appP (pNonfix p) (pArgs p)`.
fn p_app<E: IsExpr + 'static>(run: &Run<E>, st: &mut S<E>, pos: Pos, k: K<E, V<E>>) {
    st.memoise(run, MemoKey::AppK, pos, k, |run, st, pos, k| {
        p_nonfix(
            run,
            st,
            pos,
            Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, e: &V<E>| {
                let e = e.clone();
                let k = k.clone();
                p_args(
                    run,
                    st,
                    p1,
                    Rc::new(ArgList::Nil),
                    Rc::new(
                        move |run: &Run<E>, st: &mut S<E>, p2, args: &Rc<ArgList<V<E>>>| {
                            let acc = Val::App {
                                head: e.clone(),
                                args: args.clone(),
                            };
                            k(run, st, p2, &Rc::new(acc));
                        },
                    ),
                );
            }),
        );
    })
}

/// `pArgs = argsP (pNonfix p)`, i.e. `many (mkArg <$> pNonfix)`.
///
/// `many p = some p <|> pure []`, so the "one more argument" alternative comes
/// first and the results are longest-first, as upstream.
pub(crate) fn p_args<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    pos: Pos,
    acc: Rc<ArgList<V<E>>>,
    k: K<E, Rc<ArgList<V<E>>>>,
) {
    let acc2 = acc.clone();
    let k2 = k.clone();
    p_nonfix(
        run,
        st,
        pos,
        Rc::new(move |run: &Run<E>, st: &mut S<E>, p1, e: &V<E>| {
            let next = Rc::new(ArgList::Cons(mk_arg_v(e), acc2.clone()));
            p_args(run, st, p1, next, k2.clone());
        }),
    );
    k(run, st, pos, &acc);
}

/// `pNonfix = memoise NonfixK $ asum (pAtom : map (...) nonWithSections)`.
fn p_nonfix<E: IsExpr + 'static>(run: &Run<E>, st: &mut S<E>, pos: Pos, k: K<E, V<E>>) {
    st.memoise(run, MemoKey::NonfixK, pos, k, |run, st, pos, k| {
        // pAtom
        if let Some(e) = atom_p(&run.input, pos, &|x| run.g.atom.is_atom(x)) {
            let e = Rc::new(Val::Done(Rc::clone(e)));
            k(run, st, pos + 1, &e);
        }
        for j in 0..run.g.nonfix.len() {
            let sect = run.g.nonfix[j];
            let k = k.clone();
            match run.g.sections[sect].kind {
                NotationKind::InfixNotation => {
                    // flip ($) <$> placeholder Beginning <*> inner In <*> placeholder End
                    if placeholder(&run.input, pos, PositionInName::Beginning) {
                        op_p(
                            run,
                            st,
                            sect,
                            pos + 1,
                            Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                                if placeholder(&run.input, p, PositionInName::End) {
                                    let e = Val::Op {
                                        sect,
                                        kind: NK::In,
                                        m: m.clone(),
                                        left: Some(MaybePlaceholder::Placeholder(
                                            PositionInName::Beginning,
                                        )),
                                        right: Some(MaybePlaceholder::Placeholder(
                                            PositionInName::End,
                                        )),
                                    };
                                    k(run, st, p + 1, &Rc::new(e));
                                }
                            }),
                        );
                    }
                }
                NotationKind::PrefixNotation => {
                    // inner Pre <*> placeholder End
                    op_p(
                        run,
                        st,
                        sect,
                        pos,
                        Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                            if placeholder(&run.input, p, PositionInName::End) {
                                let e = Val::Op {
                                    sect,
                                    kind: NK::Pre,
                                    m: m.clone(),
                                    left: None,
                                    right: Some(MaybePlaceholder::Placeholder(
                                        PositionInName::End,
                                    )),
                                };
                                k(run, st, p + 1, &Rc::new(e));
                            }
                        }),
                    );
                }
                NotationKind::PostfixNotation => {
                    // flip ($) <$> placeholder Beginning <*> inner Post
                    if placeholder(&run.input, pos, PositionInName::Beginning) {
                        op_p(
                            run,
                            st,
                            sect,
                            pos + 1,
                            Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                                let e = Val::Op {
                                    sect,
                                    kind: NK::Post,
                                    m: m.clone(),
                                    left: Some(MaybePlaceholder::Placeholder(
                                        PositionInName::Beginning,
                                    )),
                                    right: None,
                                };
                                k(run, st, p, &Rc::new(e));
                            }),
                        );
                    }
                }
                NotationKind::NonfixNotation => {
                    op_p(
                        run,
                        st,
                        sect,
                        pos,
                        Rc::new(move |run: &Run<E>, st: &mut S<E>, p, m: &OpMatch<V<E>>| {
                            let e = Val::Op {
                                sect,
                                kind: NK::Non,
                                m: m.clone(),
                                left: None,
                                right: None,
                            };
                            k(run, st, p, &Rc::new(e));
                        }),
                    );
                }
                NotationKind::NoNotation => unreachable!("pNonfix: NoNotation section"),
            }
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Building the parser                                                        */
/* -------------------------------------------------------------------------- */

/// A parser for expressions or patterns, and the grammar it was built from.
///
/// `Parsers e` upstream, whose `parser`/`argsParser` fields are closures; here
/// they are the two methods below.
pub struct Parsers<E: IsExpr> {
    g: Rc<Grammar>,
    parse_sections: ParseSections,
    /// All operators, notations and sections that were used to generate the
    /// grammar.  Only used for error reporting.
    pub operators: Vec<NotationSection<a::Name>>,
    _e: std::marker::PhantomData<fn(E)>,
}

impl<E: IsExpr + 'static> Parsers<E> {
    /// The grammar the parse ran against, for [`force`].
    fn grammar(&self) -> &Grammar {
        &self.g
    }

    /// `parser`, stopping short of the builds: all the ways of reading the
    /// flat list as one expression, each still a deferred [`Val`] DAG.
    ///
    /// Split out of [`Parsers::parse`] so that a caller which is holding the
    /// input for an error message can *drop* that handle before forcing, and
    /// so let the tokens be moved into the answer instead of copied.  Both the
    /// memo table and the token stream are dropped here for the same reason.
    pub(crate) fn parse_deferred(&self, es: Vec<Rc<E>>) -> Vec<V<E>> {
        let input = parser::to_tokens(self.parse_sections, es);
        let n = input.len();
        let run = Run {
            g: self.g.clone(),
            input,
        };
        let mut st: S<E> = St::new(n);
        let acc = st.accept();
        p_top(&run, &mut st, 0, acc);
        let results = st.take_results();
        // Every surviving reference to an input token that is *not* part of a
        // result: the memo table's dead alternatives, and the token stream.
        drop(st);
        drop(run);
        results
    }

    /// `parser`: all the ways of reading the flat list as one expression.
    pub fn parse(&self, es: Vec<E>) -> Vec<E> {
        let rs = self.parse_deferred(es.into_iter().map(Rc::new).collect());
        // The builds deferred during the parse are performed here, and only
        // for the results that reached the end of the input.  See [`Val`].
        rs.into_iter().map(|r| force(self.grammar(), r)).collect()
    }

    /// `argsParser`, stopping short of the builds.  See
    /// [`Parsers::parse_deferred`].
    pub(crate) fn parse_args_deferred(&self, es: Vec<Rc<E>>) -> Vec<Vec<NamedArg<V<E>>>> {
        let input = parser::to_tokens(self.parse_sections, es);
        let n = input.len();
        let run = Run {
            g: self.g.clone(),
            input,
        };
        let mut st: S<E> = St::new(n);
        let out: Rc<std::cell::RefCell<Vec<Vec<NamedArg<V<E>>>>>> = Default::default();
        let sink = out.clone();
        let acc: K<E, Rc<ArgList<V<E>>>> = Rc::new(
            move |_run: &Run<E>, st: &mut S<E>, j, args: &Rc<ArgList<V<E>>>| {
                if j == st.input_len() {
                    sink.borrow_mut().push(args.to_vec());
                }
            },
        );
        p_args(&run, &mut st, 0, Rc::new(ArgList::Nil), acc);
        let results = out.take();
        drop(st);
        drop(run);
        results
    }

    /// `argsParser`: all the ways of reading the flat list as a sequence of
    /// arguments.
    pub fn parse_args(&self, es: Vec<E>) -> Vec<Vec<NamedArg<E>>> {
        let rs = self.parse_args_deferred(es.into_iter().map(Rc::new).collect());
        rs.into_iter()
            .map(|args| {
                args.into_iter()
                    .map(|a| force_arg(self.grammar(), a))
                    .collect()
            })
            .collect()
    }
}

/// `notationKind . notation`, i.e. the kind of the underlying notation.
fn nota_kind<N>(n: &NewNotation<N>) -> NotationKind {
    notation_kind(&n.notation)
}

/// `spanEnd isAHole` applied after `span isAHole`: the notation minus its
/// leading and trailing normal holes, and those holes.
fn split_external_holes(
    syn: &Notation,
) -> (
    Option<NamedArg<crate::common::Ranged<usize>>>,
    Vec<NotationPart>,
    Option<NamedArg<crate::common::Ranged<usize>>>,
) {
    let n = syn.len();
    let mut i = 0;
    while i < n && syn[i].is_a_hole() {
        i += 1;
    }
    let mut j = n;
    while j > i && syn[j - 1].is_a_hole() {
        j -= 1;
    }
    // Upstream forces exactly one leading/trailing hole via `__IMPOSSIBLE__`;
    // more than one cannot occur because two adjacent holes are rejected when
    // the notation is built.
    let hole = |k: usize| match &syn[k] {
        NotationPart::HolePart { hole, .. } => Some(hole.clone()),
        _ => None,
    };
    let leading = (i == 1).then(|| hole(0)).flatten();
    let trailing = (n - j == 1).then(|| hole(n - 1)).flatten();
    (leading, syn[i..j].to_vec(), trailing)
}

/// Precompute everything [`parser::op_p`] needs about one section.
fn sect_info(s: &NotationSection<a::Name>, parse_sections: ParseSections) -> SectInfo {
    let n = &s.notation;
    let (leading_hole, body, trailing_hole) = split_external_holes(&n.notation);
    let modules: Vec<Name> = n.name.qname_parts().init().to_vec();
    let body_parts = body
        .iter()
        .map(|p| match p {
            NotationPart::IdPart(x) => {
                let bare = x.thing;
                let mut q = QName::QName(crate::concrete::name::simple_name(x.thing.as_str()));
                for m in modules.iter().rev() {
                    q = QName::Qual(m.clone(), std::sync::Arc::new(q));
                }
                PartSym {
                    qualified: intern(&q.to_string()),
                    bare,
                }
            }
            _ => PartSym {
                qualified: intern(""),
                bare: intern(""),
            },
        })
        .collect();
    let last_hole = n
        .notation
        .iter()
        .filter_map(NotationPart::hole_target)
        .map(|h| h as isize)
        .max()
        .unwrap_or(-1);
    SectInfo {
        name: n.name.clone(),
        names: n.names.clone(),
        is_operator: n.is_operator,
        kind: nota_kind(n),
        body,
        body_parts,
        leading_hole,
        trailing_hole,
        last_hole,
        split_holes: n.is_operator && parse_sections == ParseSections::ParseSections,
    }
}

/// Builds parsers for operator applications from all the operators and
/// function symbols in scope.
///
/// When parsing a pattern we do not use bound names.  The effect is that
/// unqualified operator parts (that are not constructor parts) can be used as
/// atomic names in the pattern (so they can be rebound); see
/// `test/Succeed/OpBind.agda`.
///
/// When parsing a pattern we also disallow the use of sections, mainly because
/// there is little need for sections in patterns.  Note that sections are
/// parsed by splitting up names into multiple tokens (`_+_` is replaced by
/// `_`, `+` and `_`), and if we were to support sections in patterns then we
/// would have to accept certain such sequences of tokens as single pattern
/// variables.
///
/// `buildParsersFromOperatorScope` / `alwaysBuildParsers`.
pub fn always_build_parsers<E: IsExpr + 'static>(
    scope: &dyn NotationsInScope,
    kind: ExprKind,
    top: Option<&QName>,
    names_in_expr: &BTreeSet<QName>,
) -> Parsers<E> {
    let is_pattern = matches!(kind, ExprKind::IsPattern(_));
    let (names, ops0) = scope.local_names(names_in_expr, kind, top);
    let ops: Vec<NewNotation> = if is_pattern {
        ops0.into_iter()
            .filter(|n| !n.is_lambda_notation())
            .collect()
    } else {
        ops0
    };

    /* -- The name parts occurring in the expression -- */

    let part_lists: Vec<Vec<NamePart>> = names_in_expr
        .iter()
        .map(|q| q.unqualify().name_parts().as_slice().to_vec())
        .collect();
    // `Trie.everyPrefix`: the set of all prefixes.
    let prefixes = |lists: &[Vec<NamePart>]| -> BTreeSet<Vec<NamePart>> {
        let mut s = BTreeSet::new();
        for ps in lists {
            for i in 0..=ps.len() {
                s.insert(ps[..i].to_vec());
            }
        }
        s
    };
    let part_lists_in_expr = prefixes(&part_lists);
    let reversed: Vec<Vec<NamePart>> = part_lists
        .iter()
        .map(|ps| ps.iter().rev().cloned().collect())
        .collect();
    let reversed_part_lists_in_expr = prefixes(&reversed);
    let parts_in_expr: BTreeSet<Symbol> = part_lists
        .iter()
        .flatten()
        .filter_map(|p| p.id())
        .collect();

    let parts_present = |n: &Notation| -> Vec<bool> {
        string_parts(n)
            .into_iter()
            .map(|s| parts_in_expr.contains(&s))
            .collect()
    };
    let add_hole = |with_hole: bool, p: Symbol| -> Vec<NamePart> {
        if with_hole {
            vec![NamePart::Hole, NamePart::Id(p)]
        } else {
            vec![NamePart::Id(p)]
        }
    };
    // The first identifier part of `n`, as `firstPartPresent` finds it.
    let first_id = |n: &[NotationPart]| -> Symbol {
        match n {
            [NotationPart::HolePart { .. }, NotationPart::IdPart(p), ..] => p.thing,
            [NotationPart::IdPart(p), ..] => p.thing,
            _ => unreachable!("firstPartPresent: notation starts with a binder"),
        }
    };
    let correct_underscores = |with_initial: bool, with_final: bool, n: &Notation| -> bool {
        let first = first_id(n);
        let rev: Vec<NotationPart> = n.iter().rev().cloned().collect();
        let last = first_id(&rev);
        part_lists_in_expr.contains(&add_hole(with_initial, first))
            && reversed_part_lists_in_expr.contains(&add_hole(with_final, last))
    };

    // Should be used with operators (not sections) and notations coming from
    // `syntax` declarations.
    let filter_correct_underscores_op = |ns: &[NewNotation]| -> Vec<NotationSection<a::Name>> {
        ns.iter()
            .filter(|n| {
                if n.is_operator {
                    correct_underscores(false, false, &n.notation)
                } else {
                    string_parts(&n.notation)
                        .into_iter()
                        .all(|s| part_lists_in_expr.contains(&vec![NamePart::Id(s)]))
                }
            })
            .cloned()
            .map(NotationSection::no_section)
            .collect()
    };

    // Should be used with sections.
    let correct_underscores_sect = |k: NotationKind, n: &Notation| -> bool {
        use NotationKind::*;
        match (k, notation_kind(n)) {
            (PrefixNotation, InfixNotation) => correct_underscores(true, false, n),
            (PostfixNotation, InfixNotation) => correct_underscores(false, true, n),
            (NonfixNotation, InfixNotation) => correct_underscores(true, true, n),
            (NonfixNotation, PrefixNotation) => correct_underscores(false, true, n),
            (NonfixNotation, PostfixNotation) => correct_underscores(true, false, n),
            _ => unreachable!("correctUnderscoresSect: bad kind combination"),
        }
    };

    // If "or" is replaced by "and" in conParts/allParts below, then the
    // misspelled operator application "if x thenn x else x" can be parsed as
    // "if" applied to five arguments, resulting in a confusing error message
    // claiming that "if" is not in scope.
    let (non, fix): (Vec<NewNotation>, Vec<NewNotation>) = ops
        .iter()
        .filter(|n| parts_present(&n.notation).into_iter().all(|b| b))
        .cloned()
        .partition(|n| nota_kind(n) == NotationKind::NonfixNotation);

    let cons = scope.defined_names(names_in_expr, CONS_KINDS);
    let con_names: BTreeSet<QName> = cons
        .iter()
        .map(|c| c.head().name.clone())
        .filter(|q| names_in_expr.contains(q))
        .collect();
    let con_part_notations: Vec<NewNotation> = cons
        .iter()
        .flat_map(|c| c.iter())
        .filter(|n| parts_present(&n.notation).into_iter().any(|b| b))
        .cloned()
        .collect();
    let con_parts: BTreeSet<QName> = con_part_notations
        .iter()
        .flat_map(|n| n.notation_names())
        .collect();

    let all_names: BTreeSet<QName> = names
        .into_iter()
        .filter(|q| names_in_expr.contains(q))
        .collect();
    let mut all_parts = con_parts.clone();
    all_parts.extend(
        ops.iter()
            .filter(|n| parts_present(&n.notation).into_iter().any(|b| b))
            .flat_map(|n| n.notation_names()),
    );

    let parse_sections = if is_pattern {
        ParseSections::DoNotParseSections
    } else {
        ParseSections::ParseSections
    };

    /* -- The operator sections -- */

    let non_closed_sections = |l: FixityLevel, ns: &[NewNotation]| -> Vec<NotationSection<a::Name>> {
        if parse_sections == ParseSections::DoNotParseSections {
            return Vec::new();
        }
        let mut out = Vec::new();
        for n in ns {
            if nota_kind(n) != NotationKind::InfixNotation || !n.is_operator {
                continue;
            }
            for k in [NotationKind::PrefixNotation, NotationKind::PostfixNotation] {
                if correct_underscores_sect(k, &n.notation) {
                    out.push(NotationSection {
                        notation: n.clone(),
                        kind: k,
                        level: Some(l),
                        is_section: true,
                    });
                }
            }
        }
        out
    };

    let unrelated: Vec<NewNotation> = fix
        .iter()
        .filter(|n| n.fixity.level == FixityLevel::Unrelated)
        .cloned()
        .collect();
    let mut unrelated_operators = filter_correct_underscores_op(&unrelated);
    unrelated_operators.extend(non_closed_sections(FixityLevel::Unrelated, &unrelated));

    let mut non_with_sections: Vec<NotationSection<a::Name>> =
        filter_correct_underscores_op(&non)
            .into_iter()
            .map(|mut s| {
                s.level = None;
                s
            })
            .collect();
    if parse_sections == ParseSections::ParseSections {
        for n in &fix {
            if n.is_operator && correct_underscores_sect(NotationKind::NonfixNotation, &n.notation)
            {
                non_with_sections.push(NotationSection {
                    notation: n.clone(),
                    kind: NotationKind::NonfixNotation,
                    level: None,
                    is_section: true,
                });
            }
        }
    }

    // The pairs have the form (level, operators).  The lowest level comes
    // first.  `groupOn` sorts, and the sort is stable, so within a level the
    // order of `fix` is preserved.
    let mut by_level: BTreeMap<PrecedenceLevel, Vec<NotationSection<a::Name>>> = BTreeMap::new();
    for n in &fix {
        if let FixityLevel::Related(l) = n.fixity.level {
            let e = by_level.entry(l).or_default();
            e.extend(filter_correct_underscores_op(std::slice::from_ref(n)));
            e.extend(non_closed_sections(FixityLevel::Related(l), std::slice::from_ref(n)));
        }
    }
    let related_operators: Vec<(PrecedenceLevel, Vec<NotationSection<a::Name>>)> =
        by_level.into_iter().collect();

    let mut almost_everything: Vec<NotationSection<a::Name>> = related_operators
        .iter()
        .flat_map(|(_, ns)| ns.iter().cloned())
        .collect();
    almost_everything.extend(unrelated_operators.iter().cloned());
    almost_everything.extend(non_with_sections.iter().cloned());

    // Agda issue #5839: add constructor parts to the used-operators list, so
    // that failing lhs parses become more comprehensible.
    let keys: BTreeSet<QName> = almost_everything
        .iter()
        .map(|s| s.notation.name.clone())
        .collect();
    let mut everything = almost_everything;
    everything.extend(
        con_part_notations
            .into_iter()
            .filter(|n| !keys.contains(&n.name))
            .map(NotationSection::no_section),
    );

    /* -- Assemble the grammar -- */

    let mut sections: Vec<SectInfo> = Vec::new();
    let push = |s: &NotationSection<a::Name>, sections: &mut Vec<SectInfo>| -> usize {
        sections.push(sect_info(s, parse_sections));
        sections.len() - 1
    };

    let is_infix = |s: &NotationSection<a::Name>, ass: Associativity| {
        s.kind == NotationKind::InfixNotation && s.notation.fixity.assoc == ass
    };

    let n_related = related_operators.len();
    let mut levels: Vec<Level> = Vec::new();
    for (r, (l, ops)) in related_operators.iter().enumerate() {
        let idx: Vec<usize> = ops.iter().map(|s| push(s, &mut sections)).collect();
        levels.push(Level {
            key: PrecedenceKey::right(*l),
            higher: if r + 1 < n_related {
                Higher::Level(r + 1)
            } else {
                Higher::App
            },
            include_higher: true,
            non_assoc: pick(&idx, ops, |s| is_infix(s, Associativity::NonAssoc)),
            pre_prefix: pick(&idx, ops, |s| s.kind == NotationKind::PrefixNotation),
            pre_infix: pick(&idx, ops, |s| is_infix(s, Associativity::RightAssoc)),
            post_postfix: pick(&idx, ops, |s| s.kind == NotationKind::PostfixNotation),
            post_infix: pick(&idx, ops, |s| is_infix(s, Associativity::LeftAssoc)),
        });
    }
    for (k, s) in unrelated_operators.iter().enumerate() {
        let idx = vec![push(s, &mut sections)];
        let ops = std::slice::from_ref(s);
        levels.push(Level {
            key: PrecedenceKey::left(PrecedenceLevel::new(k as f64)),
            higher: Higher::App,
            include_higher: false,
            non_assoc: pick(&idx, ops, |s| is_infix(s, Associativity::NonAssoc)),
            pre_prefix: pick(&idx, ops, |s| s.kind == NotationKind::PrefixNotation),
            pre_infix: pick(&idx, ops, |s| is_infix(s, Associativity::RightAssoc)),
            post_postfix: pick(&idx, ops, |s| s.kind == NotationKind::PostfixNotation),
            post_infix: pick(&idx, ops, |s| is_infix(s, Associativity::LeftAssoc)),
        });
    }

    let mut top_alts: Vec<Higher> = vec![if n_related == 0 {
        Higher::App
    } else {
        Higher::Level(0)
    }];
    for k in 0..unrelated_operators.len() {
        top_alts.push(Higher::Level(n_related + k));
    }

    let nonfix: Vec<usize> = non_with_sections
        .iter()
        .map(|s| push(s, &mut sections))
        .collect();

    let g = Grammar {
        sections,
        levels,
        top: top_alts,
        nonfix,
        atom: AtomTest {
            kind_is_pattern: is_pattern,
            con_parts,
            con_names,
            all_parts,
            all_names,
        },
    };

    Parsers {
        g: Rc::new(g),
        parse_sections,
        operators: everything,
        _e: std::marker::PhantomData,
    }
}

/// The indices of the sections satisfying a predicate.
fn pick(
    idx: &[usize],
    ops: &[NotationSection<a::Name>],
    f: impl Fn(&NotationSection<a::Name>) -> bool,
) -> Vec<usize> {
    idx.iter()
        .zip(ops)
        .filter(|(_, s)| f(s))
        .map(|(i, _)| *i)
        .collect()
}

/// Only build parsers if there is at least one relevant operator or notation in
/// scope.  `buildParsers`.
pub fn build_parsers<E: IsExpr + 'static>(
    scope: &dyn NotationsInScope,
    kind: ExprKind,
    top: Option<&QName>,
    names_in_expr: &BTreeSet<QName>,
) -> Option<Parsers<E>> {
    let prepared = scope.prepare(names_in_expr);
    let scope: &dyn NotationsInScope = prepared.as_deref().unwrap_or(scope);
    scope
        .has_operators(names_in_expr)
        .then(|| always_build_parsers(scope, kind, top, names_in_expr))
}

/* -------------------------------------------------------------------------- */
/* Parse functions                                                            */
/* -------------------------------------------------------------------------- */

/// The `QName`s an expression mentions, which is what the grammar is built
/// from.  `[ q | Ident q <- es ]`.
fn expr_names(es: &[Expr]) -> BTreeSet<QName> {
    es.iter()
        .filter_map(|e| match e {
            Expr::Ident(q) => Some((**q).clone()),
            _ => None,
        })
        .collect()
}

/// [`expr_names`] over an already-shared list.
fn expr_names_rc(es: &[Rc<Expr>]) -> BTreeSet<QName> {
    es.iter()
        .filter_map(|e| match &**e {
            Expr::Ident(q) => Some((**q).clone()),
            _ => None,
        })
        .collect()
}

/// Recover the owned expressions from the shared handles the parse ran on, for
/// an error message.  Moves each one out when it is no longer shared, which is
/// the case whenever no parse survived; a surviving parse holds on to its
/// operands, so the ambiguous case does copy.  Both are cold paths.
fn unshare(es: Vec<Rc<Expr>>) -> Vec<Expr> {
    es.into_iter()
        .map(|e| Rc::try_unwrap(e).unwrap_or_else(|rc| (*rc).clone()))
        .collect()
}

/// `defaultArg`/`hide`/`makeInstance` on a raw argument of an application.
fn to_named_arg(e: Expr) -> NamedArg<Expr> {
    mk_arg(e)
}

/// Parse a list of expressions (typically from a `RawApp`) into an application.
///
/// `parseApplication`.
///
/// # Deviation from the Haskell original
///
/// The input is shared (`Rc<Expr>`) for the duration of the parse rather than
/// copied.  Upstream can hold the `es` it needs for the two cold
/// `OperatorError` variants *and* hand the same list to the parser, because in
/// Haskell that is one pointer; the first version of this function paid for it
/// with `es.iter().cloned()`, a deep copy of every operand on the hot path.
/// The last operand of a nested application is the whole rest of the
/// expression, so that copy — together with the ones it forced in the token
/// stream and in `force` — made `f t (f t (…))` quadratic in node copies:
/// `test/Succeed/Issue1108-2.agda`, 3802 deep, took 33 s.  Here the shared
/// handles are dropped *before* the surviving parse is forced, so on the
/// success path each operand is moved into the answer exactly once, and only
/// the two error paths rebuild the list ([`unshare`]).
pub fn parse_application(scope: &dyn NotationsInScope, es: List2<Expr>) -> Res<Expr> {
    let es0: Vec<Rc<Expr>> = es.into_vec().into_iter().map(Rc::new).collect();
    let names = expr_names_rc(&es0);
    let Some(p) = build_parsers::<Expr>(scope, ExprKind::IsExpr, None, &names) else {
        // No operators or notations in scope: a plain left-nested application.
        let mut it = unshare(es0).into_iter();
        let mut acc = it.next().expect("List2 has at least two elements");
        for e in it {
            // `range = fuseRange acc e` (`Concrete/Operators.hs:908`), taken
            // *before* `e` loses its braces: a `{x = e}` argument's range
            // includes them, the `NamedArg` it becomes does not.
            let range = crate::position::HasRange::range(&acc)
                .fuse(&crate::position::HasRange::range(&e));
            let arg = to_named_arg(e);
            acc = Expr::App(range, Box::new(crate::concrete::App { fun: acc, arg }));
        }
        return Ok(acc);
    };
    let mut rs = p.parse_deferred(es0.clone());
    match rs.len() {
        1 => {
            let r = rs.pop().expect("checked length");
            // Before forcing, so that the tokens are uniquely owned and get
            // moved into the answer rather than copied.
            drop(es0);
            Ok(force(p.grammar(), r))
        }
        0 => {
            let es = List2::from_vec(unshare(es0)).expect("List2 has at least two elements");
            Err(Box::new(OperatorInformation {
                sections: p.operators,
                error: OperatorError::NoParseForApplication(es),
                simple_names: scope.simple_names_for_operators(&names),
            }))
        }
        _ => {
            let alts = List1::from_vec(
                rs.into_iter()
                    .map(|r| full_paren(force(p.grammar(), r)))
                    .collect(),
            )
            .expect("at least two parses");
            let es = List2::from_vec(unshare(es0)).expect("List2 has at least two elements");
            Err(Box::new(OperatorInformation {
                simple_names: scope.simple_names_for_operators(&names),
                sections: p.operators,
                error: OperatorError::AmbiguousParseForApplication(es, alts),
            }))
        }
    }
}

/// Parse the arguments of a raw application with known head.
///
/// `parseArguments`.
pub fn parse_arguments(
    scope: &dyn NotationsInScope,
    hd: Expr,
    es: Vec<Expr>,
) -> Res<Vec<NamedArg<Expr>>> {
    if es.is_empty() {
        return Ok(Vec::new());
    }
    let names = expr_names(&es);
    let Some(p) = build_parsers::<Expr>(scope, ExprKind::IsExpr, None, &names) else {
        return Ok(es.into_iter().map(to_named_arg).collect());
    };
    // As in `parse_application`: the arguments are shared for the duration of
    // the parse, and the raw application `es2` that the two error variants want
    // is rebuilt from them only if an error actually happens.  Building it
    // eagerly meant `es.clone()` -- a deep copy of every argument -- on the
    // success path.
    let es0: Vec<Rc<Expr>> = es.into_iter().map(Rc::new).collect();
    let mut rs = p.parse_args_deferred(es0.clone());
    let raw_app = |es0: Vec<Rc<Expr>>, hd: Expr| {
        let mut v = unshare(es0);
        let e1 = v.remove(0);
        List2::new(hd, e1, v)
    };
    match rs.len() {
        1 => {
            let r = rs.pop().expect("checked length");
            drop(es0);
            Ok(r.into_iter().map(|a| force_arg(p.grammar(), a)).collect())
        }
        0 => {
            let es2 = raw_app(es0, hd);
            Err(Box::new(OperatorInformation {
                simple_names: scope.simple_names_for_operators(&names),
                sections: p.operators,
                error: OperatorError::NoParseForApplication(es2),
            }))
        }
        _ => {
            let alts = List1::from_vec(
                rs.into_iter()
                    .map(|as_| {
                        let mut acc = hd.clone();
                        for a in as_ {
                            acc = app(acc, force_arg(p.grammar(), a));
                        }
                        full_paren(acc)
                    })
                    .collect(),
            )
            .expect("at least two parses");
            let es2 = raw_app(es0, hd);
            Err(Box::new(OperatorInformation {
                simple_names: scope.simple_names_for_operators(&names),
                sections: p.operators,
                error: OperatorError::AmbiguousParseForApplication(es2, alts),
            }))
        }
    }
}

/// The result of [`parse_lhs_`].  `ParseLHS`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseLHS {
    /// We parsed a pattern.
    ParsePattern(Pattern),
    /// We parsed a left-hand side.
    ParseLHS(QName, LHSCore),
}

/// Parses all `RawAppP`s in the given pattern using the given parser, returning
/// the list of possible parses.
///
/// Naturally, does not recurse into `DotP`, as that contains no pattern.
/// Returns the empty list if the given parser does so, or if a `HiddenP` or
/// `InstanceP` is encountered.
///
/// `parsePat`.
fn parse_pat(parse: &dyn Fn(Vec<Pattern>) -> Vec<Pattern>, p: Pattern) -> Vec<Pattern> {
    use Pattern::*;
    // `traverse` over a list of alternatives: the cartesian product.
    fn seq<T: Clone>(xss: Vec<Vec<T>>) -> Vec<Vec<T>> {
        let mut out: Vec<Vec<T>> = vec![Vec::new()];
        for xs in xss {
            let mut next = Vec::new();
            for acc in &out {
                for x in &xs {
                    let mut a = acc.clone();
                    a.push(x.clone());
                    next.push(a);
                }
            }
            out = next;
        }
        out
    }
    match p {
        AppP(b) => {
            let crate::concrete::AppP { fun, arg } = *b;
            let funs = parse_pat(parse, fun);
            let args = parse_pat(parse, named_arg_owned(&arg));
            let mut out = Vec::new();
            for f in &funs {
                for a in &args {
                    out.push(full_paren_(AppP(Box::new(crate::concrete::AppP {
                        fun: f.clone(),
                        arg: set_named_arg(arg.clone(), a.clone()),
                    }))));
                }
            }
            out
        }
        RawAppP(_, ps) => parse(ps.iter().cloned().collect())
            .into_iter()
            .flat_map(|p| parse_pat(parse, p))
            .map(full_paren_)
            .collect(),
        OpAppP(r, b) => {
            let crate::concrete::OpAppP { name, names, args } = *b;
            let alts = seq(args
                .iter()
                .map(|a| parse_pat(parse, named_arg_owned(a)))
                .collect());
            alts.into_iter()
                .map(|new| {
                    let args = List1::from_vec(
                        args.iter()
                            .zip(new)
                            .map(|(a, x)| set_named_arg(a.clone(), x))
                            .collect(),
                    )
                    .expect("OpAppP has at least one argument");
                    full_paren_(OpAppP(
                        r.clone(),
                        Box::new(crate::concrete::OpAppP {
                            name: name.clone(),
                            names: names.clone(),
                            args,
                        }),
                    ))
                })
                .collect()
        }
        // Bad hidden/instance argument.
        HiddenP(_, _) | InstanceP(_, _) => Vec::new(),
        AsP(r, b) => parse_pat(parse, b.pattern.clone())
            .into_iter()
            .map(|q| {
                AsP(
                    r.clone(),
                    Box::new(crate::concrete::AsP {
                        name: b.name.clone(),
                        pattern: q,
                    }),
                )
            })
            .collect(),
        p @ DotP(_, _) => vec![p],
        ParenP(_, q) => parse_pat(parse, *q).into_iter().map(full_paren_).collect(),
        p @ (WildP(_) | AbsurdP(_) | LitP(_, _) | QuoteP(_) | IdentP(_, _) | EqualP(_, _)) => {
            vec![p]
        }
        RecP(kwr, b) => {
            let crate::concrete::RecP { range, fields } = *b;
            let alts = seq(fields
                .iter()
                .map(|f| parse_pat(parse, f.expr.clone()))
                .collect());
            alts.into_iter()
                .map(|new| {
                    RecP(
                        kwr.clone(),
                        Box::new(crate::concrete::RecP {
                            range: range.clone(),
                            fields: fields
                                .iter()
                                .zip(new)
                                .map(|(f, e)| crate::concrete::FieldAssignment {
                                    name: f.name.clone(),
                                    expr: e,
                                })
                                .collect(),
                        }),
                    )
                })
                .collect()
        }
        // Bad ellipsis.
        EllipsisP(_, None) => Vec::new(),
        EllipsisP(r, Some(q)) => parse_pat(parse, *q)
            .into_iter()
            .map(|q| EllipsisP(r.clone(), Some(Box::new(q))))
            .collect(),
        WithP(r, q) => parse_pat(parse, *q)
            .into_iter()
            .map(|q| WithP(r.clone(), Box::new(q)))
            .collect(),
    }
}

/// `namedArg`, cloning.
fn named_arg_owned<T: Clone>(a: &NamedArg<T>) -> T {
    named_arg(a).clone()
}

/// Name sets for classifying a pattern.  `PatternCheckConfig`.
struct PatternCheckConfig<'a> {
    /// Name of the defined symbol.
    top: Option<&'a QName>,
    /// Valid constructor names.
    cons: BTreeSet<QName>,
    /// Valid field names.
    flds: BTreeSet<QName>,
}

/// The monad for pattern checking and classification.
///
/// The error is either nothing or a subpattern that was found to be invalid.
type PM<T> = Result<T, Option<Pattern>>;

/// Returns zero or one classified patterns.  In case of zero, returns the
/// offending subpattern.
///
/// `classifyPattern`.
fn classify_pattern(conf: &PatternCheckConfig<'_>, p: Pattern) -> PM<ParseLHS> {
    let view = pattern_app_view(p.clone());
    let (head, ps) = (view.head().clone(), view.tail().to_vec());
    let head_ident = match named_arg(&head) {
        Pattern::IdentP(_, x) => Some((**x).clone()),
        _ => None,
    };

    // case @f ps@
    if let Some(x) = &head_ident {
        if conf.top == Some(x) {
            for q in &ps {
                valid_con_pattern(&conf.cons, named_arg(q))?;
            }
            return Ok(ParseLHS::ParseLHS(
                x.clone(),
                lhs_core_add_spine(
                    LHSCore::LHSHead(Box::new(LHSHead {
                        def_name: x.clone(),
                        pats: Vec::new(),
                    })),
                    ps,
                ),
            ));
        }
    }

    // case @d ps@: a field can only head a projection (copattern) if we are
    // parsing a lhs, i.e. if we are looking for the defined name `top`.
    if let Some(x) = &head_ident {
        if conf.top.is_some() && conf.flds.contains(x) {
            // Step 1: check for a valid copattern lhs.
            let ps0: Vec<NamedArg<ParseLHS>> = ps
                .iter()
                .map(|q| {
                    classify_pattern(conf, named_arg_owned(q))
                        .map(|r| set_named_arg(q.clone(), r))
                })
                .collect::<PM<_>>()?;
            let n1 = ps0
                .iter()
                .take_while(|q| {
                    matches!(named_arg(*q), ParseLHS::ParsePattern(_))
                })
                .count();
            // No field pattern or def pattern found.
            let p2 = ps0.get(n1).ok_or(None)?.clone();
            // Ensure that the rest are patterns rather than lhss.
            for q in &ps0[n1 + 1..] {
                if !matches!(named_arg(q), ParseLHS::ParsePattern(_)) {
                    return Err(None);
                }
            }
            // Step 2: construct the lhs.
            let (f, lhs0) = match named_arg(&p2) {
                ParseLHS::ParseLHS(f, lhs) => (f.clone(), lhs.clone()),
                ParseLHS::ParsePattern(_) => unreachable!("fromParseLHS"),
            };
            let lhs = set_named_arg(p2, lhs0);
            let pats_left = ps[..n1].to_vec();
            let pats_after = ps[n1 + 1..].to_vec();
            return Ok(ParseLHS::ParseLHS(
                f,
                lhs_core_add_spine(
                    LHSCore::LHSProj(Box::new(LHSProj {
                        destructor: x.clone(),
                        pats_left,
                        focus: lhs,
                        pats: Vec::new(),
                    })),
                    pats_after,
                ),
            ));
        }
    }

    // case @...@
    if let Pattern::EllipsisP(r, Some(q)) = named_arg(&head) {
        match classify_pattern(conf, (**q).clone())? {
            ParseLHS::ParsePattern(_) => return Err(None),
            ParseLHS::ParseLHS(f, core) => {
                for q in &ps {
                    valid_con_pattern(&conf.cons, named_arg(q))?;
                }
                let ellcore = LHSCore::LHSEllipsis(r.clone(), Box::new(core));
                return Ok(ParseLHS::ParseLHS(f, lhs_core_add_spine(ellcore, ps)));
            }
        }
    }

    // case: ordinary pattern
    valid_con_pattern(&conf.cons, &p)?;
    Ok(ParseLHS::ParsePattern(p))
}

/// Returns the subpattern that is not a valid constructor pattern, or nothing
/// if the whole pattern is one.
///
/// `validConPattern`.
fn valid_con_pattern(cons: &BTreeSet<QName>, p: &Pattern) -> PM<()> {
    use Pattern::*;
    let view = app_view(p.clone());
    let (head, args) = (view.head().clone(), view.tail());
    match (&head, args) {
        (AppP(_) | OpAppP(_, _) | ParenP(_, _) | RawAppP(_, _) | HiddenP(_, _) | InstanceP(_, _), _) => {
            unreachable!("validConPattern: eliminated by appView")
        }
        // Hopeful cases:
        (WithP(_, q), []) => valid_con_pattern(cons, q),
        (_, []) => Ok(()),
        (IdentP(_, x), _) => {
            if cons.contains(x) {
                args.iter().try_for_each(|q| valid_con_pattern(cons, q))
            } else {
                Err(Some(p.clone()))
            }
        }
        (QuoteP(_), [_]) => Ok(()),
        (DotP(_, _), _) => args.iter().try_for_each(|q| valid_con_pattern(cons, q)),
        // Failures:
        _ => Err(Some(p.clone())),
    }
}

/// `appView`, the helper local to `Agda.Syntax.Concrete.Operators`.
fn app_view(p: Pattern) -> List1<Pattern> {
    let mut acc: Vec<Pattern> = Vec::new();
    let mut cur = p;
    loop {
        match cur {
            Pattern::AppP(b) => {
                let crate::concrete::AppP { fun, arg } = *b;
                acc.push(named_arg_owned(&arg));
                cur = fun;
            }
            Pattern::OpAppP(_, b) => {
                let crate::concrete::OpAppP { name, args, .. } = *b;
                let mut v = vec![Pattern::IdentP(true, Box::new(name))];
                v.extend(args.iter().map(named_arg_owned));
                acc.reverse();
                v.extend(acc);
                return List1::from_vec(v).expect("non-empty");
            }
            Pattern::ParenP(_, q) => cur = *q,
            Pattern::RawAppP(_, _) | Pattern::HiddenP(_, _) | Pattern::InstanceP(_, _) => {
                unreachable!("appView: unresolved application")
            }
            p => {
                acc.reverse();
                let mut v = vec![p];
                v.extend(acc);
                return List1::from_vec(v).expect("non-empty");
            }
        }
    }
}

/// The names `parseLHS'` builds its parser from: `patternQNames p`, and the
/// defined name.
fn lhs_names(top: Option<&QName>, p: &Pattern) -> BTreeSet<QName> {
    let mut names: BTreeSet<QName> = pattern_qnames(p).into_iter().collect();
    if let Some(t) = top {
        names.insert(t.clone());
    }
    names
}

/// Parses a left-hand side, workhorse for [`parse_lhs`].
///
/// `parseLHS'`.  Returns the classified parse and the operators used, which the
/// caller needs for error reporting.
pub fn parse_lhs_(
    scope: &dyn NotationsInScope,
    display_lhs: DisplayLHS,
    lhs_or_pat_syn: LHSOrPatSyn,
    top: Option<&QName>,
    p: Pattern,
) -> Res<(ParseLHS, Vec<NotationSection<a::Name>>)> {
    if display_lhs == DisplayLHS::NoDisplayLHS && lhs_or_pat_syn == LHSOrPatSyn::IsLHS {
        if let (Some(qn), Pattern::WildP(_)) = (top, &p) {
            return Ok((
                ParseLHS::ParseLHS(
                    qn.clone(),
                    LHSCore::LHSHead(Box::new(LHSHead {
                        def_name: qn.clone(),
                        pats: Vec::new(),
                    })),
                ),
                Vec::new(),
            ));
        }
    }

    // Build the parser.
    let names = lhs_names(top, &p);
    let pat_p = always_build_parsers::<Pattern>(
        scope,
        ExprKind::IsPattern(display_lhs),
        top,
        &names,
    );

    // Run the parser.
    let ps = parse_pat(&|xs| pat_p.parse(xs), p.clone());

    // Classify parse results.
    let get_names = |kinds: &[KindOfName]| -> BTreeSet<QName> {
        scope
            .defined_names(&names, kinds)
            .into_iter()
            .map(|c| c.head().name.clone())
            .collect()
    };
    let mut con_kinds: Vec<KindOfName> = Vec::new();
    if display_lhs == DisplayLHS::YesDisplayLHS {
        con_kinds.extend_from_slice(DEF_NAME_KINDS);
    }
    con_kinds.extend_from_slice(CON_LIKE_NAME_KINDS);
    let conf = PatternCheckConfig {
        top,
        cons: get_names(&con_kinds),
        flds: get_names(&[KindOfName::FldName]),
    };

    let mut errs: Vec<Pattern> = Vec::new();
    let mut results: Vec<(Pattern, ParseLHS)> = Vec::new();
    for q in ps {
        match valid_pattern(&conf, top, q) {
            Ok(r) => results.push(r),
            Err(e) => errs.extend(e),
        }
    }

    match results.len() {
        1 => Ok((
            results.pop().expect("checked length").1,
            pat_p.operators,
        )),
        0 => Err(Box::new(OperatorInformation {
            simple_names: scope.simple_names_for_operators(&names),
            sections: pat_p.operators,
            error: OperatorError::NoParseForLHS(lhs_or_pat_syn, errs, p),
        })),
        _ => {
            let mut it = results.into_iter().map(|(q, _)| full_paren_p(q));
            let r0 = it.next().expect("at least two");
            let r1 = it.next().expect("at least two");
            let rest: Vec<Pattern> = it.collect();
            Err(Box::new(OperatorInformation {
                simple_names: scope.simple_names_for_operators(&names),
                sections: pat_p.operators,
                error: OperatorError::AmbiguousParseForLHS(
                    lhs_or_pat_syn,
                    p,
                    List2::new(r0, r1, rest),
                ),
            }))
        }
    }
}

/// The pattern is retained for error reporting in case of ambiguous parses.
///
/// `validPattern`.
fn valid_pattern(
    conf: &PatternCheckConfig<'_>,
    top: Option<&QName>,
    p: Pattern,
) -> PM<(Pattern, ParseLHS)> {
    let res = classify_pattern(conf, p.clone())?;
    match (&res, top) {
        // Expect a pattern.
        (ParseLHS::ParsePattern(_), None) => Ok((p, res)),
        // Expect a lhs.
        (ParseLHS::ParseLHS(_, _), Some(_)) => Ok((p, res)),
        _ => Err(None),
    }
}

/// Parses a left-hand side, and makes sure that it defines the expected name.
///
/// `parseLHS`.
pub fn parse_lhs(
    scope: &dyn NotationsInScope,
    display_lhs: DisplayLHS,
    top: &QName,
    p: Pattern,
) -> Res<LHSCore> {
    let (res, ops) = parse_lhs_(scope, display_lhs, LHSOrPatSyn::IsLHS, Some(top), p.clone())?;
    match res {
        ParseLHS::ParseLHS(_, lhs) => Ok(lhs),
        ParseLHS::ParsePattern(_) => Err(Box::new(OperatorInformation {
            simple_names: scope.simple_names_for_operators(&lhs_names(Some(top), &p)),
            sections: ops,
            error: OperatorError::NoParseForLHS(LHSOrPatSyn::IsLHS, Vec::new(), p),
        })),
    }
}

/// `parsePattern`.
pub fn parse_pattern(scope: &dyn NotationsInScope, p: Pattern) -> Res<Pattern> {
    parse_pattern_or_syn(scope, LHSOrPatSyn::IsLHS, p)
}

/// `parsePatternSyn`.
pub fn parse_pattern_syn(scope: &dyn NotationsInScope, p: Pattern) -> Res<Pattern> {
    parse_pattern_or_syn(scope, LHSOrPatSyn::IsPatSyn, p)
}

/// `parsePatternOrSyn`.
fn parse_pattern_or_syn(
    scope: &dyn NotationsInScope,
    lhs_or_pat_syn: LHSOrPatSyn,
    p: Pattern,
) -> Res<Pattern> {
    let (res, ops) = parse_lhs_(
        scope,
        DisplayLHS::NoDisplayLHS,
        lhs_or_pat_syn,
        None,
        p.clone(),
    )?;
    match res {
        ParseLHS::ParsePattern(q) => Ok(q),
        ParseLHS::ParseLHS(_, _) => Err(Box::new(OperatorInformation {
            simple_names: scope.simple_names_for_operators(&lhs_names(None, &p)),
            sections: ops,
            error: OperatorError::NoParseForLHS(lhs_or_pat_syn, Vec::new(), p),
        })),
    }
}

/* -------------------------------------------------------------------------- */
/* Inserting parentheses                                                      */
/* -------------------------------------------------------------------------- */

/// `fullParen`: fully parenthesise, then strip the outermost parentheses.
pub fn full_paren<E: IsExpr>(e: E) -> E {
    match full_paren_(e).expr_view() {
        ExprView::ParenV(e) => e,
        v => E::un_expr_view(v),
    }
}

/// [`full_paren`] at [`Pattern`], for the ambiguous-lhs error.
fn full_paren_p(p: Pattern) -> Pattern {
    full_paren(p)
}

/// `fullParen'`: parenthesise every application and operator application.
pub fn full_paren_<E: IsExpr>(e: E) -> E {
    use crate::common::{Hiding, LensHiding};

    let par = |e: E| E::un_expr_view(ExprView::ParenV(e));
    match e.expr_view() {
        v @ (ExprView::LocalV(_)
        | ExprView::WildV(_)
        | ExprView::OtherV(_)
        | ExprView::HiddenArgV(_)
        | ExprView::InstanceArgV(_)
        | ExprView::ParenV(_)) => E::un_expr_view(v),
        ExprView::AppV(e1, arg) => {
            let inner = named_arg_owned(&arg);
            let inner = match arg.get_hiding() {
                Hiding::Hidden | Hiding::Instance(_) => inner,
                Hiding::NotHidden => full_paren_(inner),
            };
            par(E::un_expr_view(ExprView::AppV(
                full_paren_(e1),
                set_named_arg(arg, inner),
            )))
        }
        ExprView::OpAppV(x, ns, es) => {
            let es = es.map(|a| {
                let inner = named_arg_owned(&a);
                let inner = match inner {
                    MaybePlaceholder::Placeholder(p) => MaybePlaceholder::Placeholder(p),
                    MaybePlaceholder::NoPlaceholder(p, o) => MaybePlaceholder::NoPlaceholder(
                        p,
                        match o {
                            crate::concrete::OpApp::Ordinary(e) => {
                                crate::concrete::OpApp::Ordinary(full_paren_(e))
                            }
                            crate::concrete::OpApp::SyntaxBindingLambda(r, b) => {
                                crate::concrete::OpApp::SyntaxBindingLambda(
                                    r,
                                    Box::new(crate::concrete::SyntaxBindingLambda {
                                        bindings: b.bindings,
                                        body: full_paren_(b.body),
                                    }),
                                )
                            }
                        },
                    ),
                };
                set_named_arg(a, inner)
            });
            par(E::un_expr_view(ExprView::OpAppV(x, ns, es)))
        }
        ExprView::LamV(bs, body) => par(E::un_expr_view(ExprView::LamV(bs, full_paren(body)))),
    }
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abstract_syntax::name::NameId;
    use crate::common::ModuleNameHash;
    use crate::concrete::name::{string_name_parts, NameInScope};
    use crate::fixity::{Fixity, Fixity_};
    use crate::notation::syntax_of;
    use crate::position::Range;

    /* ---- building concrete syntax ---- */

    fn cname(s: &str) -> Name {
        Name::Name {
            range: Range::None,
            in_scope: NameInScope::InScope,
            parts: string_name_parts(s),
        }
    }

    fn qn(s: &str) -> QName {
        QName::QName(cname(s))
    }

    fn ident(s: &str) -> Expr {
        Expr::Ident(Box::new(qn(s)))
    }

    fn aname(s: &str) -> a::Name {
        a::Name::make(
            NameId(s.len() as u64, ModuleNameHash::NONE),
            cname(s),
            Range::None,
            Fixity_::NONE,
            false,
        )
    }

    fn fixity(level: f64, assoc: Associativity) -> Fixity {
        Fixity::new(Range::None, FixityLevel::related(level), assoc)
    }

    /// An operator, i.e. a name with holes and a fixity declaration.
    fn op(name: &str, f: Fixity) -> NewNotation {
        let n = cname(name);
        NewNotation {
            name: QName::QName(n.clone()),
            names: List1::singleton(aname(name)),
            fixity: f,
            notation: syntax_of(&n),
            is_operator: true,
        }
    }

    /// A plain name with no notation of its own.
    fn plain(name: &str) -> NewNotation {
        let n = cname(name);
        NewNotation {
            name: QName::QName(n.clone()),
            names: List1::singleton(aname(name)),
            fixity: Fixity::NONE,
            notation: syntax_of(&n),
            is_operator: true,
        }
    }

    /* ---- a hand-built scope ---- */

    /// A [`NotationsInScope`] built by hand, standing in for the scope checker.
    struct TestScope {
        /// Everything in scope, operators included.
        all: Vec<NewNotation>,
        /// Which of them are constructor-like.
        constructors: BTreeSet<QName>,
        /// Which of them are record fields.
        fields: BTreeSet<QName>,
    }

    impl TestScope {
        fn new(mut all: Vec<NewNotation>) -> TestScope {
            // Upstream reads the notations out of a `Map` keyed by `QName`, so
            // they arrive in `Ord` order; the order is observable, because it
            // decides the order of the alternatives in an ambiguity report.
            all.sort_by(|x, y| x.name.cmp(&y.name));
            TestScope {
                all,
                constructors: BTreeSet::new(),
                fields: BTreeSet::new(),
            }
        }
    }

    impl NotationsInScope for TestScope {
        fn has_operators(&self, _names: &BTreeSet<QName>) -> bool {
            true
        }

        fn local_names(
            &self,
            _names: &BTreeSet<QName>,
            kind: ExprKind,
            top: Option<&QName>,
        ) -> (Vec<QName>, Vec<NewNotation>) {
            let keep = |n: &NewNotation| match kind {
                ExprKind::IsExpr | ExprKind::IsPattern(DisplayLHS::YesDisplayLHS) => true,
                ExprKind::IsPattern(DisplayLHS::NoDisplayLHS) => {
                    self.constructors.contains(&n.name)
                        || self.fields.contains(&n.name)
                        || top == Some(&n.name)
                }
            };
            let ns: Vec<&NewNotation> = self.all.iter().filter(|n| keep(n)).collect();
            (
                ns.iter().map(|n| n.name.clone()).collect(),
                ns.into_iter()
                    .filter(|n| !n.notation.is_empty())
                    .cloned()
                    .map(NewNotation::use_default_fixity)
                    .collect(),
            )
        }

        fn defined_names(
            &self,
            _names: &BTreeSet<QName>,
            kinds: &[KindOfName],
        ) -> Vec<List1<NewNotation>> {
            self.all
                .iter()
                .filter(|n| {
                    (kinds.contains(&KindOfName::ConName) && self.constructors.contains(&n.name))
                        || (kinds.contains(&KindOfName::FldName) && self.fields.contains(&n.name))
                })
                .cloned()
                .map(NewNotation::use_default_fixity)
                .map(List1::singleton)
                .collect()
        }
    }

    /* ---- rendering, for readable assertions ---- */

    fn show(e: &Expr) -> String {
        match e {
            Expr::Ident(q) => q.to_string(),
            Expr::App(_, b) => format!("({} {})", show(&b.fun), show(named_arg(&b.arg))),
            Expr::OpApp(_, b) => {
                let mut s = format!("({}", b.name);
                for a in b.args.iter() {
                    match named_arg(a) {
                        MaybePlaceholder::Placeholder(_) => s.push_str(" _"),
                        MaybePlaceholder::NoPlaceholder(_, o) => match o {
                            crate::concrete::OpApp::Ordinary(x) => {
                                s.push(' ');
                                s.push_str(&show(x));
                            }
                            crate::concrete::OpApp::SyntaxBindingLambda(_, b) => {
                                s.push_str(" (\\ ");
                                s.push_str(&show(&b.body));
                                s.push(')');
                            }
                        },
                    }
                }
                s.push(')');
                s
            }
            Expr::Paren(_, x) => format!("[{}]", show(x)),
            Expr::Underscore(_, _) => "_".to_string(),
            _ => "?".to_string(),
        }
    }

    /// Parse a whitespace-separated list of identifiers, returning the
    /// renderings of every parse, in the order the parser found them.
    fn parses(scope: &TestScope, input: &str) -> Vec<String> {
        let es: Vec<Expr> = input.split_whitespace().map(ident).collect();
        let names: BTreeSet<QName> = expr_names(&es);
        let p = always_build_parsers::<Expr>(scope, ExprKind::IsExpr, None, &names);
        p.parse(es).iter().map(show).collect()
    }

    /* ---- the tests ---- */

    #[test]
    fn plain_application_is_left_nested() {
        let s = TestScope::new(vec![plain("f"), plain("a"), plain("b")]);
        assert_eq!(parses(&s, "f a b"), vec!["((f a) b)".to_string()]);
    }

    #[test]
    fn infixl_associates_to_the_left() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert_eq!(parses(&s, "a + b + c"), vec!["(_+_ (_+_ a b) c)".to_string()]);
    }

    #[test]
    fn infixr_associates_to_the_right() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::RightAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert_eq!(parses(&s, "a + b + c"), vec!["(_+_ a (_+_ b c))".to_string()]);
    }

    /// `infix 20 _+_` cannot chain with itself: `nonAssoc` is `higher op
    /// higher`, and `higher` is the level above.
    #[test]
    fn a_non_associative_operator_does_not_chain() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::NonAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert_eq!(parses(&s, "a + b"), vec!["(_+_ a b)".to_string()]);
        assert!(parses(&s, "a + b + c").is_empty());
    }

    /// Observed from `agda 2.9.0`: `infix 5 _+_` and `infix 5 _*_` make
    /// `a + b * c` *unparseable*, not ambiguous.
    #[test]
    fn two_non_associative_operators_at_one_level_do_not_mix() {
        let s = TestScope::new(vec![
            op("_+_", fixity(5.0, Associativity::NonAssoc)),
            op("_*_", fixity(5.0, Associativity::NonAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert!(parses(&s, "a + b * c").is_empty());
    }

    /// Likewise `infixl 5` and `infixr 5`; cf. Agda's
    /// `test/Fail/Same-Precedence-Different-Associativity.agda`.
    #[test]
    fn left_and_right_associative_at_one_level_do_not_mix() {
        let s = TestScope::new(vec![
            op("_+_", fixity(5.0, Associativity::LeftAssoc)),
            op("_*_", fixity(5.0, Associativity::RightAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert!(parses(&s, "a + b * c").is_empty());
    }

    #[test]
    fn precedence_binds_the_tighter_operator_first() {
        let s = TestScope::new(vec![
            op("_+_", fixity(6.0, Associativity::LeftAssoc)),
            op("_*_", fixity(7.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert_eq!(parses(&s, "a + b * c"), vec!["(_+_ a (_*_ b c))".to_string()]);
        assert_eq!(parses(&s, "a * b + c"), vec!["(_+_ (_*_ a b) c)".to_string()]);
    }

    /// Observed from `agda 2.9.0`: prefix operators compose with prefix
    /// operators and postfix with postfix, at one and the same level, but a
    /// prefix and a postfix operator of the same level cannot be mixed.
    #[test]
    fn prefix_and_postfix_at_one_level() {
        let s = TestScope::new(vec![
            op("-_", fixity(20.0, Associativity::NonAssoc)),
            op("_!", fixity(20.0, Associativity::NonAssoc)),
            plain("n"),
        ]);
        assert_eq!(parses(&s, "- - - n").len(), 1);
        assert_eq!(parses(&s, "n ! ! !").len(), 1);
        assert!(parses(&s, "- n !").is_empty());
    }

    /// A weaker prefix operator does reach over a tighter infix one.
    #[test]
    fn a_weaker_prefix_operator_scopes_over_an_infix_one() {
        let s = TestScope::new(vec![
            op("-_", fixity(10.0, Associativity::NonAssoc)),
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
        ]);
        assert_eq!(parses(&s, "- a + b"), vec!["(-_ (_+_ a b))".to_string()]);
    }

    /// A closed notation is an atom, so it may appear anywhere an atom may.
    #[test]
    fn closed_notations_are_atoms() {
        let s = TestScope::new(vec![
            op("[[_]]", Fixity::NONE),
            op("_+_", fixity(6.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
        ]);
        assert_eq!(
            parses(&s, "[[ a + b ]]"),
            vec!["([[_]] (_+_ a b))".to_string()]
        );
        assert_eq!(
            parses(&s, "[[ a ]] + b"),
            vec!["(_+_ ([[_]] a) b)".to_string()]
        );
    }

    /// The headline case: `if_then_` and `if_then_else_` both match, and the
    /// parser must find *both* parses rather than stopping at the first.
    /// Cf. Agda's `test/Fail/AmbiguousParseForApplication.agda`.
    #[test]
    fn ambiguity_is_detected_not_short_circuited() {
        let s = TestScope::new(vec![
            op("if_then_else_", fixity(0.0, Associativity::NonAssoc)),
            op("if_then_", fixity(0.0, Associativity::NonAssoc)),
            plain("x"),
        ]);
        let rs = parses(&s, "if x then if x then x else x");
        // `agda 2.9.0` reports exactly these two, in this order:
        //     if x then (if x then x else x)
        //     if x then (if x then x) else x
        assert_eq!(
            rs,
            vec![
                "(if_then_ x (if_then_else_ x x x))".to_string(),
                "(if_then_else_ x (if_then_ x x) x)".to_string(),
            ]
        );
    }

    /// Agda issue #307: a name part is not reserved, so `then` can be both a
    /// name part of `_then_` and an identifier — and then the application is
    /// genuinely ambiguous.  Observed from `agda 2.9.0`.
    #[test]
    fn an_operator_part_may_also_be_an_identifier() {
        let s = TestScope::new(vec![
            op("_then_", fixity(5.0, Associativity::LeftAssoc)),
            plain("then"),
            plain("x"),
        ]);
        // `agda 2.9.0` reports exactly these two, in this order:
        //     (x then) x
        //     _then_ x x
        assert_eq!(
            parses(&s, "x then x"),
            vec!["((x then) x)".to_string(), "(_then_ x x)".to_string()]
        );
    }

    /// With the identifier `then` *not* in scope there is only one parse: the
    /// name part cannot be used as an atom.
    #[test]
    fn an_operator_part_alone_is_not_an_atom() {
        let s = TestScope::new(vec![
            op("_then_", fixity(5.0, Associativity::LeftAssoc)),
            plain("x"),
        ]);
        assert_eq!(parses(&s, "x then x"), vec!["(_then_ x x)".to_string()]);
    }

    /* ---- sections ---- */

    #[test]
    fn sections() {
        let s = TestScope::new(vec![
            op("_+_", fixity(5.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
        ]);
        // A left section `_+ b`: the operator with its left argument missing.
        assert_eq!(parses(&s, "_+ b"), vec!["(_+_ _ b)".to_string()]);
        // A right section `a +_`.
        assert_eq!(parses(&s, "a +_"), vec!["(_+_ a _)".to_string()]);
        // `_+_` with both arguments missing is just the name.
        assert_eq!(parses(&s, "_+_"), vec!["_+_".to_string()]);
    }

    /// A section of a three-hole operator, with an interior hole left open.
    #[test]
    fn interior_sections() {
        let s = TestScope::new(vec![
            op("_[_]=_", fixity(5.0, Associativity::NonAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        assert_eq!(
            parses(&s, "a [ b ]= c"),
            vec!["(_[_]=_ a b c)".to_string()]
        );
        assert_eq!(parses(&s, "a [_]= c"), vec!["(_[_]=_ a _ c)".to_string()]);
        assert_eq!(parses(&s, "_[ b ]= c"), vec!["(_[_]=_ _ b c)".to_string()]);
        assert_eq!(parses(&s, "a [ b ]=_"), vec!["(_[_]=_ a b _)".to_string()]);
    }

    /// A section does not lift out of a surrounding application; observed from
    /// `agda 2.9.0` (`f _+ a` is a parse error, `f (_+ a)` is not).
    #[test]
    fn a_section_is_not_an_argument() {
        let s = TestScope::new(vec![
            op("_+_", fixity(5.0, Associativity::LeftAssoc)),
            plain("f"),
            plain("a"),
        ]);
        assert!(parses(&s, "f _+ a").is_empty());
    }

    /* ---- qualified names ---- */

    #[test]
    fn a_qualified_operator_part_is_matched_by_rendering() {
        let m = cname("M");
        let plus = cname("_+_");
        let notation = syntax_of(&plus);
        let n = NewNotation {
            name: QName::Qual(m.clone(), std::sync::Arc::new(QName::QName(plus))),
            names: List1::singleton(aname("_+_")),
            fixity: fixity(5.0, Associativity::LeftAssoc),
            notation,
            is_operator: true,
        };
        let s = TestScope::new(vec![n, plain("a"), plain("b")]);
        let es = vec![
            ident("a"),
            Expr::Ident(Box::new(QName::Qual(
                m,
                std::sync::Arc::new(QName::QName(cname("+"))),
            ))),
            ident("b"),
        ];
        let names = expr_names(&es);
        let p = always_build_parsers::<Expr>(&s, ExprKind::IsExpr, None, &names);
        let rs: Vec<String> = p.parse(es).iter().map(show).collect();
        assert_eq!(rs, vec!["(M._+_ a b)".to_string()]);
    }

    /* ---- the memoisation contract ---- */

    /// A chain of `n` left-associative operators must stay cheap.  Without the
    /// memo table `postLefts` would not even terminate; with it, and with a
    /// grammar that admits exactly one parse, the work is linear in `n`.
    #[test]
    fn left_recursion_is_linear() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("a"),
        ]);
        for n in [1usize, 2, 4, 8, 16, 32, 64] {
            let input = std::iter::repeat("a")
                .take(n + 1)
                .collect::<Vec<_>>()
                .join(" + ");
            let rs = parses(&s, &input);
            assert_eq!(rs.len(), 1, "n = {n}");
        }
    }

    /// A grammar with several precedence levels must not cost exponentially in
    /// the number of levels.  Six levels over a 21-token input finishes
    /// instantly with the memo table and would not without it.
    #[test]
    fn many_precedence_levels_stay_cheap() {
        let mut ns = vec![plain("a")];
        let ops = ["_+_", "_*_", "_^_", "_%_", "_$_", "_#_"];
        for (i, o) in ops.iter().enumerate() {
            ns.push(op(o, fixity(10.0 + i as f64, Associativity::LeftAssoc)));
        }
        let s = TestScope::new(ns);
        let mut input = String::from("a");
        for i in 0..10 {
            input.push_str(&format!(" {} a", &ops[i % ops.len()][1..2]));
        }
        // Thread CPU time: a wall-clock bound fails under load.
        let (rs, took) = agda_utils::time::measure_cpu_time(|| parses(&s, &input));
        assert_eq!(rs.len(), 1, "{rs:?}");
        assert!(took.as_secs() < 5, "took {took:?}");
    }

    /// The parser must report every parse, not the first: a `syntax`-free
    /// grammar in which `_,_` is right associative and `<_,_,_>` is closed has
    /// several derivations for `< a , b , c >` once `,` is also an identifier.
    /// Cf. Agda's `test/Fail/Issue3677.agda`.
    #[test]
    fn several_parses_are_all_reported() {
        let s = TestScope::new(vec![
            op("_,_", fixity(4.0, Associativity::RightAssoc)),
            op("<_,_>", Fixity::NONE),
            plain(","),
            plain("<"),
            plain(">"),
            plain("a"),
            plain("b"),
        ]);
        let rs = parses(&s, "< a , b >");
        assert!(rs.len() > 1, "expected an ambiguity, got {rs:?}");
        assert!(rs.contains(&"(<_,_> a b)".to_string()), "{rs:?}");
    }

    /* ---- scaling ---- */

    /// Build an `n`-element chain `t :: t :: ... :: t` at the given
    /// associativity, as a single `RawApp`.  This is `Succeed/Issue1108.agda`
    /// (`infixr`) and `Succeed/Issue1904.agda` (`infixl`), which have
    /// `n = 3803`.
    fn chain(assoc: Associativity, n: usize) -> (TestScope, List2<Expr>) {
        let s = TestScope::new(vec![op("_::_", fixity(6.0, assoc)), plain("t")]);
        let mut es: Vec<Expr> = Vec::with_capacity(2 * n - 1);
        for i in 0..n {
            if i > 0 {
                // The operator as it is *written*: the bare name part.
                es.push(ident("::"));
            }
            es.push(ident("t"));
        }
        let mut it = es.into_iter();
        let a = it.next().unwrap();
        let b = it.next().unwrap();
        (s, List2::new(a, b, it.collect::<Vec<_>>()))
    }

    /// Chain lengths to measure; overridable with `CHAIN_SIZES=25,50,...`.
    fn sizes() -> Vec<usize> {
        match std::env::var("CHAIN_SIZES") {
            Ok(s) => s.split(',').map(|x| x.trim().parse().unwrap()).collect(),
            Err(_) => vec![25, 50, 100, 200, 400, 800, 1600, 3200],
        }
    }

    fn time_chain(assoc: Associativity, n: usize) -> std::time::Duration {
        // The pipeline runs the parser on a 256 MB stack; mirror that here so
        // the measurement is of the algorithm and not of the test harness's
        // 2 MB default.
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                let (s, es) = chain(assoc, n);
                let es0: Vec<Expr> = es.iter().cloned().collect();
                // Thread CPU time: a wall-clock bound fails under load.
                let (r, d) = agda_utils::time::measure_cpu_time(|| parse_application(&s, es));
                assert!(r.is_ok(), "n = {n} did not parse");
                if std::env::var_os("CHAIN_PHASES").is_some() {
                    let t0 = std::time::Instant::now();
                    let names = expr_names(&es0);
                    let p = build_parsers::<Expr>(&s, ExprKind::IsExpr, None, &names).unwrap();
                    let t1 = std::time::Instant::now();
                    let input = parser::to_tokens(p.parse_sections, es0.into_iter().map(Rc::new).collect());
                    let ntok = input.len();
                    let run = Run {
                        g: p.g.clone(),
                        input,
                    };
                    let t2 = std::time::Instant::now();
                    let mut st: S<Expr> = St::new(ntok);
                    let acc = st.accept();
                    p_top(&run, &mut st, 0, acc);
                    let rs = st.take_results();
                    let t3 = std::time::Instant::now();
                    let out: Vec<Expr> = rs.into_iter().map(|r| force(&run.g, r)).collect();
                    let t4 = std::time::Instant::now();
                    println!(
                        "    n = {n:5}  build {:?}  tokenise {:?}  parse {:?}  force {:?}  \
                         entries {}  results {}  deliveries {}  out {}",
                        t1 - t0,
                        t2 - t1,
                        t3 - t2,
                        t4 - t3,
                        st.memo_entries(),
                        st.memo_results(),
                        st.memo_deliveries(),
                        out.len(),
                    );
                }
                d
            })
            .unwrap()
            .join()
            .unwrap()
    }

    /// The regression guard for [`Val`].
    ///
    /// `Succeed/Issue1108.agda` and `Succeed/Issue1904.agda` are 3803-element
    /// operator chains.  When building a result copied its operands, an
    /// `infixr` chain cost `Θ(n³)` and neither file finished in eleven
    /// minutes; at this size the same code took over five minutes in a debug
    /// build.  It now takes well under a second, so the bound below has two
    /// orders of magnitude of slack and is about catching the algorithm
    /// changing, not about timing this machine.
    #[test]
    fn a_400_element_chain_parses_promptly() {
        for assoc in [Associativity::RightAssoc, Associativity::LeftAssoc] {
            let d = time_chain(assoc, 400);
            assert!(
                d < std::time::Duration::from_secs(30),
                "a 400-element {assoc:?} chain took {d:?}; \
                 the operator parser has gone superquadratic again"
            );
        }
    }

    /// Release-only scaling measurements; run by hand with
    /// `cargo test --release -p agda-syntax -- --ignored --nocapture chain_growth`.
    #[test]
    #[ignore]
    fn chain_growth_right() {
        for n in sizes() {
            println!("infixr n = {n:5}  {:?}", time_chain(Associativity::RightAssoc, n));
        }
    }

    #[test]
    #[ignore]
    fn chain_growth_left() {
        for n in sizes() {
            println!("infixl n = {n:5}  {:?}", time_chain(Associativity::LeftAssoc, n));
        }
    }

    /* ---- the entry points ---- */

    #[test]
    fn parse_application_reports_ambiguity() {
        let s = TestScope::new(vec![
            op("if_then_else_", fixity(0.0, Associativity::NonAssoc)),
            op("if_then_", fixity(0.0, Associativity::NonAssoc)),
            plain("x"),
        ]);
        let es: Vec<Expr> = "if x then if x then x else x"
            .split_whitespace()
            .map(ident)
            .collect();
        let (a, b, rest) = {
            let mut it = es.into_iter();
            let a = it.next().unwrap();
            let b = it.next().unwrap();
            (a, b, it.collect::<Vec<_>>())
        };
        let err = parse_application(&s, List2::new(a, b, rest)).unwrap_err();
        match err.error {
            OperatorError::AmbiguousParseForApplication(_, alts) => {
                assert_eq!(alts.len(), 2)
            }
            other => panic!("expected an ambiguity, got {other:?}"),
        }
    }

    #[test]
    fn parse_application_reports_no_parse() {
        let s = TestScope::new(vec![
            op("_+_", fixity(5.0, Associativity::NonAssoc)),
            op("_*_", fixity(5.0, Associativity::NonAssoc)),
            plain("a"),
            plain("b"),
            plain("c"),
        ]);
        let es: Vec<Expr> = "a + b * c".split_whitespace().map(ident).collect();
        let mut it = es.into_iter();
        let a = it.next().unwrap();
        let b = it.next().unwrap();
        let err =
            parse_application(&s, List2::new(a, b, it.collect::<Vec<_>>())).unwrap_err();
        assert!(matches!(
            err.error,
            OperatorError::NoParseForApplication(_)
        ));
    }

    #[test]
    fn full_paren_parenthesises_every_application() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("a"),
        ]);
        let es: Vec<Expr> = "a + a + a".split_whitespace().map(ident).collect();
        let names = expr_names(&es);
        let p = always_build_parsers::<Expr>(&s, ExprKind::IsExpr, None, &names);
        let e = p.parse(es).pop().expect("one parse");
        assert_eq!(show(&full_paren(e)), "(_+_ [(_+_ a a)] a)");
    }

    /* ---- patterns and left-hand sides ---- */

    fn identp(s: &str) -> Pattern {
        Pattern::IdentP(true, Box::new(qn(s)))
    }

    fn raw_p(input: &str) -> Pattern {
        let ps: Vec<Pattern> = input.split_whitespace().map(identp).collect();
        let mut it = ps.into_iter();
        let a = it.next().expect("at least two");
        let b = it.next().expect("at least two");
        Pattern::RawAppP(Range::None, Box::new(List2::new(a, b, it.collect())))
    }

    fn show_p(p: &Pattern) -> String {
        match p {
            Pattern::IdentP(_, q) => q.to_string(),
            Pattern::AppP(b) => format!("({} {})", show_p(&b.fun), show_p(named_arg(&b.arg))),
            Pattern::OpAppP(_, b) => {
                let mut s = format!("({}", b.name);
                for a in b.args.iter() {
                    s.push(' ');
                    s.push_str(&show_p(named_arg(a)));
                }
                s.push(')');
                s
            }
            Pattern::ParenP(_, q) => format!("[{}]", show_p(q)),
            _ => "?".to_string(),
        }
    }

    fn show_core(c: &LHSCore) -> String {
        match c {
            LHSCore::LHSHead(b) => {
                let mut s = b.def_name.to_string();
                for a in &b.pats {
                    s.push(' ');
                    s.push_str(&show_p(named_arg(a)));
                }
                s
            }
            LHSCore::LHSProj(b) => {
                let mut s = format!("{} ({})", b.destructor, show_core(named_arg(&b.focus)));
                for a in &b.pats {
                    s.push(' ');
                    s.push_str(&show_p(named_arg(a)));
                }
                s
            }
            _ => "?".to_string(),
        }
    }

    /// A scope with `_::_` and `[]` as constructors.
    fn cons_scope() -> TestScope {
        let mut s = TestScope::new(vec![
            op("_::_", fixity(5.0, Associativity::RightAssoc)),
            plain("[]"),
            plain("x"),
            plain("xs"),
            plain("f"),
        ]);
        s.constructors.insert(qn("_::_"));
        s.constructors.insert(qn("[]"));
        s
    }

    #[test]
    fn a_constructor_operator_is_parsed_in_a_pattern() {
        let s = cons_scope();
        let p = parse_pattern(&s, raw_p("x :: xs")).expect("one parse");
        // `parsePat` applies `fullParen'` to every `RawAppP` it resolves, so
        // the result comes back fully parenthesised.
        assert_eq!(show_p(&p), "[(_::_ x xs)]");
    }

    /// A right-associative constructor chains.
    #[test]
    fn a_constructor_operator_associates() {
        let s = cons_scope();
        let p = parse_pattern(&s, raw_p("x :: xs :: []")).expect("one parse");
        assert_eq!(show_p(&p), "[(_::_ x [(_::_ xs [])])]");
    }

    /// A pattern whose head is not a constructor is rejected.
    #[test]
    fn a_non_constructor_head_is_not_a_pattern() {
        let s = cons_scope();
        let err = parse_pattern(&s, raw_p("f x")).unwrap_err();
        match err.error {
            OperatorError::NoParseForLHS(LHSOrPatSyn::IsLHS, errs, _) => {
                assert!(!errs.is_empty(), "expected a problematic subexpression")
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_left_hand_side_is_recognised() {
        let s = cons_scope();
        let core = parse_lhs(&s, DisplayLHS::NoDisplayLHS, &qn("f"), raw_p("f x")).expect("a lhs");
        assert_eq!(show_core(&core), "f x");
    }

    #[test]
    fn an_operator_left_hand_side_is_recognised() {
        let mut s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("x"),
            plain("y"),
        ]);
        s.constructors.clear();
        let core =
            parse_lhs(&s, DisplayLHS::NoDisplayLHS, &qn("_+_"), raw_p("x + y")).expect("a lhs");
        assert_eq!(show_core(&core), "_+_ x y");
    }

    /// Sections are not parsed in patterns, so `_+ y` has no parse.
    #[test]
    fn patterns_have_no_sections() {
        let mut s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("y"),
        ]);
        s.constructors.clear();
        assert!(parse_lhs(
            &s,
            DisplayLHS::NoDisplayLHS,
            &qn("_+_"),
            raw_p("_+ y")
        )
        .is_err());
    }

    #[test]
    fn arguments_are_parsed_on_their_own() {
        let s = TestScope::new(vec![
            op("_+_", fixity(20.0, Associativity::LeftAssoc)),
            plain("a"),
            plain("b"),
        ]);
        let es: Vec<Expr> = "a b".split_whitespace().map(ident).collect();
        let names = expr_names(&es);
        let p = always_build_parsers::<Expr>(&s, ExprKind::IsExpr, None, &names);
        let rs = p.parse_args(es);
        assert_eq!(rs.len(), 1);
        assert_eq!(rs[0].len(), 2);
    }
}
