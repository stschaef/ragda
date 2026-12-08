//! Mirrors `Agda.Syntax.Concrete.Operators.Parser`: the view of expressions
//! that the operator parser works over, the tokenisation that turns an
//! identifier into a sequence of name parts so that sections can be parsed,
//! and the parser for the "operator part" of one notation.
//!
//! # Deviation from the Haskell original
//!
//! * `Parser e a` is not a value here; see
//!   [`monad`](super::monad) for why.  Every parser is a function taking the
//!   run context, the state, a position and a continuation.  Parsers that
//!   cannot match more than one token — [`part_p`], [`atom_p`],
//!   [`placeholder`] — are plain predicates returning an `Option`, since a
//!   continuation would buy nothing.
//! * `opP` returns a *function* upstream, of a type computed by the type
//!   family `OperatorType` from a `NotationKind` singleton.  Rust has no
//!   equivalent, and would in any case need to allocate a closure per match.
//!   [`op_p`] instead produces the data that function would have closed over
//!   — an [`OpMatch`] — and [`OpMatch::build`] plays the role of `app`,
//!   taking the missing outer operands explicitly.  The [`NK`] singleton
//!   becomes an ordinary enum.
//! * `partP` compares `prettyShow`n names.  We keep that (a name part is
//!   matched by *rendering*, which is what makes `_.x` match `x`), but both
//!   sides are rendered once and interned, so the inner loop compares
//!   [`Symbol`]s rather than building a `String` per token per notation part.
//! * `instance HasRange (ExprView e)` is not ported; it is `getRange .
//!   unExprView`, which in Rust would have to rebuild the expression, and
//!   nothing in the operator parser uses it.
//! * `exprView` consumes its argument, because Rust has no sharing to fall
//!   back on and the view would otherwise deep-copy the subterms.  The one
//!   place upstream inspects a view without wanting the payload — testing for
//!   `LocalV` — gets its own borrowing method, [`IsExpr::local_v`].

use crate::abstract_syntax::name as a;
use crate::common::{
    default_arg, default_named_arg, hide, make_instance, named_arg, no_placeholder, set_named_arg,
    MaybePlaceholder, Named_, NamedArg, PositionInName, Ranged,
};
use crate::concrete::name::{Name, NamePart, QName};
use crate::concrete::{
    is_binder_p, Binder, LamBinding, OpApp, Pattern, Set1, SyntaxBindingLambda,
};
use crate::notation::{BoundVariablePosition, NotationPart};
use crate::position::{fuse_ranges, HasRange, Range, SetRange};
use agda_utils::{intern, List1, Symbol};
use std::rc::Rc;

use super::monad::Pos;
use super::{Run, SectInfo, K, S, V};

/* -------------------------------------------------------------------------- */
/* The expression view                                                        */
/* -------------------------------------------------------------------------- */

/// The shapes of expression the operator parser has to look at.
///
/// `ExprView e`.
#[derive(Clone, Debug)]
pub enum ExprView<E> {
    LocalV(QName),
    WildV(E),
    OtherV(E),
    AppV(E, NamedArg<E>),
    /// The [`QName`] is possibly ambiguous, but it must correspond to one of
    /// the names in the set.
    OpAppV(QName, Set1<a::Name>, List1<NamedArg<MaybePlaceholder<OpApp<E>>>>),
    HiddenArgV(Named_<E>),
    InstanceArgV(Named_<E>),
    LamV(List1<LamBinding>, E),
    ParenV(E),
}

/// What the operator parser needs of the thing it is parsing.
///
/// Instantiated at `Expr` and at `Pattern`; `class IsExpr e` upstream.
pub trait IsExpr: HasRange + Clone + Sized {
    /// `exprView`.
    fn expr_view(self) -> ExprView<Self>;
    /// `unExprView`.
    fn un_expr_view(v: ExprView<Self>) -> Self;
    /// `patternView`.
    fn pattern_view(self) -> Option<Pattern>;
    /// `case exprView e of LocalV x -> Just x; _ -> Nothing`, without copying.
    ///
    /// Deviation: see the module note.
    fn local_v(&self) -> Option<&QName>;

    /// Is this the `{e}` or `⦃ e ⦄` that [`mk_arg`] has to look inside?
    ///
    /// Deviation: `mkArg` upstream matches on `exprView e`, which is free in
    /// Haskell.  Here `exprView` consumes its argument, so asking the question
    /// at all would mean copying the expression -- and an operator-parser token
    /// can be the whole rest of the file.  Two of `mkArg`'s three cases are
    /// this one; [`mk_arg_v`] uses the predicate to keep the third `O(1)`.
    fn is_hiding_wrapper(&self) -> bool;
}

/* -------------------------------------------------------------------------- */
/* Tokens                                                                     */
/* -------------------------------------------------------------------------- */

/// One token of the operator parser's input.
///
/// # Deviation from the Haskell original
///
/// The payload is `Rc<E>`, not `E`.  Upstream's tokens are Haskell values, so
/// handing one to the parser, storing it in a memoised result and building it
/// into an answer all cost a pointer.  Here `E` is an owned tree, and a token
/// is not necessarily small: in `f t (f t (… ))` the last token of each
/// `RawApp` is the *entire* rest of the file.  Copying it once per use made
/// the nested-paren shape `Θ(n²)` in node copies, which is
/// `test/Succeed/Issue1108-2.agda`.  Sharing the token restores upstream's
/// cost model; [`super::force`] does the single copy (or move) at the end.
pub type Tok<E> = MaybePlaceholder<Rc<E>>;

/// Should sections be parsed?
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseSections {
    ParseSections,
    DoNotParseSections,
}

/// A tokenised input: the tokens, plus the rendered name of each token that is
/// an identifier.
///
/// The second component is the deviation described in the module docs: `partP`
/// needs `prettyShow` of the identifier at the current position, and computing
/// it once per token rather than once per (token, notation part) pair is the
/// difference between the tokenisation being `O(n)` and the parse being
/// `O(n * grammar)` in string building.
pub struct Input<E> {
    pub toks: Vec<Tok<E>>,
    /// `Some(interned prettyShow q)` when the token is `NoPlaceholder _ e` with
    /// `exprView e == LocalV q`.
    pub names: Vec<Option<Symbol>>,
}

impl<E> Input<E> {
    pub fn len(&self) -> Pos {
        self.toks.len() as Pos
    }

    pub fn is_empty(&self) -> bool {
        self.toks.is_empty()
    }
}

/// Tokenises the input.
///
/// `parse (parseSections, p) es` upstream: if sections should be parsed then
/// identifiers with at least two name parts are split up into several tokens,
/// using [`PositionInName`] to record the tokens' original positions within
/// their respective identifiers.
///
/// Takes its input already shared (`Rc<E>`): see [`Tok`].  The caller keeps a
/// handle on each element so that it can rebuild the raw application for an
/// error message without the parse having had to copy it.
pub fn to_tokens<E: IsExpr>(parse_sections: ParseSections, es: Vec<Rc<E>>) -> Input<E> {
    let mut toks = Vec::with_capacity(es.len());
    match parse_sections {
        ParseSections::DoNotParseSections => {
            toks.extend(es.into_iter().map(no_placeholder));
        }
        ParseSections::ParseSections => {
            for e in es {
                split_expr(e, &mut toks);
            }
        }
    }
    let names = toks
        .iter()
        .map(|t| match t {
            MaybePlaceholder::Placeholder(_) => None,
            MaybePlaceholder::NoPlaceholder(_, e) => e.local_v().map(|q| intern(&q.to_string())),
        })
        .collect();
    Input { toks, names }
}

/// `splitExpr`.
fn split_expr<E: IsExpr>(e: Rc<E>, out: &mut Vec<Tok<E>>) {
    let Some(q) = e.local_v() else {
        out.push(no_placeholder(e));
        return;
    };
    let ns = q.qname_parts();
    let Name::Name {
        range,
        in_scope,
        parts,
    } = ns.last().clone()
    else {
        out.push(no_placeholder(e));
        return;
    };
    if parts.len() < 2 {
        out.push(no_placeholder(e));
        return;
    }
    // Note that the same range is used for every name part.  This is not
    // entirely correct, but will hopefully not lead to any problems.
    //
    // Note also that the module qualifier, if any, is only applied to the
    // first name part.
    let modules: Vec<Name> = ns.init().to_vec();
    let parts = parts.as_slice();
    let last = parts.len() - 1;
    let mut mods: &[Name] = &modules;
    let mut w = PositionInName::Beginning;
    for (i, p) in parts.iter().enumerate() {
        let at_end = i == last;
        match p {
            NamePart::Hole => {
                let pos = if at_end {
                    PositionInName::End
                } else {
                    w
                };
                out.push(MaybePlaceholder::Placeholder(pos));
            }
            NamePart::Id(s) => {
                let pos = if at_end { PositionInName::End } else { w };
                let mut q = QName::QName(Name::Name {
                    range: range.clone(),
                    in_scope,
                    parts: List1::singleton(NamePart::Id(*s)).into(),
                });
                for m in mods.iter().rev() {
                    q = QName::Qual(m.clone(), std::sync::Arc::new(q));
                }
                mods = &[];
                out.push(MaybePlaceholder::NoPlaceholder(
                    Some(pos),
                    Rc::new(E::un_expr_view(ExprView::LocalV(q))),
                ));
            }
        }
        w = PositionInName::Middle;
    }
}

/* -------------------------------------------------------------------------- */
/* Token-level parsers                                                        */
/* -------------------------------------------------------------------------- */

/// `placeholder p`: is the token at `pos` a placeholder at position `p`?
pub fn placeholder<E>(input: &Input<E>, pos: Pos, p: PositionInName) -> bool {
    matches!(input.toks.get(pos as usize), Some(MaybePlaceholder::Placeholder(p2)) if *p2 == p)
}

/// `satNoPlaceholder`: the expression at `pos`, if the token is not a
/// placeholder.
pub fn no_placeholder_at<E>(input: &Input<E>, pos: Pos) -> Option<&Rc<E>> {
    match input.toks.get(pos as usize) {
        Some(MaybePlaceholder::NoPlaceholder(_, e)) => Some(e),
        _ => None,
    }
}

/// `partP ms s`: parse a specific (possibly qualified) identifier as a name
/// part, returning its range.
///
/// `expected` is the interned `prettyShow` of the qualified name part, computed
/// once when the grammar is built.
pub fn part_p<E: IsExpr>(input: &Input<E>, pos: Pos, expected: Symbol) -> Option<Range> {
    if input.names.get(pos as usize).copied().flatten()? != expected {
        return None;
    }
    let e = no_placeholder_at(input, pos)?;
    Some(e.local_v()?.range())
}

/// `atomP p`: any non-placeholder token which, if it is an identifier, passes
/// the test.
pub fn atom_p<'i, E: IsExpr>(
    input: &'i Input<E>,
    pos: Pos,
    is_atom: &dyn Fn(&QName) -> bool,
) -> Option<&'i Rc<E>> {
    let e = no_placeholder_at(input, pos)?;
    match e.local_v() {
        Some(x) if !is_atom(x) => None,
        _ => Some(e),
    }
}

/// The `PositionInName` recorded on a token, if any.
fn tok_position<E>(t: &Tok<E>) -> Option<PositionInName> {
    match t {
        MaybePlaceholder::Placeholder(p) => Some(*p),
        MaybePlaceholder::NoPlaceholder(p, _) => *p,
    }
}

/// One part of [`at_least_two_parts`]: a token that came from splitting an
/// identifier at the given position within the name.
///
/// `part pos` in upstream's `atLeastTwoParts`.
fn split_part<E: IsExpr>(
    input: &Input<E>,
    pos: Pos,
    at: PositionInName,
) -> Option<(Option<(Range, crate::concrete::name::NameInScope)>, NamePart)> {
    let t = input.toks.get(pos as usize)?;
    if tok_position(t) != Some(at) {
        return None;
    }
    match t {
        MaybePlaceholder::Placeholder(_) => Some((None, NamePart::Hole)),
        MaybePlaceholder::NoPlaceholder(_, e) => match e.local_v()? {
            QName::QName(n @ Name::Name { range, in_scope, parts }) if parts.len() == 1 => {
                match parts.head() {
                    NamePart::Id(s) => {
                        let _ = n;
                        Some((Some((range.clone(), *in_scope)), NamePart::Id(*s)))
                    }
                    NamePart::Hole => None,
                }
            }
            _ => None,
        },
    }
}

/// Parses a split-up, unqualified name consisting of at least two name parts.
///
/// The parser does not check that underscores and other name parts alternate.
/// The range of the resulting name is the range of the first name part that is
/// not an underscore.
///
/// `atLeastTwoParts`.  Calls `k` once per way of parsing, which — since a token
/// carries exactly one [`PositionInName`] — is at most once.
pub fn at_least_two_parts<E: IsExpr>(
    input: &Input<E>,
    pos: Pos,
    mut k: impl FnMut(Pos, Name),
) {
    let Some(first) = split_part(input, pos, PositionInName::Beginning) else {
        return;
    };
    let mut acc = vec![first];
    let mut i = pos + 1;
    loop {
        // `part End` closes the name off.
        if let Some(last) = split_part(input, i, PositionInName::End) {
            let mut all = acc.clone();
            all.push(last);
            let (range, in_scope) = all
                .iter()
                .find_map(|(x, _)| x.clone())
                .expect("atLeastTwoParts: all parts are holes");
            let parts = List1::from_vec(all.into_iter().map(|(_, p)| p).collect())
                .expect("atLeastTwoParts: at least two parts");
            k(
                i + 1,
                Name::Name {
                    range,
                    in_scope,
                    parts: parts.into(),
                },
            );
        }
        // `many (part Middle)` continues it.
        match split_part(input, i, PositionInName::Middle) {
            None => return,
            Some(p) => {
                acc.push(p);
                i += 1;
            }
        }
    }
}

/// Parses a potentially pattern-matching binder.
///
/// `patternBinder`.
pub fn pattern_binder<E: IsExpr>(input: &Input<E>, pos: Pos, mut k: impl FnMut(Pos, Binder)) {
    // inOnePart
    if let Some(e) = no_placeholder_at(input, pos) {
        if let Some(b) = (**e).clone().pattern_view().as_ref().and_then(is_binder_p) {
            k(pos + 1, b);
        }
    }
    // mkBinder_ <$> atLeastTwoParts
    at_least_two_parts(input, pos, |p, n| k(p, Binder::from_name(n)));
}

/* -------------------------------------------------------------------------- */
/* Operator parsers                                                           */
/* -------------------------------------------------------------------------- */

/// A singleton type for `NotationKind` (except for the constructor
/// `NoNotation`).
///
/// `NK k` upstream, where it is a GADT indexing the type family
/// `OperatorType`; here it is a plain enum and the "type" it computes is the
/// shape of the arguments [`OpMatch::build`] takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NK {
    In,
    Pre,
    Post,
    Non,
}

/// One filled normal hole of a notation: what fills it, and which hole it is.
///
/// One element of the `Left` half of upstream's `hs`.
pub type Hole<E> = (MaybePlaceholder<E>, NamedArg<Ranged<usize>>);

/// The result of parsing the "operator part" of a notation: everything
/// upstream's `opP` closes over before the missing outer operands arrive.
#[derive(Clone, Debug)]
pub struct OpMatch<E> {
    /// The fusion of the ranges of the matched identifier parts.
    pub range: Range,
    /// The `Left` half of upstream's `hs`: the notation's *internal* holes,
    /// paired with the hole they fill.
    pub normal: Vec<Hole<E>>,
    /// The `Right` half of `hs`: the variables the notation binds.
    pub binders: Vec<(LamBinding, Ranged<BoundVariablePosition>)>,
}

impl<T> OpMatch<T> {
    /// Replace every operand.  Used to force a deferred
    /// [`OpMatch`](OpMatch)`<`[`V<E>`](super::V)`>` into an `OpMatch<E>` just
    /// before [`OpMatch::build`] is finally run; see [`super::Val`].
    pub(crate) fn map_operands<U>(self, mut f: impl FnMut(T) -> U) -> OpMatch<U> {
        let OpMatch {
            range,
            normal,
            binders,
        } = self;
        OpMatch {
            range,
            normal: normal
                .into_iter()
                .map(|(h, arg)| {
                    let h = match h {
                        MaybePlaceholder::Placeholder(p) => MaybePlaceholder::Placeholder(p),
                        MaybePlaceholder::NoPlaceholder(s, t) => {
                            MaybePlaceholder::NoPlaceholder(s, f(t))
                        }
                    };
                    (h, arg)
                })
                .collect(),
            binders,
        }
    }
}

impl<E: IsExpr> OpMatch<E> {
    /// Builds the expression for this match.  Upstream's `app`, with the outer
    /// operands passed in rather than closed over.
    ///
    /// `left` is required exactly for [`NK::In`] and [`NK::Post`], `right`
    /// exactly for [`NK::In`] and [`NK::Pre`].
    pub(crate) fn build(
        self,
        sect: &SectInfo,
        kind: NK,
        left: Option<MaybePlaceholder<E>>,
        right: Option<MaybePlaceholder<E>>,
    ) -> E {
        let OpMatch {
            range,
            mut normal,
            binders,
        } = self;
        let leading = |left: Option<MaybePlaceholder<E>>| {
            (
                left.expect("opP: missing leading operand"),
                sect.leading_hole
                    .clone()
                    .expect("opP: notation has no leading hole"),
            )
        };
        let trailing = |right: Option<MaybePlaceholder<E>>| {
            (
                right.expect("opP: missing trailing operand"),
                sect.trailing_hole
                    .clone()
                    .expect("opP: notation has no trailing hole"),
            )
        };
        match kind {
            NK::In => {
                normal.insert(0, leading(left));
                normal.push(trailing(right));
            }
            NK::Pre => normal.push(trailing(right)),
            NK::Post => normal.insert(0, leading(left)),
            NK::Non => {}
        }

        // Upstream's `findExprFor` re-scans `normal` for each hole number and
        // reads the operand out of it.  Reading means *copying* a `Box` tree,
        // once per operand — which is what made building a result cost its own
        // size and the whole parse `O(n²)`.  Each hole number occurs exactly
        // once (upstream's `_ -> __IMPOSSIBLE__`), so bucket the operands once
        // and hand each to `find_expr_for` by value.
        let width = normal
            .iter()
            .map(|(_, m)| named_arg(m).thing + 1)
            .chain(std::iter::once((sect.last_hole + 1).max(0) as usize))
            .max()
            .unwrap_or(0);
        let mut slots: Vec<Option<Hole<E>>> = std::iter::repeat_with(|| None).take(width).collect();
        for (h, arg) in normal {
            let n = named_arg(&arg).thing;
            assert!(
                slots[n].is_none(),
                "findExprFor: duplicate hole number {n}"
            );
            slots[n] = Some((h, arg));
        }

        let args: Vec<NamedArg<MaybePlaceholder<OpApp<E>>>> = (0..=sect.last_hole)
            .filter(|n| *n >= 0)
            .map(|n| {
                let (h, arg) = slots[n as usize]
                    .take()
                    .expect("findExprFor: no hole with this number");
                find_expr_for(h, arg, &binders, n as usize)
            })
            .collect();

        let q = sect.name.clone().set_range(range);

        // If we have an operator and there is exactly one placeholder for
        // every hole, then we only return the operator.
        let all_placeholders = args
            .iter()
            .filter(|a| matches!(named_arg(a), MaybePlaceholder::Placeholder(_)))
            .count();
        if sect.is_operator && sect.last_hole >= 0 && all_placeholders as isize == sect.last_hole + 1
        {
            // Note that the information in the set `names` is thrown away here.
            return E::un_expr_view(ExprView::LocalV(q));
        }
        match List1::from_vec(args) {
            None => E::un_expr_view(ExprView::LocalV(q)),
            Some(args) => E::un_expr_view(ExprView::OpAppV(q, sect.names.clone(), args)),
        }
    }
}

/// `findExprFor`, given the (unique) hole it applies to.
///
/// The operand arrives by value; see the note in [`OpMatch::build`].
fn find_expr_for<E: IsExpr>(
    h: MaybePlaceholder<E>,
    arg: NamedArg<Ranged<usize>>,
    binders: &[(LamBinding, Ranged<BoundVariablePosition>)],
    n: usize,
) -> NamedArg<MaybePlaceholder<OpApp<E>>> {
    match h {
        MaybePlaceholder::Placeholder(p) => {
            set_named_arg(arg, MaybePlaceholder::Placeholder(p))
        }
        MaybePlaceholder::NoPlaceholder(_, e) => {
            let mut bs: Vec<(usize, LamBinding)> = binders
                .iter()
                .filter(|(_, m)| m.thing.hole_number == n)
                .map(|(b, m)| (m.thing.var_number, b.clone()))
                .collect();
            bs.sort_by_key(|(v, _)| *v);
            match List1::from_vec(bs.into_iter().map(|(_, b)| b).collect()) {
                // No variable to bind.
                None => set_named_arg(arg, no_placeholder(OpApp::Ordinary(e))),
                Some(bs) => {
                    let r = fuse_ranges([
                        fuse_ranges(bs.iter().map(|b| b.range())),
                        e.range(),
                    ]);
                    set_named_arg(
                        arg,
                        no_placeholder(OpApp::SyntaxBindingLambda(
                            r,
                            Box::new(SyntaxBindingLambda {
                                bindings: bs,
                                body: e,
                            }),
                        )),
                    )
                }
            }
        }
    }
}

/// A continuation of [`op_p`].
///
/// The operands the match has collected are [`V<E>`](super::V)s — deferred
/// results — not built expressions; see [`super::Val`].
pub(crate) type OpCont<E> = K<E, OpMatch<V<E>>>;

/// Parse the "operator part" of the given notation.
///
/// Normal holes (but not binders) at the beginning and end are ignored.  If
/// the notation does not contain any binders, then a section notation is
/// allowed.
///
/// `opP`, minus the assembly of the result, which is [`OpMatch::build`].
pub(crate) fn op_p<E: IsExpr + 'static>(run: &Run<E>, st: &mut S<E>, sect: usize, pos: Pos, k: OpCont<E>) {
    worker(
        run,
        st,
        sect,
        0,
        true,
        pos,
        OpMatch {
            range: Range::None,
            normal: Vec::new(),
            binders: Vec::new(),
        },
        k,
    )
}

/// `worker`.  `qualified` is upstream's `ms`: only the first identifier part of
/// a notation may be qualified.
fn worker<E: IsExpr + 'static>(
    run: &Run<E>,
    st: &mut S<E>,
    sect: usize,
    idx: usize,
    qualified: bool,
    pos: Pos,
    acc: OpMatch<V<E>>,
    k: OpCont<E>,
) {
    let info = &run.g.sections[sect];
    let Some(part) = info.body.get(idx) else {
        k(run, st, pos, &acc);
        return;
    };
    match part {
        NotationPart::IdPart(_) => {
            let expected = if qualified {
                info.body_parts[idx].qualified
            } else {
                info.body_parts[idx].bare
            };
            if let Some(r) = part_p(&run.input, pos, expected) {
                let mut acc = acc;
                acc.range = acc.range.fuse(&r);
                worker(run, st, sect, idx + 1, false, pos + 1, acc, k);
            }
        }
        NotationPart::HolePart { hole, .. } => {
            let hole = hole.clone();
            // `maybePlaceholder`: the placeholder alternative comes first.
            if info.split_holes && placeholder(&run.input, pos, PositionInName::Middle) {
                let mut acc2 = acc.clone();
                acc2.normal.push((
                    MaybePlaceholder::Placeholder(PositionInName::Middle),
                    hole.clone(),
                ));
                worker(run, st, sect, idx + 1, qualified, pos + 1, acc2, k.clone());
            }
            let k2 = k.clone();
            super::p_top(
                run,
                st,
                pos,
                std::rc::Rc::new(move |run, st, p1, e: &V<E>| {
                    let mut acc2 = acc.clone();
                    // An `Rc` bump, not a deep copy of the operand: the whole
                    // point of `Val`.
                    acc2.normal.push((no_placeholder(e.clone()), hole.clone()));
                    worker(run, st, sect, idx + 1, qualified, p1, acc2, k2.clone());
                }),
            );
        }
        NotationPart::WildPart(h) => {
            let mut acc = acc;
            acc.binders.push((
                mk_binding(Binder::from_name(crate::concrete::name::simple_hole())),
                h.clone(),
            ));
            worker(run, st, sect, idx + 1, qualified, pos, acc, k);
        }
        NotationPart::VarPart { position, .. } => {
            let position = position.clone();
            // `patternBinder` matches at most twice and consumes at least one
            // token, so recursing directly is fine.
            let mut results: Vec<(Pos, Binder)> = Vec::new();
            pattern_binder(&run.input, pos, |p, b| results.push((p, b)));
            for (p, b) in results {
                let mut acc2 = acc.clone();
                acc2.binders.push((mk_binding(b), position.clone()));
                worker(run, st, sect, idx + 1, qualified, p, acc2, k.clone());
            }
        }
    }
}

/// `mkBinding`: a bound variable of a notation becomes a domain-free lambda
/// binding.
fn mk_binding(b: Binder) -> LamBinding {
    LamBinding::DomainFree(Box::new(default_named_arg(b)))
}

/* -------------------------------------------------------------------------- */
/* Application                                                                */
/* -------------------------------------------------------------------------- */

/// `mkArg` from `argsP`.
///
/// ```haskell
/// mkArg e = case exprView e of
///   HiddenArgV   e -> hide (defaultArg e)
///   InstanceArgV e -> makeInstance (defaultArg e)
///   _              -> defaultArg (unnamed e)
/// ```
///
/// The default case keeps the argument `e` itself, not `unExprView` of its
/// view: that would re-derive the range of the top node, and a lambda
/// argument (`f λ x → e`) would lose its `λ` (`LamV bs e` rebuilds the range
/// as `fuseRange bs e`).
pub fn mk_arg<E: IsExpr>(e: E) -> NamedArg<E> {
    if !e.is_hiding_wrapper() {
        return default_named_arg(e);
    }
    match e.expr_view() {
        ExprView::HiddenArgV(e) => {
            let mut a = default_arg(e);
            hide(&mut a);
            a
        }
        ExprView::InstanceArgV(e) => {
            let mut a = default_arg(e);
            make_instance(&mut a);
            a
        }
        _ => unreachable!("mkArg: is_hiding_wrapper disagrees with expr_view"),
    }
}

/// `mkArg` on a *deferred* result.
///
/// `mkArg` only looks at the head constructor of the expression, and only to
/// tell `{e}` and `⦃ e ⦄` apart from everything else.  A
/// [`Val::Done`](super::Val::Done) is a token straight out of the input, so it
/// can be any shape and gets the real [`mk_arg`].  Every *other* `Val` is a
/// deferred [`OpMatch::build`] or a deferred `appP` fold, and those produce
/// only `LocalV`, `OpAppV` and `AppV` — never `HiddenArgV` or `InstanceArgV` —
/// so the answer is `defaultNamedArg` without forcing anything.
///
/// This is what keeps `mkArg` `O(1)`; forcing here would reintroduce the deep
/// copy that [`super::Val`] exists to avoid.  The default case keeps the
/// argument as it is, so only the two rare hiding cases copy the token to
/// strip its wrapper.
pub(crate) fn mk_arg_v<E: IsExpr>(v: &V<E>) -> NamedArg<V<E>> {
    match &**v {
        super::Val::Done(e) if e.is_hiding_wrapper() => crate::common::update_named_arg(
            |e| Rc::new(super::Val::Done(Rc::new(e))),
            mk_arg((**e).clone()),
        ),
        _ => default_named_arg(v.clone()),
    }
}

/// `app` from `appP`.
pub fn app<E: IsExpr>(f: E, x: NamedArg<E>) -> E {
    E::un_expr_view(ExprView::AppV(f, x))
}


/* -------------------------------------------------------------------------- */
/* The two instances                                                          */
/* -------------------------------------------------------------------------- */

use crate::concrete::{is_pattern, App, AppP, Expr, Lam, OpAppData, OpAppP};
use crate::position::fuse_ranges as fuse;

impl IsExpr for Expr {
    fn expr_view(self) -> ExprView<Expr> {
        match self {
            Expr::Ident(x) => ExprView::LocalV(*x),
            Expr::App(_, b) => {
                let App { fun, arg } = *b;
                ExprView::AppV(fun, arg)
            }
            Expr::OpApp(_, b) => {
                let OpAppData { name, names, args } = *b;
                ExprView::OpAppV(name, names, args)
            }
            Expr::HiddenArg(_, e) => ExprView::HiddenArgV(*e),
            Expr::InstanceArg(_, e) => ExprView::InstanceArgV(*e),
            Expr::Paren(_, e) => ExprView::ParenV(*e),
            Expr::Lam(_, b) => {
                let Lam { bindings, body } = *b;
                ExprView::LamV(bindings, body)
            }
            e @ Expr::Underscore(_, _) => ExprView::WildV(e),
            e => ExprView::OtherV(e),
        }
    }

    fn un_expr_view(v: ExprView<Expr>) -> Expr {
        match v {
            ExprView::LocalV(x) => Expr::Ident(Box::new(x)),
            ExprView::AppV(e1, e2) => Expr::App(
                fuse([e1.range(), e2.range()]),
                Box::new(App { fun: e1, arg: e2 }),
            ),
            ExprView::OpAppV(d, ns, es) => Expr::OpApp(
                fuse([d.range(), fuse_ranges(es.iter().map(|a| a.range()))]),
                Box::new(OpAppData {
                    name: d,
                    names: ns,
                    args: es,
                }),
            ),
            ExprView::HiddenArgV(e) => Expr::HiddenArg(e.range(), Box::new(e)),
            ExprView::InstanceArgV(e) => Expr::InstanceArg(e.range(), Box::new(e)),
            ExprView::ParenV(e) => Expr::Paren(e.range(), Box::new(e)),
            ExprView::LamV(bs, e) => Expr::Lam(
                fuse([fuse_ranges(bs.iter().map(|b| b.range())), e.range()]),
                Box::new(Lam {
                    bindings: bs,
                    body: e,
                }),
            ),
            ExprView::WildV(e) | ExprView::OtherV(e) => e,
        }
    }

    fn pattern_view(self) -> Option<Pattern> {
        is_pattern(self)
    }

    fn local_v(&self) -> Option<&QName> {
        match self {
            Expr::Ident(x) => Some(x),
            _ => None,
        }
    }

    fn is_hiding_wrapper(&self) -> bool {
        matches!(self, Expr::HiddenArg(..) | Expr::InstanceArg(..))
    }
}

impl IsExpr for Pattern {
    fn expr_view(self) -> ExprView<Pattern> {
        match self {
            Pattern::IdentP(true, x) => ExprView::LocalV(*x),
            Pattern::IdentP(false, _) => {
                unreachable!("exprView: hidden-argument pun in the operator parser")
            }
            Pattern::AppP(b) => {
                let AppP { fun, arg } = *b;
                ExprView::AppV(fun, arg)
            }
            Pattern::OpAppP(_, b) => {
                let OpAppP { name, names, args } = *b;
                let args = args.map(|a| {
                    let p = named_arg(&a).clone();
                    set_named_arg(a, no_placeholder(OpApp::Ordinary(p)))
                });
                ExprView::OpAppV(name, names, args)
            }
            Pattern::HiddenP(_, e) => ExprView::HiddenArgV(*e),
            Pattern::InstanceP(_, e) => ExprView::InstanceArgV(*e),
            Pattern::ParenP(_, e) => ExprView::ParenV(*e),
            e @ Pattern::WildP(_) => ExprView::WildV(e),
            e => ExprView::OtherV(e),
        }
    }

    fn un_expr_view(v: ExprView<Pattern>) -> Pattern {
        match v {
            ExprView::LocalV(x) => Pattern::IdentP(true, Box::new(x)),
            ExprView::AppV(e1, e2) => Pattern::AppP(Box::new(AppP { fun: e1, arg: e2 })),
            ExprView::OpAppV(d, ns, es) => {
                let ess = es.map(|a| {
                    let p = named_arg(&a).clone();
                    let p = match p {
                        MaybePlaceholder::Placeholder(_) => {
                            unreachable!("unExprView: placeholder in a pattern")
                        }
                        MaybePlaceholder::NoPlaceholder(_, OpApp::Ordinary(x)) => x,
                        MaybePlaceholder::NoPlaceholder(_, OpApp::SyntaxBindingLambda(..)) => {
                            unreachable!("unExprView: syntax-binding lambda in a pattern")
                        }
                    };
                    set_named_arg(a, p)
                });
                Pattern::OpAppP(
                    fuse([d.range(), fuse_ranges(ess.iter().map(|a| a.range()))]),
                    Box::new(OpAppP {
                        name: d,
                        names: ns,
                        args: ess,
                    }),
                )
            }
            ExprView::HiddenArgV(e) => Pattern::HiddenP(e.range(), Box::new(e)),
            ExprView::InstanceArgV(e) => Pattern::InstanceP(e.range(), Box::new(e)),
            ExprView::ParenV(e) => Pattern::ParenP(e.range(), Box::new(e)),
            ExprView::LamV(_, _) => unreachable!("unExprView: lambda in a pattern"),
            ExprView::WildV(e) | ExprView::OtherV(e) => e,
        }
    }

    fn pattern_view(self) -> Option<Pattern> {
        Some(self)
    }

    fn local_v(&self) -> Option<&QName> {
        match self {
            Pattern::IdentP(true, x) => Some(x),
            _ => None,
        }
    }

    fn is_hiding_wrapper(&self) -> bool {
        matches!(self, Pattern::HiddenP(..) | Pattern::InstanceP(..))
    }
}
