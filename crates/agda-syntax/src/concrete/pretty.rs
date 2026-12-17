//! Mirrors `Agda.Syntax.Concrete.Pretty`: the `Pretty` instances of every
//! concrete-syntax node.
//!
//! This is the module that turns a parsed program back into text, and it is
//! load-bearing for the test suite rather than a convenience: the parser's
//! error messages (`Not a valid pattern: ...`, `Illegal pattern synonym
//! argument ...`), the nicifier's (`Multiple ellipses in left-hand side ...`)
//! and a large share of the scope and type checker's embed `prettyShow` of a
//! concrete `Expr`, `Pattern` or binder, and those strings are compared byte
//! for byte against the golden `.err` files.  Every layout decision here —
//! which combinator, `sep` or `fsep` or `hsep`, and how deep the `nest` — is
//! therefore part of the specification and is transcribed, not redesigned.
//!
//! # Naming
//!
//! `Agda.Syntax.Concrete.Glyph` is re-exported by the Haskell module; here it
//! stays a separate module, [`crate::concrete::glyph`], whose `Doc`-valued
//! accessors carry a `_doc` suffix.
//!
//! # Deviation from the Haskell original
//!
//! * The `deriving instance Show ...` block at the top of the Haskell file has
//!   no counterpart: `Show` is `derive(Debug)` here and is derived at each
//!   type's definition.
//! * `attributesForModality` is monadic upstream, because it reads
//!   `--polarity` out of the option state.  `Agda.Interaction.Options` is not
//!   part of this crate, so [`attributes_for_modality`] takes the flag as a
//!   plain argument.
//! * Upstream's `NamedBinding` and `Tel` are newtypes over owned values, used
//!   only to hang a `Pretty` instance off a different layout.  Here they
//!   borrow ([`NamedBinding`], [`SmashedTel`]): pretty-printing never needs to
//!   own its input, and cloning an `Expr` to print it would make printing cost
//!   as much as parsing.
//! * `instance (Pretty a, Pretty b) => Pretty (Either a b)` becomes the
//!   instance for [`RecordAssignment`], which is what this crate calls the one
//!   `Either` the concrete syntax contains.
//! * `Pattern`'s `OpAppP` case wraps every argument in `NoPlaceholder` before
//!   handing it to `prettyOpApp`.  That wrapper is invisible to the printer
//!   (`pretty (NoPlaceholder _ e) = pretty e`), so [`pretty_op_app`] takes the
//!   already-computed argument documents plus their placeholder positions and
//!   the wrapping is skipped; see its documentation.
//! * `underscore` comes from the `Underscore` class, which this crate
//!   instantiates for identifiers but not for `Doc` — the class requires `Eq`,
//!   and `Doc` deliberately has none (comparing documents means rendering
//!   them).  It is spelled `text("_")` at its three use sites.
//! * `Declaration`'s `EtaEqualityPragma` case is absent because
//!   [`Pragma`](crate::concrete::Pragma) has no such constructor yet; the
//!   `ETA_EQUALITY` pragma is not part of the AST port.
//!
//! # Laziness
//!
//! The sharing hazard that makes a naive port of Agda's pretty-printer
//! quadratic-to-exponential lives one level down, in the layout engine: `sep`
//! and `fsep` build documents whose `Union` nodes share their tails, and every
//! rewriting pass over such a document walks that sharing.  That is solved
//! once and for all in [`crate::common::pretty`], which represents `Doc` as an
//! `Rc` graph and memoises each rewriting pass at its `Union` nodes.  This
//! module therefore only has to avoid *re-introducing* the problem, which it
//! does by never materialising an intermediate:
//!
//! * every combinator here is the engine's own, so a document is built once
//!   and each subdocument is shared by pointer rather than copied;
//! * nothing clones a syntax node in order to print it.  The two places
//!   upstream restructures its input before printing — `appView`, which peels
//!   an application spine, and `smashTel`, which merges adjacent telescope
//!   entries of equal type — are done by reference here ([`app_view_docs`],
//!   [`smash_tel`]), so printing an expression of size *n* allocates O(n)
//!   document nodes and copies no syntax at all.  (`Expr::app_view` in
//!   `concrete` consumes its argument, which is right for the parser but would
//!   force a deep clone here.)

use crate::common::aspect::Aspects;
use crate::common::pretty::{
    self, annotate, braces, colon, comma, empty, equals, fsep, hcat, hl_keyword, hl_pragma,
    hl_symbol, hsep, mparens, nest, parens, prefixed_things, pretty_show, punctuate, sep, semi,
    text, text_non_empty, vcat, Doc, Pretty,
};
use crate::common::{
    bare_name_of, default_check_modality, default_erased, default_modality, get_modality_arg_info,
    impossible, is_yes_overlap, pretty_cohesion, pretty_erased, pretty_hiding, pretty_lock,
    pretty_polarity, pretty_quantity, pretty_relevance, pretty_rewrite_ann, relevant, visible,
    Access, ArgInfo, Cohesion, Erased, HasEta, IsInstance, LensRelevance, MaybePlaceholder,
    ModalPolarity, Modality, NamedArg, Origin, PositionInName, Quantity, Relevance,
    TerminationCheck,
};
use crate::concrete::glyph::{
    arrow_doc, braces_prime_doc, dbraces_doc, empty_idiom_brkt_doc, forall_q_doc, from_arrow_doc,
    lambda_doc, left_idiom_brkt_doc, right_idiom_brkt_doc,
};
use crate::concrete::name::{IsNoName, Name, NamePart, QName};
use crate::concrete::{
    Binder, BinderNameOrigin, BoundName, Declaration, DoStmt, Expr, FieldAssignment, LHSCore,
    LamBinding, LamClause, ModuleApplication, ModuleAssignment, Occurrence, OpApp, OpenShortHand,
    Pattern, Pragma, RecordAssignment, RecordDirective, TacticAttribute, TypedBinding, WhereClause,
    LHS, RHS,
};
use crate::fixity::ThingWithFixity;

use agda_utils::List1;

/* -------------------------------------------------------------------------- */
/* Small combinators                                                          */
/* -------------------------------------------------------------------------- */

/// Lay out `[d₁, d₂, ...]` as `{ d₁ ; d₂ ⋮ }`, or as `{}` when the list is
/// empty.  `bracesAndSemicolons`.
pub fn braces_and_semicolons(ds: impl IntoIterator<Item = Doc>) -> Doc {
    let mut it = ds.into_iter();
    match it.next() {
        None => text("{}"),
        Some(d) => {
            let mut out = vec![text("{").beside_sp(d)];
            out.extend(it.map(|d| text(";").beside_sp(d)));
            out.push(text("}"));
            sep(out)
        }
    }
}

/// `prettyTactic`: prefix a document with the bound name's `@tactic`
/// attribute, if it has one.
pub fn pretty_tactic(b: &BoundName, d: Doc) -> Doc {
    pretty_tactic_attr(&b.tactic, d)
}

/// `prettyFiniteness`: prefix a document with `@finite` if the bound name is
/// finite.
pub fn pretty_finiteness(b: &BoundName, d: Doc) -> Doc {
    if b.is_finite {
        text("@finite").beside_sp(d)
    } else {
        d
    }
}

/// `prettyTactic'`.
pub fn pretty_tactic_attr(t: &TacticAttribute, d: Doc) -> Doc {
    t.pretty().beside_sp(d)
}

/// `qualifier`: prefix a document with `m.`, for the module qualifier of an
/// idiom-bracket or `do` block.
fn qualifier(x: Option<&QName>, k: Doc) -> Doc {
    match x {
        Some(x) => x.pretty().beside(pretty::dot()).beside(k),
        None => k,
    }
}

/// `underscore`, at the type `Doc`; see the module deviation note.
fn underscore() -> Doc {
    text("_")
}

impl<A: Pretty> Pretty for TacticAttribute<A> {
    fn pretty(&self) -> Doc {
        let d = self.0.as_deref().pretty();
        // `ifNull (pretty t) empty`.
        if d.is_empty() {
            empty()
        } else {
            text("@").beside(parens(hl_keyword(text("tactic")).beside_sp(d)))
        }
    }
}

impl Pretty for ThingWithFixity<Name> {
    fn pretty(&self) -> Doc {
        self.thing.pretty()
    }
}

/// Show the attributes needed to recover a modality, in long form (at-syntax
/// rather than dots).  For the default modality the result is `@ω`, not the
/// empty document, so this is what to use for a modality *outside* a binder.
/// `attributesForModality`.
///
/// Deviation: `showPolarity` is `optPolarity <$> pragmaOptions` upstream; the
/// option state is not reachable from this crate.
pub fn attributes_for_modality(m: &Modality, show_polarity: bool) -> Doc {
    let polarity = || match m.polarity.ann {
        ModalPolarity::MixedPolarity => text("@mixed"),
        ModalPolarity::Positive => text("@+"),
        ModalPolarity::Negative => text("@-"),
        ModalPolarity::StrictlyPositive => text("@++"),
        ModalPolarity::UnusedPolarity => text("@unused"),
    };
    if *m == default_check_modality() || *m == default_modality() {
        return text("@\u{3c9}").beside_sp(if show_polarity { polarity() } else { empty() });
    }
    let mut parts = Vec::with_capacity(4);
    match m.relevance {
        Relevance::Relevant(_) => {}
        Relevance::Irrelevant(_) => parts.push(text("@irrelevant")),
        Relevance::ShapeIrrelevant(_) => parts.push(text("@shape-irrelevant")),
    }
    match m.quantity {
        Quantity::Quantity0(_) => parts.push(text("@0")),
        Quantity::Quantity1(_) => parts.push(text("@1")),
        Quantity::Quantityω(_) => {}
    }
    match m.cohesion {
        Cohesion::Flat => parts.push(text("@\u{266d}")),
        Cohesion::Continuous => {}
        Cohesion::Sharp => parts.push(text("@\u{266f}")),
        Cohesion::Squash => parts.push(text("@\u{22a4}")),
    }
    parts.push(polarity());
    fsep(parts)
}

/* -------------------------------------------------------------------------- */
/* Expressions                                                                */
/* -------------------------------------------------------------------------- */

impl Pretty for OpApp<Expr> {
    fn pretty(&self) -> Doc {
        match self {
            OpApp::Ordinary(e) => e.pretty(),
            // `pretty (Lam r bs e)`, spelled out so as not to build the `Lam`.
            OpApp::SyntaxBindingLambda(_, b) => pretty_lam(&b.bindings, &b.body),
        }
    }
}

impl<A: Pretty> Pretty for MaybePlaceholder<A> {
    fn pretty(&self) -> Doc {
        match self {
            MaybePlaceholder::Placeholder(_) => text("_"),
            MaybePlaceholder::NoPlaceholder(_, e) => e.pretty(),
        }
    }
}

/// `absurd`: the brackets of an absurd lambda, `()`, `{}` or `⦃  ⦄`.
fn absurd(h: &crate::common::Hiding) -> Doc {
    use crate::common::Hiding::*;
    match h {
        NotHidden => parens(empty()),
        Instance(_) => dbraces_doc(empty()),
        Hidden => braces(empty()),
    }
}

/// `lambda <+> fsep (fmap pretty bs) <+> arrow` over `nest 2 (pretty e)`, the
/// shared body of `Lam` and `SyntaxBindingLambda`.
fn pretty_lam(bs: &List1<LamBinding>, e: &Expr) -> Doc {
    let head = lambda_doc().beside_sp(fsep(bs.iter().map(Pretty::pretty)));
    match e {
        // `Lam _ bs (AbsurdLam _ h)`.
        Expr::AbsurdLam(_, h) => head.beside_sp(absurd(h)),
        e => sep([head.beside_sp(arrow_doc()), nest(2, e.pretty())]),
    }
}

/// One argument of an application spine, as [`app_view_docs`] found it.
///
/// `appView` upstream rebuilds the spine into an `AppView` of owned
/// `NamedArg Expr`s, turning the elements of a `RawApp` head into `NamedArg`s
/// with `toNamedArg`.  That conversion is invisible to the printer:
/// `pretty (toNamedArg e)` is `pretty e` for every `e`, because
/// `Expr::HiddenArg`/`InstanceArg` print as exactly the braces `Arg`'s
/// instance would add, and `toNamedArg` leaves every other expression
/// visible and unnamed.  So a bare `RawApp` element is printed as itself.
enum AppArg<'a> {
    /// An argument of an `App` node, which already carries its hiding.
    Named(&'a NamedArg<Expr>),
    /// An element of a `RawApp` head, which carries its hiding in the
    /// expression itself.
    Bare(&'a Expr),
}

impl AppArg<'_> {
    fn pretty(&self) -> Doc {
        match self {
            AppArg::Named(a) => a.pretty(),
            AppArg::Bare(e) => e.pretty(),
        }
    }
}

/// `appView`, by reference: the head of an application spine and its
/// arguments, left to right.
fn app_view_docs(e: &Expr) -> (&Expr, Vec<AppArg<'_>>) {
    let mut spine: Vec<AppArg<'_>> = Vec::new();
    let mut cur = e;
    while let Expr::App(_, b) = cur {
        spine.push(AppArg::Named(&b.arg));
        cur = &b.fun;
    }
    spine.reverse();
    match cur {
        Expr::RawApp(_, es) => {
            let (head, rest) = es
                .as_slice()
                .split_first()
                .expect("List2: at least two elements");
            let mut args: Vec<AppArg<'_>> = rest.iter().map(AppArg::Bare).collect();
            args.append(&mut spine);
            (head, args)
        }
        head => (head, spine),
    }
}

impl Pretty for Expr {
    fn pretty(&self) -> Doc {
        match self {
            Expr::Ident(x) => x.pretty(),
            Expr::KnownIdent(nk, x) => annotate((**nk).clone(), x.pretty()),
            Expr::Lit(_, l) => l.pretty(),
            // ragda's `--rich-messages`: the whole `?n` is a hole, a named
            // meta `_n` an unsolved meta (`docs/rich-messages.md`).
            Expr::QuestionMark(_, n) if pretty::rich_messages() => pretty::annotate_aspect(
                crate::common::aspect::Aspect::Hole,
                text(match n {
                    None => "?".to_owned(),
                    Some(n) => format!("?{n}"),
                }),
            ),
            Expr::QuestionMark(_, n) => hl_symbol(text("?")).beside(match n {
                None => empty(),
                Some(n) => text(n.to_string()),
            }),
            Expr::Underscore(_, n) => match n {
                None => underscore(),
                Some(s) => pretty::rich_annotate(
                    crate::common::aspect::OtherAspect::UnsolvedMeta,
                    text(s.as_str()),
                ),
            },
            e @ Expr::App(..) => {
                let (head, args) = app_view_docs(e);
                let mut ds = vec![head.pretty()];
                ds.extend(args.iter().map(AppArg::pretty));
                fsep(ds)
            }
            Expr::RawApp(_, es) => fsep(es.as_slice().iter().map(Pretty::pretty)),
            Expr::OpApp(_, d) => fsep(pretty_op_app(
                &Aspects::default(),
                &d.name,
                &op_app_args(&d.args),
            )),
            Expr::KnownOpApp(d) => {
                fsep(pretty_op_app(&d.aspects, &d.name, &op_app_args(&d.args)))
            }
            Expr::WithApp(_, w) => {
                let mut ds = vec![w.head.pretty()];
                ds.extend(
                    w.alternatives
                        .iter()
                        .map(|e| hl_symbol(text("|")).beside_sp(e.pretty())),
                );
                fsep(ds)
            }
            Expr::HiddenArg(_, e) => braces_prime_doc(e.pretty()),
            Expr::InstanceArg(_, e) => dbraces_doc(e.pretty()),
            Expr::Lam(_, l) => pretty_lam(&l.bindings, &l.body),
            Expr::AbsurdLam(_, h) => lambda_doc().beside_sp(absurd(h)),
            Expr::ExtendedLam(_, l) => lambda_doc().beside_sp(pretty_erased(
                &l.erased,
                braces_and_semicolons(l.clauses.iter().map(Pretty::pretty)),
            )),
            Expr::Fun(_, f) => sep([
                get_modality_arg_info(&f.domain)
                    .pretty()
                    .beside_sp(f.domain.pretty())
                    .beside_sp(arrow_doc()),
                f.codomain.pretty(),
            ]),
            Expr::Pi(tel, e) => sep([
                pretty_smashed_tel(&smash_tel(tel.as_slice())).beside_sp(arrow_doc()),
                e.pretty(),
            ]),
            Expr::Let(_, l) => sep([
                hl_keyword(text("let")).beside_sp(vcat(l.decls.iter().map(Pretty::pretty))),
                match &l.body {
                    None => empty(),
                    Some(e) => hl_keyword(text("in")).beside_sp(e.pretty()),
                },
            ]),
            Expr::Paren(_, e) => parens(e.pretty()),
            Expr::IdiomBrackets(_, b) => qualifier(
                b.name.as_ref(),
                match b.exprs.as_ref() {
                    [] => empty_idiom_brkt_doc(),
                    [e] => left_idiom_brkt_doc()
                        .beside_sp(e.pretty())
                        .beside_sp(right_idiom_brkt_doc()),
                    [e, es @ ..] => left_idiom_brkt_doc()
                        .beside_sp(e.pretty())
                        .beside_sp(fsep(
                            es.iter().map(|e| text("|").beside_sp(e.pretty())),
                        ))
                        .beside_sp(right_idiom_brkt_doc()),
                },
            ),
            Expr::DoBlock(_, b) => qualifier(
                b.name.as_ref(),
                hl_keyword(text("do")).beside_sp(vcat(b.stmts.iter().map(Pretty::pretty))),
            ),
            Expr::As(_, a) => a
                .name
                .pretty()
                .beside(hl_symbol(text("@")))
                .beside(a.expr.pretty()),
            Expr::Dot(_, e) => hl_symbol(text(".")).beside(e.pretty()),
            Expr::DoubleDot(_, e) => hl_symbol(text("..")).beside(e.pretty()),
            Expr::Absurd(_) => hl_symbol(text("()")),
            Expr::Rec(_, r) => sep([
                hl_keyword(text("record")),
                braces_and_semicolons(r.assignments.iter().map(Pretty::pretty)),
            ]),
            Expr::RecUpdate(_, r) => sep([
                hl_keyword(text("record")).beside_sp(r.expr.pretty()),
                braces_and_semicolons(r.fields.iter().map(Pretty::pretty)),
            ]),
            Expr::RecWhere(_, r) => sep([
                hl_keyword(text("record")).beside_sp(hl_keyword(text("where"))),
                nest(2, vcat(r.decls.iter().map(Pretty::pretty))),
            ]),
            Expr::RecUpdateWhere(_, r) => sep([
                hl_keyword(text("record"))
                    .beside_sp(r.expr.pretty())
                    .beside_sp(hl_keyword(text("where"))),
                nest(2, vcat(r.decls.iter().map(Pretty::pretty))),
            ]),
            Expr::Quote(_) => hl_keyword(text("quote")),
            Expr::QuoteTerm(_) => hl_keyword(text("quoteTerm")),
            Expr::Unquote(_) => hl_keyword(text("unquote")),
            Expr::Tactic(_, t) => hl_keyword(text("tactic")).beside_sp(t.pretty()),
            // Andreas, 2011-10-03: print irrelevant things as `.(e)`.
            Expr::DontCare(e) => hl_symbol(text(".")).beside(parens(e.pretty())),
            Expr::Equal(_, q) => q.lhs.pretty().beside_sp(equals()).beside_sp(q.rhs.pretty()),
            Expr::Ellipsis(_) => hl_symbol(text("...")),
            Expr::Generalized(e) => e.pretty(),
            Expr::Highlighted(a, e) => annotate((**a).clone(), e.pretty()),
        }
    }
}

/// The `(document, placeholder position)` pairs [`pretty_op_app`] wants, for
/// the arguments of an `OpApp`.
fn op_app_args(
    args: &List1<NamedArg<MaybePlaceholder<OpApp<Expr>>>>,
) -> Vec<(Doc, Option<PositionInName>)> {
    args.iter()
        .map(|a| {
            let pos = match &a.thing.thing {
                MaybePlaceholder::Placeholder(p) => Some(*p),
                MaybePlaceholder::NoPlaceholder(..) => None,
            };
            (a.pretty(), pos)
        })
        .collect()
}

impl Pretty for FieldAssignment<Expr> {
    fn pretty(&self) -> Doc {
        sep([
            self.name.pretty().beside_sp(equals()),
            nest(2, self.expr.pretty()),
        ])
    }
}

impl Pretty for FieldAssignment<Pattern> {
    fn pretty(&self) -> Doc {
        sep([
            self.name.pretty().beside_sp(equals()),
            nest(2, self.expr.pretty()),
        ])
    }
}

/// `instance (Pretty a, Pretty b) => Pretty (Either a b)`, at the one
/// instantiation the concrete syntax uses.
impl Pretty for RecordAssignment {
    fn pretty(&self) -> Doc {
        match self {
            RecordAssignment::FieldAssignment(f) => f.pretty(),
            RecordAssignment::ModuleAssignment(m) => m.pretty(),
        }
    }
}

impl Pretty for ModuleAssignment {
    fn pretty(&self) -> Doc {
        let mut ds = vec![self.qname.pretty()];
        ds.extend(self.expr.iter().map(Pretty::pretty));
        fsep(ds).beside_sp(self.import_dir.pretty())
    }
}

impl Pretty for LamClause {
    fn pretty(&self) -> Doc {
        sep([
            fsep(self.lhs.iter().map(Pretty::pretty)),
            nest(
                2,
                match &self.rhs {
                    RHS::RHS(e) => arrow_doc().beside_sp(e.pretty()),
                    RHS::AbsurdRHS => empty(),
                },
            ),
        ])
    }
}

// Andreas, 2024-02-25: Q: can we always ignore the tactic and the finiteness
// here?
impl Pretty for BoundName {
    fn pretty(&self) -> Doc {
        self.name.pretty()
    }
}

/* -------------------------------------------------------------------------- */
/* Binders                                                                    */
/* -------------------------------------------------------------------------- */

/// A binder printed with or without its hiding.  `NamedBinding`.
///
/// Deviation: borrows the binder instead of owning it.
pub struct NamedBinding<'a> {
    /// `withHiding`.
    pub with_hiding: bool,
    /// `namedBinding`.
    pub binding: &'a NamedArg<Binder>,
}

/// `isLabeled`: the label of a hidden argument, when it differs from the name
/// bound.  Labels on visible arguments are ignored.
pub fn is_labeled(x: &NamedArg<Binder>) -> Option<&'static str> {
    if visible(x) {
        return None;
    }
    let l = bare_name_of(x)?;
    let l = l.as_str();
    if l == x.thing.thing.name.name.to_raw_name() {
        None
    } else {
        Some(l)
    }
}

impl<A: Pretty> Pretty for Binder<A> {
    fn pretty(&self) -> Doc {
        match self.name_origin {
            BinderNameOrigin::UserBinderName => match &self.pattern {
                None => self.name.pretty(),
                Some(pat) => self
                    .name
                    .pretty()
                    .beside_sp(text("@").beside_sp(parens(pat.pretty()))),
            },
            BinderNameOrigin::InsertedBinderName => match &self.pattern {
                Some(pat) => parens(pat.pretty()),
                None => self.name.pretty(),
            },
        }
    }
}

impl Pretty for NamedBinding<'_> {
    fn pretty(&self) -> Doc {
        let x = self.binding;
        let info = &x.info;
        let m = &info.modality;
        let bound = &x.thing.thing.name;

        let coh = m.cohesion.pretty();
        let qnt = m.quantity.pretty();
        let pol = m.polarity.pretty();
        let tac = bound.tactic.pretty();
        let lck = info.annotation.lock.pretty();
        let rw = info.annotation.rewrite.pretty();

        // `isLabeled` looks at the argument name and the bound name; `pretty
        // xb` also prints the binder's pattern.
        let mut d = x.thing.thing.pretty();
        if let Some(l) = is_labeled(x) {
            d = text(l).beside_sp(equals().beside_sp(d));
        }

        if !self.with_hiding {
            return d;
        }

        // Parentheses are needed when an `@...` attribute is printed.
        let needs_parens = !(coh.is_empty()
            && qnt.is_empty()
            && lck.is_empty()
            && tac.is_empty()
            && pol.is_empty());
        let d = rw.beside_sp(d);
        let d = tac.beside_sp(d);
        let d = lck.beside_sp(d);
        let d = pol.beside_sp(d);
        let d = qnt.beside_sp(d);
        let d = coh.beside_sp(d);
        let d = pretty_hiding(info, |d| mparens(needs_parens, d), d);
        pretty_relevance(info, d)
    }
}

impl Pretty for LamBinding {
    fn pretty(&self) -> Doc {
        match self {
            LamBinding::DomainFree(x) => NamedBinding {
                with_hiding: true,
                binding: x,
            }
            .pretty(),
            LamBinding::DomainFull(b) => b.pretty(),
        }
    }
}

/// The `TBind` half of `instance Pretty TypedBinding`, shared with
/// [`SmashedTel`], whose entries hold borrowed binder lists.
fn pretty_tbind(xs: &[&NamedArg<Binder>], e: &Expr) -> Doc {
    // `pretty (TBind _ xs (Underscore _ Nothing))`: a telescope entry with no
    // type prints as a bare list of binders.
    if matches!(e, Expr::Underscore(_, None)) {
        return fsep(xs.iter().map(|x| {
            NamedBinding {
                with_hiding: true,
                binding: x,
            }
            .pretty()
        }));
    }
    fsep(group_binds(xs).into_iter().map(|ys| {
        let y = ys[0];
        let bound = &y.thing.thing.name;
        let d = sep([
            fsep(ys.iter().map(|x| {
                NamedBinding {
                    with_hiding: false,
                    binding: x,
                }
                .pretty()
            })),
            colon().beside_sp(e.pretty()),
        ]);
        let d = pretty_rewrite_ann(&y.info, d);
        let d = pretty_tactic(bound, d);
        let d = pretty_polarity(&y.info, d);
        let d = pretty_lock(&y.info, d);
        let d = pretty_quantity(&y.info, d);
        let d = pretty_cohesion(&y.info, d);
        let d = pretty_finiteness(bound, d);
        let d = pretty_hiding(&y.info, parens, d);
        pretty_relevance(&y.info, d)
    }))
}

/// `groupBinds`: split a binder list into maximal runs of binders that share
/// their `ArgInfo` and carry no label.
fn group_binds<'a, 'b>(xs: &'b [&'a NamedArg<Binder>]) -> Vec<Vec<&'a NamedArg<Binder>>> {
    let mut out: Vec<Vec<&'a NamedArg<Binder>>> = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let x = xs[i];
        if is_labeled(x).is_some() {
            out.push(vec![x]);
            i += 1;
            continue;
        }
        let mut group = vec![x];
        i += 1;
        // `same x y = getArgInfo x == getArgInfo y && isNothing (isLabeled y)`.
        while i < xs.len() && xs[i].info == x.info && is_labeled(xs[i]).is_none() {
            group.push(xs[i]);
            i += 1;
        }
        out.push(group);
    }
    out
}

impl Pretty for TypedBinding<Expr> {
    fn pretty(&self) -> Doc {
        match self {
            TypedBinding::TLet(_, ds) => parens(
                hl_keyword(text("let")).beside_sp(vcat(ds.iter().map(Pretty::pretty))),
            ),
            TypedBinding::TBind(_, b) => {
                let xs: Vec<&NamedArg<Binder>> = b.binders.iter().collect();
                pretty_tbind(&xs, &b.ty)
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Telescopes                                                                 */
/* -------------------------------------------------------------------------- */

/// One entry of a telescope after [`smash_tel`] has merged adjacent entries of
/// equal type.  Borrows throughout: upstream rebuilds `TBind`s, which would
/// mean cloning the binder lists and the type.
pub enum TelEntry<'a> {
    /// `TBind`: binders sharing a type.
    Bind(Vec<&'a NamedArg<Binder>>, &'a Expr),
    /// `TLet`.
    Let(&'a List1<Declaration>),
}

impl TelEntry<'_> {
    fn pretty(&self) -> Doc {
        match self {
            TelEntry::Bind(xs, e) => pretty_tbind(xs, e),
            TelEntry::Let(ds) => parens(
                hl_keyword(text("let")).beside_sp(vcat(ds.iter().map(Pretty::pretty))),
            ),
        }
    }

    /// `isMeta`: an entry whose type is an unnamed `_`.
    fn is_meta(&self) -> bool {
        matches!(self, TelEntry::Bind(_, Expr::Underscore(_, None)))
    }
}

/// `smashTel`: merge adjacent `TBind`s whose types print the same, so that
/// `(x : A) (y : A)` comes out as `(x y : A)`.
pub fn smash_tel(tel: &[TypedBinding]) -> Vec<TelEntry<'_>> {
    let mut out: Vec<TelEntry<'_>> = Vec::with_capacity(tel.len());
    for b in tel {
        match b {
            TypedBinding::TLet(_, ds) => out.push(TelEntry::Let(ds)),
            TypedBinding::TBind(_, b) => {
                // `prettyShow e == prettyShow e'`, exactly as upstream: the
                // types are compared by their rendering, not structurally.
                let mergeable = match out.last() {
                    Some(TelEntry::Bind(_, e)) => pretty_show(*e) == pretty_show(&b.ty),
                    _ => false,
                };
                if mergeable {
                    let Some(TelEntry::Bind(xs, _)) = out.last_mut() else {
                        unreachable!("just checked")
                    };
                    xs.extend(b.binders.iter());
                } else {
                    out.push(TelEntry::Bind(b.binders.iter().collect(), &b.ty));
                }
            }
        }
    }
    out
}

/// `instance Pretty Tel`: a telescope, prefixed with `∀` if any of its entries
/// has no type.
pub fn pretty_smashed_tel(tel: &[TelEntry<'_>]) -> Doc {
    let ds = fsep(tel.iter().map(TelEntry::pretty));
    if tel.iter().any(TelEntry::is_meta) {
        forall_q_doc().beside_sp(ds)
    } else {
        ds
    }
}

/// `newtype Tel`, for printing a telescope that has already been smashed.
///
/// Deviation: borrows, and is a thin wrapper around [`pretty_smashed_tel`].
pub struct SmashedTel<'a>(pub &'a [TelEntry<'a>]);

impl Pretty for SmashedTel<'_> {
    fn pretty(&self) -> Doc {
        pretty_smashed_tel(self.0)
    }
}

/* -------------------------------------------------------------------------- */
/* Left- and right-hand sides                                                 */
/* -------------------------------------------------------------------------- */

impl Pretty for RHS<Expr> {
    fn pretty(&self) -> Doc {
        match self {
            RHS::RHS(e) => equals().beside_sp(e.pretty()),
            RHS::AbsurdRHS => empty(),
        }
    }
}

impl Pretty for WhereClause {
    fn pretty(&self) -> Doc {
        match self {
            WhereClause::NoWhere => empty(),
            WhereClause::AnyWhere(_, ds) => {
                // `AnyWhere _ [Module _ NotErased{} x [] ds] | isNoName
                // (unqualify x)`: an anonymous `module _ where` that the
                // parser inserted is unwrapped, and its declarations printed
                // directly under the `where`.
                let inner: &[Declaration] = match ds.as_ref() {
                    [Declaration::Module(_, m)]
                        if matches!(m.erased, Erased::NotErased(_))
                            && m.telescope.is_empty()
                            && m.name.unqualify().is_no_name() =>
                    {
                        &m.decls
                    }
                    ds => ds,
                };
                vcat([
                    hl_keyword(text("where")),
                    nest(2, vcat(inner.iter().map(Pretty::pretty))),
                ])
            }
            WhereClause::SomeWhere(_, w) => {
                let mut hd = Vec::with_capacity(4);
                // `privateWhenUserWritten`.
                if let Access::PrivateAccess(_, Origin::UserWritten) = &w.access {
                    hd.push(hl_keyword(text("private")));
                }
                hd.push(hl_keyword(text("module")));
                hd.push(pretty_erased(&w.erased, w.name.pretty()));
                hd.push(hl_keyword(text("where")));
                vcat([
                    hsep(hd),
                    nest(2, vcat(w.decls.iter().map(Pretty::pretty))),
                ])
            }
        }
    }
}

impl Pretty for LHS {
    fn pretty(&self) -> Doc {
        sep([
            self.original_pattern.pretty(),
            nest(
                2,
                if self.rewrite_eqn.is_empty() {
                    empty()
                } else {
                    fsep(self.rewrite_eqn.iter().map(Pretty::pretty))
                },
            ),
            nest(
                2,
                prefixed_things(
                    hl_keyword(text("with")),
                    self.with_expr
                        .iter()
                        .map(|w| {
                            let e = w.thing.pretty();
                            match &w.name {
                                None => e,
                                Some(n) => n.pretty().beside_sp(colon()).beside_sp(e),
                            }
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

impl Pretty for LHSCore {
    fn pretty(&self) -> Doc {
        match self {
            LHSCore::LHSHead(h) => {
                let mut ds = vec![h.def_name.pretty()];
                ds.extend(h.pats.iter().map(|p| parens(p.pretty())));
                sep(ds)
            }
            LHSCore::LHSProj(p) => {
                let mut ds = vec![p.destructor.pretty()];
                ds.extend(p.pats_left.iter().map(|q| parens(q.pretty())));
                ds.push(parens(p.focus.pretty()));
                ds.extend(p.pats.iter().map(|q| parens(q.pretty())));
                sep(ds)
            }
            LHSCore::LHSWith(w) => {
                // Transcribed literally, including the bug.  Upstream is
                //
                //     doc = sep $ pretty h <$ fmap ((pipe <+>) . pretty) wps
                //
                // and `(<$)` is `Data.Functor`'s — `a <$ f = fmap (const a) f`
                // — not `List1.(<|)`, which is what the parallel `WithApp`
                // case of `Pretty Expr` uses and what was surely meant here.
                // So the with-patterns are *discarded* and the head is
                // repeated once per pattern: `f | p | q` prints as `f f f`.
                //
                // This is deliberate.  These strings are compared byte for
                // byte against Agda's own output, so printing the intended
                // `f | p | q` here would be a silent divergence, which costs
                // more than reproducing a cosmetic upstream bug.  Fix it when
                // upstream does, and not before.
                let doc = sep(std::iter::repeat_n(
                    w.head.pretty(),
                    w.with_patterns.len(),
                ));
                if w.pats.is_empty() {
                    doc
                } else {
                    let mut ds = vec![parens(doc)];
                    ds.extend(w.pats.iter().map(|p| parens(p.pretty())));
                    sep(ds)
                }
            }
            LHSCore::LHSEllipsis(..) => text("..."),
        }
    }
}

impl Pretty for ModuleApplication {
    fn pretty(&self) -> Doc {
        match self {
            ModuleApplication::SectionApp(_, a) => {
                let mut ds: Vec<Doc> = a.telescope.iter().map(Pretty::pretty).collect();
                ds.push(equals());
                ds.push(a.name.pretty());
                ds.extend(a.args.iter().map(Pretty::pretty));
                fsep(ds)
            }
            ModuleApplication::RecordModuleInstance(_, x) => equals()
                .beside_sp(x.pretty())
                .beside_sp(text("{{...}}")),
        }
    }
}

impl Pretty for DoStmt {
    fn pretty(&self) -> Doc {
        match self {
            DoStmt::DoBind(_, b) => {
                let cs = if b.clauses.is_empty() {
                    empty()
                } else {
                    hl_keyword(text("where"))
                        .hang_2(vcat(b.clauses.iter().map(Pretty::pretty)))
                };
                b.pattern
                    .pretty()
                    .beside_sp(from_arrow_doc())
                    .hang_2(b.expr.pretty())
                    .hang_2(cs)
            }
            DoStmt::DoThen(e) => e.pretty(),
            DoStmt::DoLet(_, ds) => {
                hl_keyword(text("let")).beside_sp(vcat(ds.iter().map(Pretty::pretty)))
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Declarations                                                               */
/* -------------------------------------------------------------------------- */

/// `TypeSig i tac x e`, factored out because `FieldSig` prints itself by
/// printing a `TypeSig` with the relevance cleared.
fn pretty_type_sig(i: &ArgInfo, tac: &TacticAttribute, x: &Name, e: &Expr) -> Doc {
    let d = x.pretty().beside_sp(colon());
    let d = pretty_polarity(i, d);
    let d = pretty_quantity(i, d);
    let d = pretty_cohesion(i, d);
    let d = pretty_relevance(i, d);
    sep([pretty_tactic_attr(tac, d), nest(2, e.pretty())])
}

/// `namedBlock`.
fn named_block(s: &str, ds: &[Declaration]) -> Doc {
    sep([
        hl_keyword(text(s)),
        nest(2, vcat(ds.iter().map(Pretty::pretty))),
    ])
}

impl Pretty for Declaration {
    fn pretty_list(xs: &[Self]) -> Doc {
        vcat(xs.iter().map(Pretty::pretty))
    }

    fn pretty(&self) -> Doc {
        match self {
            Declaration::TypeSig(t) => pretty_type_sig(&t.info, &t.tactic, &t.name, &t.ty),
            Declaration::FieldSig(f) => {
                let i = &f.ty.info;
                // Relevance is printed before hiding, so it has to be cleared
                // before the rest of the attributes go through `TypeSig`.
                let mut i_relevant = i.clone();
                i_relevant.set_relevance(relevant());
                let d = pretty_type_sig(&i_relevant, &f.tactic, &f.name, &f.ty.thing);
                let d = pretty_hiding(i, |d| d, d);
                let d = pretty_relevance(i, d);
                // `mkOverlap`.
                let d = if is_yes_overlap(i) {
                    hl_keyword(text("overlap")).beside_sp(d)
                } else {
                    d
                };
                // `mkInst`.
                match &f.instance {
                    IsInstance::InstanceDef(_) => {
                        sep([hl_keyword(text("instance")), nest(2, d)])
                    }
                    IsInstance::NotInstanceDef => d,
                }
            }
            Declaration::Field(_, fs) => sep([
                hl_keyword(text("field")),
                nest(2, vcat(fs.iter().map(Pretty::pretty))),
            ]),
            Declaration::FunClause(c) => sep([
                get_modality_arg_info(&c.info).pretty(),
                c.lhs.pretty(),
                nest(2, c.rhs.pretty()),
            ])
            .above(nest(2, c.where_clause.pretty())),
            Declaration::DataSig(_, d) => sep([
                hsep([
                    hl_keyword(text("data")),
                    pretty_erased(&d.erased, d.name.pretty()),
                    fsep(d.params.iter().map(Pretty::pretty)),
                ]),
                nest(2, hsep([colon(), d.ty.pretty()])),
            ]),
            Declaration::Data(_, d) => sep([
                hsep([
                    hl_keyword(text("data")),
                    pretty_erased(&d.erased, d.name.pretty()),
                    fsep(d.params.iter().map(Pretty::pretty)),
                ]),
                nest(
                    2,
                    hsep([colon(), d.ty.pretty(), hl_keyword(text("where"))]),
                ),
            ])
            .above(nest(2, vcat(d.constructors.iter().map(Pretty::pretty)))),
            Declaration::DataDef(_, d) => sep([
                hsep([
                    hl_keyword(text("data")),
                    d.name.pretty(),
                    fsep(d.params.iter().map(Pretty::pretty)),
                ]),
                nest(2, hl_keyword(text("where"))),
            ])
            .above(nest(2, vcat(d.constructors.iter().map(Pretty::pretty)))),
            Declaration::RecordSig(_, r) => sep([
                hsep([
                    hl_keyword(text("record")),
                    pretty_erased(&r.erased, r.name.pretty()),
                    fsep(r.params.iter().map(Pretty::pretty)),
                ]),
                nest(2, hsep([colon(), r.ty.pretty()])),
            ]),
            Declaration::Record(_, r) => p_record(
                &r.erased,
                &r.name,
                &r.directives,
                &r.params,
                Some(&r.ty),
                &r.decls,
            ),
            Declaration::RecordDef(_, r) => p_record(
                &default_erased(),
                &r.name,
                &r.directives,
                &r.params,
                None,
                &r.decls,
            ),
            Declaration::Infix(i) => i.fixity.pretty().beside_sp(fsep(punctuate(
                comma(),
                i.names.iter().map(Pretty::pretty),
            ))),
            Declaration::Syntax(s) => hl_keyword(text("syntax"))
                .beside_sp(s.name.pretty())
                .beside_sp(text("...")),
            Declaration::PatternSyn(_, p) => hl_keyword(text("pattern"))
                .beside_sp(p.name.pretty())
                .beside_sp(fsep(p.args.iter().map(Pretty::pretty)))
                .beside_sp(equals())
                .beside_sp(p.pattern.pretty()),
            Declaration::Mutual(_, ds) => named_block("mutual", ds),
            Declaration::InterleavedMutual(_, ds) => named_block("interleaved mutual", ds),
            Declaration::LoneConstructor(_, ds) => named_block("data _ where", ds),
            Declaration::Abstract(_, ds) => named_block("abstract", ds),
            Declaration::Private(_, _, ds) => named_block("private", ds),
            Declaration::InstanceB(_, ds) => named_block("instance", ds),
            Declaration::Macro(_, ds) => named_block("macro", ds),
            Declaration::Postulate(_, ds) => named_block("postulate", ds),
            Declaration::Primitive(_, ds) => named_block("primitive", ds),
            Declaration::Generalize(_, ds) => named_block("variable", ds),
            Declaration::Opaque(_, ds) => named_block("opaque", ds),
            Declaration::Unfolding(_, rs) => hl_keyword(text("unfolding")).beside_sp(braces(
                fsep(punctuate(semi(), rs.iter().map(Pretty::pretty))),
            )),
            Declaration::Module(_, m) => hsep([
                hl_keyword(text("module")),
                pretty_erased(&m.erased, m.name.pretty()),
                fsep(m.telescope.iter().map(Pretty::pretty)),
                hl_keyword(text("where")),
            ])
            .above(nest(2, vcat(m.decls.iter().map(Pretty::pretty)))),
            Declaration::ModuleMacro(_, m) => match &m.application {
                ModuleApplication::SectionApp(_, a)
                    if matches!(m.erased, Erased::NotErased(_))
                        && matches!(m.open, OpenShortHand::DoOpen(_))
                        && a.telescope.is_empty()
                        && m.name.is_no_name() =>
                {
                    let mut ds = vec![a.name.pretty()];
                    ds.extend(a.args.iter().map(Pretty::pretty));
                    sep([
                        m.open.pretty(),
                        nest(2, fsep(ds)),
                        nest(4, m.directive.pretty()),
                    ])
                }
                ModuleApplication::SectionApp(_, a) => {
                    let mut ds = vec![equals(), a.name.pretty()];
                    ds.extend(a.args.iter().map(Pretty::pretty));
                    ds.push(m.directive.pretty());
                    sep([
                        m.open
                            .pretty()
                            .beside_sp(hl_keyword(text("module")))
                            .beside_sp(pretty_erased(&m.erased, m.name.pretty()))
                            .beside_sp(fsep(a.telescope.iter().map(Pretty::pretty))),
                        nest(2, fsep(ds)),
                    ])
                }
                ModuleApplication::RecordModuleInstance(_, rec) => sep([
                    m.open
                        .pretty()
                        .beside_sp(hl_keyword(text("module")))
                        .beside_sp(pretty_erased(&m.erased, m.name.pretty())),
                    nest(
                        2,
                        equals().beside_sp(rec.pretty()).beside_sp(text("{{...}}")),
                    ),
                ]),
            },
            Declaration::Open(_, o) => hsep([
                hl_keyword(text("open")),
                o.name.pretty(),
                o.directive.pretty(),
            ]),
            Declaration::Import(i) => hsep([
                i.open.pretty(),
                hl_keyword(text("import")),
                i.name.pretty(),
                match &i.as_or_args {
                    crate::concrete::ImportAs::AsName(x) => {
                        hl_keyword(text("as")).beside_sp(x.name.pretty())
                    }
                    crate::concrete::ImportAs::RawOpenArgs(args) => {
                        fsep(args.iter().map(Pretty::pretty))
                    }
                },
                i.directive.pretty(),
            ]),
            Declaration::UnquoteDecl(_, u) => sep([
                hl_keyword(text("unquoteDecl"))
                    .beside_sp(fsep(u.names.iter().map(Pretty::pretty)))
                    .beside_sp(equals()),
                nest(2, u.expr.pretty()),
            ]),
            Declaration::UnquoteDef(_, u) => sep([
                hl_keyword(text("unquoteDef"))
                    .beside_sp(fsep(u.names.iter().map(Pretty::pretty)))
                    .beside_sp(equals()),
                nest(2, u.expr.pretty()),
            ]),
            Declaration::UnquoteData(_, u) => sep([
                hl_keyword(text("unquoteData"))
                    .beside_sp(u.name.pretty())
                    .beside_sp(fsep(u.constructors.iter().map(Pretty::pretty)))
                    .beside_sp(equals()),
                nest(2, u.expr.pretty()),
            ]),
            Declaration::Pragma(p) => {
                sep([text("{-#").beside_sp(p.pretty()), text("#-}")])
            }
        }
    }
}

/// `pHasEta0`.
pub fn p_has_eta0(e: &HasEta<()>) -> Doc {
    match e {
        HasEta::YesEta => hl_keyword(text("eta-equality")),
        HasEta::NoEta(()) => hl_keyword(text("no-eta-equality")),
    }
}

impl Pretty for RecordDirective {
    fn pretty(&self) -> Doc {
        p_record_directive(self)
    }
}

/// `pRecordDirective`.
pub fn p_record_directive(d: &RecordDirective) -> Doc {
    match d {
        RecordDirective::Induction(ind) => ind.thing.pretty(),
        RecordDirective::Constructor(n, inst) => hsep([
            match inst {
                IsInstance::InstanceDef(_) => hl_keyword(text("instance")),
                IsInstance::NotInstanceDef => empty(),
            },
            hl_keyword(text("constructor")),
            n.pretty(),
        ]),
        RecordDirective::Eta(eta) => p_has_eta0(&eta.thing),
        RecordDirective::PatternOrCopattern(_) => hl_keyword(text("pattern")),
    }
}

/// `pRecord`.
pub fn p_record(
    erased: &Erased,
    x: &Name,
    directives: &[RecordDirective],
    tel: &[LamBinding],
    me: Option<&Expr>,
    ds: &[Declaration],
) -> Doc {
    let p_type = match me {
        Some(e) => hsep([colon(), e.pretty(), hl_keyword(text("where"))]),
        None => hl_keyword(text("where")),
    };
    vcat([
        sep([
            hsep([
                hl_keyword(text("record")),
                pretty_erased(erased, x.pretty()),
                fsep(tel.iter().map(Pretty::pretty)),
            ]),
            nest(2, p_type),
        ]),
        nest(
            2,
            vcat(
                directives
                    .iter()
                    .map(Pretty::pretty)
                    .chain(ds.iter().map(Pretty::pretty)),
            ),
        ),
    ])
}

impl Pretty for OpenShortHand {
    fn pretty(&self) -> Doc {
        match self {
            OpenShortHand::DoOpen(_) => hl_keyword(text("open")),
            OpenShortHand::DontOpen => empty(),
        }
    }
}

impl Pretty for Occurrence {
    fn pretty(&self) -> Doc {
        text(match self {
            Occurrence::Unused => "_",
            Occurrence::Mixed => "*",
            Occurrence::JustNeg => "-",
            Occurrence::JustPos => "+",
            Occurrence::StrictPos => "++",
            Occurrence::GuardPos => "g+",
        })
    }
}

impl Pretty for Pragma {
    fn pretty(&self) -> Doc {
        match self {
            Pragma::OptionsPragma(_, opts) => {
                let mut ds = vec![hl_keyword(text("OPTIONS"))];
                ds.extend(opts.iter().map(|o| hl_pragma(text(o))));
                fsep(ds)
            }
            Pragma::BuiltinPragma(_, b, x) => hsep([
                hl_keyword(text("BUILTIN")),
                hl_pragma(text(b.thing.as_str())),
                x.pretty(),
            ]),
            Pragma::RewritePragma(_, _, xs) => hsep([
                hl_keyword(text("REWRITE")),
                hsep(xs.iter().map(Pretty::pretty)),
            ]),
            Pragma::CompilePragma(_, c) => hsep([
                hl_keyword(text("COMPILE")),
                text(c.backend.thing.as_str()),
                c.name.pretty(),
                text_non_empty(&c.text),
            ]),
            Pragma::ForeignPragma(_, f) => vcat(
                std::iter::once(hsep([
                    hl_keyword(text("FOREIGN")),
                    text(f.backend.thing.as_str()),
                ]))
                .chain(haskell_lines(&f.code).into_iter().map(text)),
            ),
            Pragma::StaticPragma(_, i) => hsep([hl_keyword(text("STATIC")), i.pretty()]),
            Pragma::InjectivePragma(_, i) => {
                hsep([hl_keyword(text("INJECTIVE")), i.pretty()])
            }
            Pragma::InjectiveForInferencePragma(_, i) => hsep([
                hl_keyword(text("INJECTIVE_FOR_INFERENCE")),
                i.pretty(),
            ]),
            Pragma::InlinePragma(_, true, i) => {
                hsep([hl_keyword(text("INLINE")), i.pretty()])
            }
            Pragma::InlinePragma(_, false, i) => {
                hsep([hl_keyword(text("NOINLINE")), i.pretty()])
            }
            Pragma::NotProjectionLikePragma(_, i) => {
                hsep([hl_keyword(text("NOT_PROJECTION_LIKE")), i.pretty()])
            }
            Pragma::ImpossiblePragma(_, strs) => hsep(
                std::iter::once(hl_keyword(text("IMPOSSIBLE")))
                    .chain(strs.iter().map(text)),
            ),
            Pragma::EtaPragma(_, x) => hsep([hl_keyword(text("ETA")), x.pretty()]),
            // Upstream `Pretty.hs:583`: `hsep $ [hlKeyword "ETA_EQUALITY"]`.
            Pragma::EtaEqualityPragma(_) => hsep([hl_keyword(text("ETA_EQUALITY"))]),
            Pragma::TerminationCheckPragma(_, tc) => match &**tc {
                TerminationCheck::TerminationCheck => {
                    impossible("Pretty Pragma: TerminationCheck")
                }
                TerminationCheck::NoTerminationCheck => {
                    hl_keyword(text("NO_TERMINATION_CHECK"))
                }
                TerminationCheck::NonTerminating => hl_keyword(text("NON_TERMINATING")),
                TerminationCheck::Terminating => hl_keyword(text("TERMINATING")),
                TerminationCheck::TerminationMeasure(_, x) => {
                    hsep([hl_keyword(text("MEASURE")), x.pretty()])
                }
            },
            Pragma::NoCoverageCheckPragma(_) => hl_keyword(text("NON_COVERING")),
            Pragma::WarningOnUsage(_, nm, s) => hsep([
                hl_keyword(text("WARNING_ON_USAGE")),
                nm.pretty(),
                hl_pragma(text(crate::literal::show_text(s))),
            ]),
            Pragma::WarningOnImport(_, s) => hsep([
                hl_keyword(text("WARNING_ON_IMPORT")),
                hl_pragma(text(crate::literal::show_text(s))),
            ]),
            Pragma::CatchallPragma(_) => hl_keyword(text("CATCHALL")),
            Pragma::DisplayPragma(_, d) => hl_keyword(text("DISPLAY")).beside_sp(sep([
                d.lhs.pretty().beside_sp(equals()),
                nest(2, d.rhs.pretty()),
            ])),
            Pragma::NoPositivityCheckPragma(_) => hl_keyword(text("NO_POSITIVITY_CHECK")),
            Pragma::PolarityPragma(_, p) => hsep(
                [hl_keyword(text("POLARITY")), p.name.pretty()]
                    .into_iter()
                    .chain(p.occurrences.iter().map(Pretty::pretty)),
            ),
            Pragma::NoUniverseCheckPragma(_) => hl_keyword(text("NO_UNIVERSE_CHECK")),
            Pragma::OverlapPragma(_, x, m) => hsep([m.pretty(), x.as_ref().pretty()]),
        }
    }
}

/// Haskell's `lines`, needed by the `FOREIGN` pragma.  (Not exported by
/// `crate::common::pretty`, which keeps its own copy private.)
fn haskell_lines(s: &str) -> Vec<&str> {
    if s.is_empty() {
        return Vec::new();
    }
    let mut v: Vec<&str> = s.split('\n').collect();
    if s.ends_with('\n') {
        v.pop();
    }
    v
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

impl Pretty for Pattern {
    fn pretty_list(xs: &[Self]) -> Doc {
        fsep(xs.iter().map(Pretty::pretty))
    }

    fn pretty(&self) -> Doc {
        match self {
            Pattern::IdentP(_, x) => x.pretty(),
            Pattern::AppP(a) => sep([a.fun.pretty(), nest(2, a.arg.pretty())]),
            Pattern::RawAppP(_, ps) => fsep(ps.as_slice().iter().map(Pretty::pretty)),
            Pattern::OpAppP(_, o) => {
                // The `NoPlaceholder` wrapper upstream adds is invisible to
                // the printer; see the module deviation note.
                let args: Vec<(Doc, Option<PositionInName>)> =
                    o.args.iter().map(|a| (a.pretty(), None)).collect();
                fsep(pretty_op_app(&Aspects::default(), &o.name, &args))
            }
            Pattern::HiddenP(_, p) => braces_prime_doc(p.pretty()),
            Pattern::InstanceP(_, p) => dbraces_doc(p.pretty()),
            Pattern::ParenP(_, p) => parens(p.pretty()),
            Pattern::WildP(_) => underscore(),
            Pattern::AsP(_, a) => a
                .name
                .pretty()
                .beside(hl_symbol(text("@")))
                .beside(a.pattern.pretty()),
            Pattern::DotP(_, d) => text(".").beside(d.expr.pretty()),
            Pattern::AbsurdP(_) => text("()"),
            Pattern::LitP(_, l) => l.pretty(),
            Pattern::QuoteP(_) => hl_keyword(text("quote")),
            Pattern::RecP(_, r) => sep([
                hl_keyword(text("record")),
                braces_and_semicolons(r.fields.iter().map(Pretty::pretty)),
            ]),
            Pattern::EqualP(_, es) => sep(es.iter().map(|(e1, e2)| {
                parens(sep([e1.pretty(), equals(), e2.pretty()]))
            })),
            Pattern::EllipsisP(..) => text("..."),
            Pattern::WithP(_, p) => text("|").beside_sp(p.pretty()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Operator applications                                                      */
/* -------------------------------------------------------------------------- */

/// `prettyOpApp`: interleave the parts of a (possibly qualified) operator name
/// with its arguments, splicing section underscores onto their neighbours
/// without intervening whitespace.
///
/// # Deviation from the Haskell original
///
/// Upstream takes `List1 (NamedArg (MaybePlaceholder a))` and calls `pretty` on
/// each argument itself.  Here the caller passes the already-rendered argument
/// documents paired with their placeholder position (`None` for a real
/// argument), which is all this function ever looks at.  That lets `Pattern`'s
/// `OpAppP` case skip wrapping each of its arguments in a `NoPlaceholder` —
/// a wrapper whose only purpose upstream is to satisfy the type, since
/// `pretty (NoPlaceholder _ e) = pretty e`.
pub fn pretty_op_app(
    asp: &Aspects,
    q: &QName,
    es: &[(Doc, Option<PositionInName>)],
) -> Vec<Doc> {
    // `ms`: the module part of the name.
    let parts = q.qname_parts();
    let ms: &[Name] = parts.init();
    // `xs`: the concrete name, an alternation of `Id` and `Hole`.
    let xs: &[NamePart] = match parts.last() {
        Name::Name { parts, .. } => parts.as_slice(),
        Name::NoName { .. } => {
            impossible("prettyOpApp: operator with no name")
        }
    };

    /// Qualify a document with a module prefix, then drop the prefix: only the
    /// leftmost name part (or section hole, see #3072) carries it.
    fn qual(ms: &[Name], doc: Doc) -> Doc {
        let mut ds: Vec<Doc> = ms.iter().map(Pretty::pretty).collect();
        ds.push(doc);
        hcat(punctuate(text("."), ds))
    }

    // `prOp`.
    let mut out: Vec<(Doc, Option<PositionInName>)> = Vec::with_capacity(xs.len() + es.len());
    let mut ms_left: &[Name] = ms;
    let mut ei = 0;
    for x in xs {
        match x {
            NamePart::Hole => {
                let Some((d, pos)) = es.get(ei) else {
                    impossible("prettyOpApp: missing argument")
                };
                ei += 1;
                match pos {
                    Some(p) => {
                        out.push((qual(ms_left, d.clone()), Some(*p)));
                        ms_left = &[];
                    }
                    // The module qualifier goes on the section hole (#3072),
                    // so a real argument leaves `ms` alone.
                    None => out.push((d.clone(), None)),
                }
            }
            NamePart::Id(s) => {
                // `pretty (simpleName x)` is `text x`.
                out.push((qual(ms_left, annotate(asp.clone(), text(s.as_str()))), None));
                ms_left = &[];
            }
        }
    }
    for (d, _) in &es[ei.min(es.len())..] {
        out.push((d.clone(), None));
    }

    merge(out)
}

/// `merge`: splice each section underscore onto the neighbour(s) it belongs
/// to, so that a section of `_+_` prints as `x +` and `+ y`, not as `x + ` and
/// ` + y`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `before` accumulator is a reversed list, cons'd onto and
/// `reverse`d on the way out.  A `Vec` pushed at the back *is* that reversed
/// list, so the `reverse`s disappear: `before` here is always in reading
/// order, and `mergeLeft`'s "head of `before`" is `Vec::pop`.
///
/// Upstream's recursion is also flattened wherever it is a tail call, so the
/// remaining recursion depth is bounded by the number of *placeholders* in the
/// operator name, not by the number of arguments.
fn merge(items: Vec<(Doc, Option<PositionInName>)>) -> Vec<Doc> {
    fn go(mut before: Vec<Doc>, mut after: &[(Doc, Option<PositionInName>)]) -> Vec<Doc> {
        loop {
            let Some(((d, pos), rest)) = after.split_first() else {
                return before;
            };
            match pos {
                None => {
                    before.push(d.clone());
                    after = rest;
                }
                Some(PositionInName::Beginning) => return merge_right(before, d.clone(), rest),
                Some(PositionInName::End) => {
                    let (d, mut bs) = merge_left(d.clone(), before);
                    bs.push(d);
                    before = bs;
                    after = rest;
                }
                Some(PositionInName::Middle) => {
                    let (d, bs) = merge_left(d.clone(), before);
                    return merge_right(bs, d, rest);
                }
            }
        }
    }

    fn merge_right(
        mut before: Vec<Doc>,
        d: Doc,
        after: &[(Doc, Option<PositionInName>)],
    ) -> Vec<Doc> {
        let mut tail = go(Vec::new(), after);
        if tail.is_empty() {
            before.push(d);
        } else {
            let a = tail.remove(0);
            before.push(d.beside(a));
            before.extend(tail);
        }
        before
    }

    fn merge_left(d: Doc, mut before: Vec<Doc>) -> (Doc, Vec<Doc>) {
        match before.pop() {
            None => (d, Vec::new()),
            Some(b) => (b.beside(d), before),
        }
    }

    go(Vec::new(), &items)
}

/* -------------------------------------------------------------------------- */
/* Display                                                                    */
/* -------------------------------------------------------------------------- */

// Upstream `prettyShow` is what `Display` is in this crate (see
// `concrete::name::Name`), so the nodes whose rendering appears inside a plain
// `String` error message get a `Display` instance that goes through `Pretty`.
// Only the types that are actually interpolated into a message have one; a
// blanket `impl<T: Pretty> Display for T` is not expressible in Rust.

macro_rules! display_via_pretty {
    ($($t:ty),* $(,)?) => {$(
        impl std::fmt::Display for $t {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(&pretty_show(self))
            }
        }
    )*};
}

display_via_pretty!(
    Expr,
    Pattern,
    Declaration,
    LHS,
    TypedBinding<Expr>,
    LamBinding,
    NamedArg<Binder>,
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::pretty::render;
    use crate::common::{
        default_arg, default_named_arg, make_instance, named, unnamed, Arg, KwRange, Ranged,
        WithOrigin,
    };
    use crate::concrete::{App, AsP, DotP, Equal, Lam, TBind, WithApp};
    use crate::literal::Literal;
    use crate::position::Range;
    use agda_utils::intern;
    use num_bigint::BigInt;

    /* helpers */

    fn name(s: &str) -> Name {
        crate::concrete::name::simple_name(s)
    }

    fn qname(s: &str) -> QName {
        QName::QName(name(s))
    }

    fn ident(s: &str) -> Expr {
        Expr::Ident(Box::new(qname(s)))
    }

    fn raw_app(es: Vec<Expr>) -> Expr {
        Expr::RawApp(
            Range::None,
            Box::new(crate::concrete::List2::from_vec(es).expect("two or more")),
        )
    }

    fn show(e: &impl Pretty) -> String {
        render(&e.pretty())
    }

    /// Guard for the tests whose expected output contains a glyph that the
    /// process-global Unicode/ASCII mode chooses (`λ`, `→`, `∀`, `⦃ ⦄`); see
    /// [`crate::concrete::glyph::unicode_mode_lock`].
    fn unicode() -> std::sync::MutexGuard<'static, ()> {
        crate::concrete::glyph::unicode_mode_lock()
    }

    /* ------------------------------------------------------------------ */
    /* Expressions                                                        */
    /* ------------------------------------------------------------------ */

    #[test]
    fn atoms() {
        assert_eq!(show(&ident("f")), "f");
        assert_eq!(show(&Expr::Underscore(Range::None, None)), "_");
        assert_eq!(
            show(&Expr::Underscore(Range::None, Some(intern("_A_5")))),
            "_A_5"
        );
        assert_eq!(show(&Expr::QuestionMark(Range::None, None)), "?");
        assert_eq!(
            show(&Expr::QuestionMark(Range::None, Some(3))),
            "?3"
        );
        assert_eq!(show(&Expr::Absurd(Range::None)), "()");
        assert_eq!(show(&Expr::Ellipsis(Range::None)), "...");
        assert_eq!(show(&Expr::Quote(Range::None)), "quote");
        assert_eq!(show(&Expr::QuoteTerm(Range::None)), "quoteTerm");
        assert_eq!(show(&Expr::Unquote(Range::None)), "unquote");
        assert_eq!(
            show(&Expr::Lit(
                Range::None,
                Box::new(Literal::LitNat(BigInt::from(1)))
            )),
            "1"
        );
    }

    #[test]
    fn qualified_names_drop_anonymous_modules() {
        let q = QName::Qual(name("M"), std::sync::Arc::new(qname("R")));
        assert_eq!(show(&Expr::Ident(Box::new(q))), "M.R");
        let anon = QName::Qual(Name::no_name(Range::None), std::sync::Arc::new(qname("x")));
        assert_eq!(show(&Expr::Ident(Box::new(anon))), "x");
    }

    #[test]
    fn applications_use_the_app_view() {
        // `f a b`, as the parser builds it: an `App` spine over a `RawApp`.
        let inner = raw_app(vec![ident("f"), ident("a")]);
        let e = Expr::App(
            Range::None,
            Box::new(App {
                fun: inner,
                arg: default_named_arg(ident("b")),
            }),
        );
        assert_eq!(show(&e), "f a b");
    }

    #[test]
    fn hidden_and_instance_arguments_get_their_brackets() {
        let _mode = unicode();
        let h = Expr::HiddenArg(Range::None, Box::new(unnamed(ident("x"))));
        assert_eq!(show(&h), "{x}");
        let i = Expr::InstanceArg(Range::None, Box::new(unnamed(ident("x"))));
        assert_eq!(show(&i), "\u{2983} x \u{2984}");
        // `braces'` pads next to a dash so that `{-` cannot appear.
        let dash = Expr::HiddenArg(Range::None, Box::new(unnamed(ident("-x"))));
        assert_eq!(show(&dash), "{ -x}");
    }

    #[test]
    fn named_hidden_argument_keeps_its_label() {
        let lbl = WithOrigin::new(
            crate::common::Origin::UserWritten,
            Ranged::new(Range::None, intern("x")),
        );
        let e = Expr::HiddenArg(Range::None, Box::new(named(lbl, ident("y"))));
        assert_eq!(show(&e), "{x = y}");
    }

    #[test]
    fn absurd_lambdas() {
        let _mode = unicode();
        assert_eq!(
            show(&Expr::AbsurdLam(
                Range::None,
                crate::common::Hiding::NotHidden
            )),
            "\u{3bb} ()"
        );
        assert_eq!(
            show(&Expr::AbsurdLam(Range::None, crate::common::Hiding::Hidden)),
            "\u{3bb} {}"
        );
        // `dbraces empty` pads unconditionally: two spaces.
        assert_eq!(
            show(&Expr::AbsurdLam(
                Range::None,
                crate::common::Hiding::Instance(crate::common::Overlappable::NoOverlap)
            )),
            "\u{3bb} \u{2983}  \u{2984}"
        );
    }

    #[test]
    fn lambda_binds_then_arrows() {
        let _mode = unicode();
        let b = LamBinding::DomainFree(Box::new(default_named_arg(Binder::from_name(name("x")))));
        let e = Expr::Lam(
            Range::None,
            Box::new(Lam {
                bindings: List1::singleton(b),
                body: ident("x"),
            }),
        );
        assert_eq!(show(&e), "\u{3bb} x \u{2192} x");
    }

    #[test]
    fn as_dot_and_equal() {
        let e = Expr::As(
            Range::None,
            Box::new(crate::concrete::As {
                name: name("x"),
                expr: ident("y"),
            }),
        );
        assert_eq!(show(&e), "x@y");
        assert_eq!(
            show(&Expr::Dot(KwRange::default(), Box::new(ident("y")))),
            ".y"
        );
        assert_eq!(
            show(&Expr::DoubleDot(KwRange::default(), Box::new(ident("y")))),
            "..y"
        );
        assert_eq!(show(&Expr::DontCare(Box::new(ident("y")))), ".(y)");
        let eq = Expr::Equal(
            Range::None,
            Box::new(Equal {
                lhs: ident("x"),
                rhs: ident("y"),
            }),
        );
        assert_eq!(show(&eq), "x = y");
    }

    #[test]
    fn with_application_separates_with_pipes() {
        let e = Expr::WithApp(
            Range::None,
            Box::new(WithApp {
                head: ident("f"),
                alternatives: List1::cons(ident("a"), vec![ident("b")]),
            }),
        );
        assert_eq!(show(&e), "f | a | b");
    }

    /* ------------------------------------------------------------------ */
    /* Telescopes                                                         */
    /* ------------------------------------------------------------------ */

    fn tbind(xs: &[&str], ty: Expr) -> TypedBinding {
        TypedBinding::TBind(
            Range::None,
            Box::new(TBind {
                binders: List1::from_vec(
                    xs.iter()
                        .map(|x| default_named_arg(Binder::from_name(name(x))))
                        .collect(),
                )
                .expect("non-empty"),
                ty,
            }),
        )
    }

    #[test]
    fn typed_binding_groups_and_parenthesises() {
        assert_eq!(show(&tbind(&["x", "y"], ident("A"))), "(x y : A)");
    }

    #[test]
    fn untyped_binding_prints_bare() {
        assert_eq!(
            show(&tbind(&["x"], Expr::Underscore(Range::None, None))),
            "x"
        );
    }

    #[test]
    fn smash_tel_merges_adjacent_entries_of_equal_type() {
        let tel = vec![tbind(&["x"], ident("A")), tbind(&["y"], ident("A"))];
        assert_eq!(render(&pretty_smashed_tel(&smash_tel(&tel))), "(x y : A)");
        let tel = vec![tbind(&["x"], ident("A")), tbind(&["y"], ident("B"))];
        assert_eq!(
            render(&pretty_smashed_tel(&smash_tel(&tel))),
            "(x : A) (y : B)"
        );
    }

    #[test]
    fn a_telescope_with_an_untyped_entry_gets_a_forall() {
        let _mode = unicode();
        let tel = vec![tbind(&["x"], Expr::Underscore(Range::None, None))];
        assert_eq!(render(&pretty_smashed_tel(&smash_tel(&tel))), "\u{2200} x");
    }

    #[test]
    fn pi_smashes_its_telescope() {
        let _mode = unicode();
        let e = Expr::Pi(
            List1::cons(tbind(&["x"], ident("A")), vec![tbind(&["y"], ident("A"))]),
            Box::new(ident("B")),
        );
        assert_eq!(show(&e), "(x y : A) \u{2192} B");
    }

    /* ------------------------------------------------------------------ */
    /* Patterns                                                           */
    /* ------------------------------------------------------------------ */

    fn identp(s: &str) -> Pattern {
        Pattern::IdentP(true, Box::new(qname(s)))
    }

    fn raw_appp(ps: Vec<Pattern>) -> Pattern {
        Pattern::RawAppP(
            Range::None,
            Box::new(crate::concrete::List2::from_vec(ps).expect("two or more")),
        )
    }

    #[test]
    fn pattern_atoms() {
        assert_eq!(show(&identp("c")), "c");
        assert_eq!(show(&Pattern::WildP(Range::None)), "_");
        assert_eq!(show(&Pattern::AbsurdP(Range::None)), "()");
        assert_eq!(show(&Pattern::EllipsisP(Range::None, None)), "...");
        assert_eq!(show(&Pattern::QuoteP(Range::None)), "quote");
    }

    #[test]
    fn pattern_application_and_parens() {
        let p = raw_appp(vec![identp("f"), identp("g")]);
        assert_eq!(show(&p), "f g");
        assert_eq!(
            show(&Pattern::ParenP(Range::None, Box::new(p.clone()))),
            "(f g)"
        );
    }

    #[test]
    fn as_pattern_has_no_spaces_around_the_at() {
        let p = Pattern::AsP(
            Range::None,
            Box::new(AsP {
                name: name("x"),
                pattern: identp("c"),
            }),
        );
        assert_eq!(show(&p), "x@c");
    }

    #[test]
    fn dot_pattern() {
        let p = Pattern::DotP(
            KwRange::default(),
            Box::new(DotP {
                range: Range::None,
                proj: crate::concrete::IsProjectionPattern::CouldBeProjectionPattern,
                expr: ident("e"),
            }),
        );
        assert_eq!(show(&p), ".e");
    }

    #[test]
    fn pattern_list_is_fsep_not_brackets() {
        let ps = vec![identp("a"), identp("b")];
        assert_eq!(render(&Pattern::pretty_list(&ps)), "a b");
    }

    /* ------------------------------------------------------------------ */
    /* Byte-for-byte against the golden `.err` files                      */
    /* ------------------------------------------------------------------ */

    /// `test/Fail/MisformedTypeSignature.err`:
    /// `Illegal name in type signature: (f g)`.
    #[test]
    fn golden_misformed_type_signature() {
        let p = Pattern::ParenP(
            Range::None,
            Box::new(raw_appp(vec![identp("f"), identp("g")])),
        );
        assert_eq!(
            format!("Illegal name in type signature: {p}"),
            "Illegal name in type signature: (f g)"
        );
    }

    /// `test/Fail/Issue1609f.err`: `Illegal name in type signature: (A B)`.
    #[test]
    fn golden_issue1609f() {
        let p = Pattern::ParenP(
            Range::None,
            Box::new(raw_appp(vec![identp("A"), identp("B")])),
        );
        assert_eq!(format!("{p}"), "(A B)");
    }

    /// `test/Fail/Issue1609.err`: `Illegal name in type signature: 1`.
    #[test]
    fn golden_issue1609() {
        let p = Pattern::LitP(Range::None, Box::new(Literal::LitNat(BigInt::from(1))));
        assert_eq!(format!("{p}"), "1");
    }

    /// `test/Fail/Issue549.err`: `Not a valid identifier: M.R`.
    #[test]
    fn golden_issue549() {
        let e = Expr::Ident(Box::new(QName::Qual(name("M"), std::sync::Arc::new(qname("R")))));
        assert_eq!(format!("Not a valid identifier: {e}"), "Not a valid identifier: M.R");
    }

    /// `test/Fail/Issue1465-record.err`: `Not a valid identifier: _`.
    #[test]
    fn golden_issue1465_record() {
        let e = Expr::Underscore(Range::None, None);
        assert_eq!(format!("{e}"), "_");
    }

    /// `test/Fail/Issue4399.err`: `Not a valid named argument: _ = tt`.
    #[test]
    fn golden_issue4399() {
        let e = Expr::Equal(
            Range::None,
            Box::new(Equal {
                lhs: Expr::Underscore(Range::None, None),
                rhs: ident("tt"),
            }),
        );
        assert_eq!(format!("{e}"), "_ = tt");
    }

    /// `test/Fail/Issue5365.err`: `Incomplete binding x ←`.
    #[test]
    fn golden_issue5365() {
        let e = raw_app(vec![ident("x"), ident("\u{2190}")]);
        assert_eq!(format!("Incomplete binding {e}"), "Incomplete binding x \u{2190}");
    }

    /// `test/Fail/MultipleEllipses.err`:
    /// `Multiple ellipses in left-hand side ... | ...`.
    #[test]
    fn golden_multiple_ellipses() {
        let p = raw_appp(vec![
            Pattern::EllipsisP(Range::None, None),
            Pattern::WithP(
                Range::None,
                Box::new(Pattern::EllipsisP(Range::None, None)),
            ),
        ]);
        assert_eq!(
            format!("Multiple ellipses in left-hand side {p}"),
            "Multiple ellipses in left-hand side ... | ..."
        );
    }

    /// `test/Fail/Issue1499.err`: the left-hand side `ldom R a`.
    #[test]
    fn golden_issue1499_lhs() {
        let p = raw_appp(vec![identp("ldom"), identp("R"), identp("a")]);
        assert_eq!(format!("{p}"), "ldom R a");
    }

    /// `test/Fail/Issue7136b.err` and friends: `Illegal pattern synonym
    /// argument  x`, where the argument is a `NamedArg Binder`.
    #[test]
    fn golden_issue7136b_pattern_synonym_argument() {
        let x: NamedArg<Binder> = default_named_arg(Binder::from_name(name("x")));
        assert_eq!(
            format!("Illegal pattern synonym argument  {x}"),
            "Illegal pattern synonym argument  x"
        );
    }

    /// `test/Fail/Issue7136a.err`: `Illegal pattern synonym argument  {x}`.
    #[test]
    fn golden_issue7136a_hidden_pattern_synonym_argument() {
        let mut x: NamedArg<Binder> = default_named_arg(Binder::from_name(name("x")));
        crate::common::hide(&mut x);
        assert_eq!(format!("{x}"), "{x}");
    }

    /// `test/Fail/Issue7136.err`: `Illegal pattern synonym argument  {x = y}`.
    #[test]
    fn golden_issue7136_named_pattern_synonym_argument() {
        let lbl = WithOrigin::new(
            crate::common::Origin::UserWritten,
            Ranged::new(Range::None, intern("x")),
        );
        let mut x: NamedArg<Binder> =
            Arg::new(crate::common::default_arg_info(), named(lbl, Binder::from_name(name("y"))));
        crate::common::hide(&mut x);
        assert_eq!(format!("{x}"), "{x = y}");
    }

    /// An instance pattern-synonym argument, for the `dbraces` path.
    #[test]
    fn instance_binder_gets_double_braces() {
        let _mode = unicode();
        let mut x: NamedArg<Binder> = default_named_arg(Binder::from_name(name("x")));
        make_instance(&mut x);
        assert_eq!(format!("{x}"), "\u{2983} x \u{2984}");
    }

    /* ------------------------------------------------------------------ */
    /* Operator applications                                              */
    /* ------------------------------------------------------------------ */

    fn op_name(parts: &[NamePart]) -> Name {
        Name::Name {
            range: Range::None,
            in_scope: crate::concrete::name::NameInScope::InScope,
            parts: List1::from_vec(parts.to_vec()).expect("non-empty").into(),
        }
    }

    #[test]
    fn operator_application_interleaves_name_parts() {
        let q = QName::QName(op_name(&[
            NamePart::Hole,
            NamePart::Id(intern("+")),
            NamePart::Hole,
        ]));
        let args = vec![
            (text("x"), None),
            (text("y"), None),
        ];
        assert_eq!(render(&fsep(pretty_op_app(&Aspects::default(), &q, &args))), "x + y");
    }

    #[test]
    fn a_section_hole_is_spliced_onto_its_neighbour() {
        let q = QName::QName(op_name(&[
            NamePart::Hole,
            NamePart::Id(intern("+")),
            NamePart::Hole,
        ]));
        // `_+ y`: the first argument is a placeholder at the beginning.
        let args = vec![
            (text("_"), Some(PositionInName::Beginning)),
            (text("y"), None),
        ];
        assert_eq!(
            render(&fsep(pretty_op_app(&Aspects::default(), &q, &args))),
            "_+ y"
        );
        // `x +_`: the second argument is a placeholder at the end.
        let args = vec![
            (text("x"), None),
            (text("_"), Some(PositionInName::End)),
        ];
        assert_eq!(
            render(&fsep(pretty_op_app(&Aspects::default(), &q, &args))),
            "x +_"
        );
    }

    #[test]
    fn a_qualified_operator_qualifies_only_its_first_part() {
        let q = QName::Qual(
            name("M"),
            std::sync::Arc::new(QName::QName(op_name(&[
                NamePart::Hole,
                NamePart::Id(intern("+")),
                NamePart::Hole,
            ]))),
        );
        let args = vec![(text("x"), None), (text("y"), None)];
        assert_eq!(
            render(&fsep(pretty_op_app(&Aspects::default(), &q, &args))),
            "x M.+ y"
        );
    }

    /* ------------------------------------------------------------------ */
    /* Declarations and pragmas                                           */
    /* ------------------------------------------------------------------ */

    #[test]
    fn a_type_signature_prints_as_name_colon_type() {
        let d = Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
            info: crate::common::default_arg_info(),
            tactic: TacticAttribute::default(),
            name: name("f"),
            ty: ident("A"),
        }));
        assert_eq!(show(&d), "f : A");
    }

    #[test]
    fn declaration_lists_are_vertical() {
        let d = |n: &str| {
            Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
                info: crate::common::default_arg_info(),
                tactic: TacticAttribute::default(),
                name: name(n),
                ty: ident("A"),
            }))
        };
        let ds = vec![d("f"), d("g")];
        assert_eq!(render(&Declaration::pretty_list(&ds)), "f : A\ng : A");
    }

    #[test]
    fn a_pragma_is_wrapped_in_pragma_brackets() {
        let d = Declaration::Pragma(Box::new(Pragma::CatchallPragma(Range::None)));
        assert_eq!(show(&d), "{-# CATCHALL #-}");
    }

    #[test]
    fn occurrences_print_as_their_polarity_symbols() {
        assert_eq!(show(&Occurrence::Unused), "_");
        assert_eq!(show(&Occurrence::Mixed), "*");
        assert_eq!(show(&Occurrence::JustNeg), "-");
        assert_eq!(show(&Occurrence::JustPos), "+");
        assert_eq!(show(&Occurrence::StrictPos), "++");
        assert_eq!(show(&Occurrence::GuardPos), "g+");
    }

    #[test]
    fn braces_and_semicolons_lays_out_a_block() {
        assert_eq!(render(&braces_and_semicolons(Vec::new())), "{}");
        assert_eq!(
            render(&braces_and_semicolons(vec![text("a"), text("b")])),
            "{ a ; b }"
        );
    }

    #[test]
    fn attributes_for_modality_spells_out_the_default_as_omega() {
        let m = default_modality();
        assert_eq!(render(&attributes_for_modality(&m, false)), "@\u{3c9}");
        assert_eq!(
            render(&attributes_for_modality(&m, true)),
            "@\u{3c9} @mixed"
        );
    }

    #[test]
    fn attributes_for_modality_lists_the_non_default_attributes() {
        let mut m = default_modality();
        m.quantity = Quantity::Quantity0(crate::common::Q0Origin::Q0Inferred);
        assert_eq!(render(&attributes_for_modality(&m, false)), "@0 @mixed");
    }

    /* ------------------------------------------------------------------ */
    /* Sharing / cost                                                     */
    /* ------------------------------------------------------------------ */

    /// A left-nested application spine of user-controlled depth must not cost
    /// anything superlinear to print: `app_view_docs` peels it iteratively and
    /// borrows, so there is no deep clone per level.
    #[test]
    fn a_deep_application_spine_prints_in_reasonable_time() {
        let mut e = ident("f");
        for _ in 0..400 {
            e = Expr::App(
                Range::None,
                Box::new(App {
                    fun: e,
                    arg: default_named_arg(ident("a")),
                }),
            );
        }
        let s = pretty_show(&e);
        assert!(s.starts_with("f a a"));
        assert_eq!(s.matches("a").count(), 400);
    }

    /// The same for a wide `RawApp`, which goes through `fsep` — the
    /// combinator whose `Union` sharing is the reason the layout engine
    /// memoises.
    #[test]
    fn a_wide_raw_application_prints_in_reasonable_time() {
        let es: Vec<Expr> = (0..500).map(|_| ident("arg")).collect();
        let s = pretty_show(&raw_app(es));
        assert_eq!(s.matches("arg").count(), 500);
    }

    /// A deep telescope goes through `smash_tel`, which compares the rendered
    /// types of adjacent entries; make sure that stays tractable.
    #[test]
    fn a_long_telescope_smashes_in_reasonable_time() {
        let tel: Vec<TypedBinding> = (0..300).map(|_| tbind(&["x"], ident("A"))).collect();
        let smashed = smash_tel(&tel);
        // All 300 entries have the same type, so they merge into one.
        assert_eq!(smashed.len(), 1);
        assert_eq!(render(&pretty_smashed_tel(&smashed)).matches('x').count(), 300);
    }

    /// An anonymous `module _ where` that the parser inserted around a
    /// `where` block is unwrapped, so its declarations sit directly under the
    /// `where` instead of being re-printed as a module.
    #[test]
    fn an_anonymous_where_module_is_unwrapped() {
        use crate::common::default_erased;
        let sig = Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
            info: crate::common::default_arg_info(),
            tactic: TacticAttribute::default(),
            name: name("g"),
            ty: ident("A"),
        }));
        let anon = Declaration::Module(
            Range::None,
            Box::new(crate::concrete::ModuleDecl {
                erased: default_erased(),
                name: QName::QName(Name::no_name(Range::None)),
                telescope: Box::new([]),
                decls: Box::new([sig.clone()]),
            }),
        );
        let w: WhereClause = WhereClause::AnyWhere(Range::None, vec![anon].into_boxed_slice());
        assert_eq!(show(&w), "where\n  g : A");
        // A named module, by contrast, is printed as one.
        let named = Declaration::Module(
            Range::None,
            Box::new(crate::concrete::ModuleDecl {
                erased: default_erased(),
                name: QName::QName(name("M")),
                telescope: Box::new([]),
                decls: Box::new([sig]),
            }),
        );
        let w: WhereClause = WhereClause::AnyWhere(Range::None, vec![named].into_boxed_slice());
        assert_eq!(show(&w), "where\n  module M where\n    g : A");
    }

    /// Pins the transcribed upstream bug in `Pretty LHSCore`'s `LHSWith`
    /// case: `(<$)` discards the with-patterns and repeats the head.  See the
    /// comment at that arm — if this test starts failing because upstream was
    /// fixed, follow upstream.
    #[test]
    fn lhs_with_repeats_its_head_exactly_as_upstream_does() {
        use crate::concrete::{LHSHead, LHSWith};
        let head = LHSCore::LHSHead(Box::new(LHSHead {
            def_name: qname("f"),
            pats: Vec::new(),
        }));
        let core = LHSCore::LHSWith(Box::new(LHSWith {
            head,
            with_patterns: List1::cons(identp("p"), vec![identp("q")]),
            pats: Vec::new(),
        }));
        assert_eq!(show(&core), "f f");
    }

    #[test]
    fn default_arg_is_used() {
        // `default_arg` is imported for the record-pattern tests below; keep
        // the import honest.
        let _: Arg<Name> = default_arg(name("x"));
    }

    /* ------------------------------------------------------------------ */
    /* Round trip: source in, golden `.err` message out                   */
    /* ------------------------------------------------------------------ */

    /// Lex, layout, parse; return the error message if it fails.
    fn parse_error_message(src: &str) -> Option<String> {
        use crate::parser::grammar::Parser;
        use crate::parser::lexer::Lexer;
        use crate::parser::monad::ParseError;
        let mut p = Parser::new(Lexer::for_source(src));
        match p.module_parser() {
            Ok(_) => None,
            Err(ParseError::ParseError { msg, .. }) => Some(msg),
            Err(e) => panic!("unexpected error kind: {e:?}"),
        }
    }

    /// Lex, layout, parse, then nicify; return the nicifier's message if it
    /// fails.
    fn nicifier_error_message(src: &str) -> Option<String> {
        use crate::concrete::definitions::monad::{run_nice, NiceEnv};
        use crate::concrete::definitions::Fixities;
        use crate::parser::grammar::Parser;
        use crate::parser::lexer::Lexer;

        let mut p = Parser::new(Lexer::for_source(src));
        let m = p.module_parser().expect("should parse");
        // A file with no module header gets an anonymous wrapper module.
        let ds: Vec<Declaration> = match m.decls.into_vec().into_iter().next() {
            Some(Declaration::Module(_, md)) => md.decls.into_vec(),
            Some(d) => vec![d],
            None => Vec::new(),
        };
        let fixs = Fixities::new();
        let (r, _ws) = run_nice(NiceEnv::default(), |n| n.nice_declarations(&fixs, ds));
        r.err().map(|e| render(&e.exception.pretty()))
    }

    /// The parser messages that embed a concrete-syntax node, checked against
    /// the exact text of the golden `.err` files in `test/Fail` of the Agda
    /// tree at 0140ddcb.  Each case is the input reduced to what it takes to
    /// reach the message, and the expectation is the golden's message lines
    /// verbatim.
    #[test]
    fn parser_messages_match_the_golden_err_files() {
        let cases: &[(&str, &str, &str)] = &[
            // `Fail/MisformedTypeSignature.err`
            (
                "MisformedTypeSignature",
                "module MisformedTypeSignature where\n\npostulate A : Set\n\n(f g) : A\n",
                "Illegal name in type signature: (f g)",
            ),
            // `Fail/Issue1609.err`
            (
                "Issue1609",
                "1 : Set1\n1 = Set\n",
                "Illegal name in type signature: 1",
            ),
            // `Fail/Issue1609f.err`
            (
                "Issue1609f",
                "(A B) : Set1\nA B = Set\n",
                "Illegal name in type signature: (A B)",
            ),
            // `Fail/Issue1609-negative-literal.err`
            (
                "Issue1609-negative-literal",
                "-1 : Set1\n-1 = Set\n",
                "Illegal name in type signature: -1",
            ),
            // `Fail/Issue549.err`
            (
                "Issue549",
                "module Issue549 where\n\nrecord M.R { A } : Set where\n",
                "Not a valid identifier: M.R",
            ),
            // `Fail/Issue1465-record.err`
            (
                "Issue1465-record",
                "record _ : Set where\n",
                "Not a valid identifier: _",
            ),
            // `Fail/Issue4399.err`
            (
                "Issue4399",
                "postulate\n  A : Set\n\ndata T : Set where\n  tt : T\n\n\
                 f : {x : A} {{_ : T}} \u{2192} Set\nf \u{2983} _ = tt \u{2984} = A\n",
                "Not a valid named argument: _ = tt",
            ),
            // `Fail/Issue5365.err`
            (
                "Issue5365",
                "postulate _>>=_ : Set\n\ntest = do\n  x \u{2190}\n",
                "Incomplete binding x \u{2190}",
            ),
            // `Fail/Issue7136.err`
            (
                "Issue7136",
                "data C : Set where\n  c : C \u{2192} C\n\npattern p {x = y} = c y\n",
                "Illegal pattern synonym argument  {x = y}\n\
                 (Arguments to pattern synonyms cannot be named.)",
            ),
            // `Fail/Issue7136a.err`
            (
                "Issue7136a",
                "pattern p {@(tactic nothing) x} = suc x\n",
                "Illegal pattern synonym argument  {x}\n\
                 (Tactic annotations not allowed in pattern synonym arguments.)",
            ),
            // `Fail/Issue7136b.err`
            (
                "Issue7136b",
                "pattern p (@0 x) = suc x\n",
                "Illegal pattern synonym argument  x\n\
                 (Quantity annotations not allowed in pattern synonym arguments.)",
            ),
            // `Fail/Issue7136c.err`
            (
                "Issue7136c",
                "pattern p .x = suc x\n",
                "Illegal pattern synonym argument  x\n\
                 (Arguments to pattern synonyms must be relevant.)",
            ),
            // `Fail/Issue7136d.err` and `Fail/Issue4927-7.err`
            (
                "Issue7136d",
                "pattern p (@\u{266d} x) = suc x\n",
                "Illegal pattern synonym argument  x\n\
                 (Cohesion annotations not allowed in pattern synonym arguments.)",
            ),
            // `Fail/Issue7136e.err`
            (
                "Issue7136e",
                "pattern p (@lock x) = suc x\n",
                "Illegal pattern synonym argument  x\n\
                 (Lock annotations not allowed in pattern synonym arguments.)",
            ),
            // `Fail/Issue5055.err`: the argument is a whole pattern, printed
            // with `Binder`'s `x @ (p)` layout.
            (
                "Issue5055",
                "data Shape : Set where\n  c : Shape \u{2192} Shape\n\npattern p (s , v) = c s , v\n",
                "Illegal pattern synonym argument  _ @ (s , v)\n\
                 (Arguments to pattern synonyms cannot be patterns themselves.)",
            ),
        ];
        for (nm, src, want) in cases {
            assert_eq!(
                parse_error_message(src).as_deref(),
                Some(*want),
                "test/Fail/{nm}"
            );
        }
    }

    /// Two parser messages are reachable but have no golden `.err` file
    /// upstream.  These expectations come from running the installed
    /// `agda 2.9.0` on exactly these inputs.
    #[test]
    fn parser_messages_match_the_installed_agda() {
        assert_eq!(
            parse_error_message(
                "module P1 where\npostulate A : Set\nf : A\nf (\\ x -> x) = x\n"
            )
            .as_deref(),
            Some("Not a valid pattern: f (\u{3bb} x \u{2192} x)")
        );
        assert_eq!(
            parse_error_message(
                "module P2 where\npostulate _>>=_ : Set\ntest = do\n  x <- y <- z\n"
            )
            .as_deref(),
            Some("Unexpected <-")
        );
    }

    /// `exprToAttribute`'s rendering: the name the `UnknownAttribute` warning
    /// reports.  `agda 2.9.0` on this input says
    /// `Ignoring unknown attribute: @foo`.
    #[test]
    fn an_unknown_attribute_is_named_by_its_rendering() {
        use crate::parser::grammar::Parser;
        use crate::parser::lexer::Lexer;
        use crate::parser::monad::ParseWarning;

        let mut p = Parser::new(Lexer::for_source(
            "module P3 where\npostulate A B : Set\nf : (@foo x : A) -> B\n",
        ));
        p.module_parser().expect("should parse");
        let lexer = p.into_source();
        let names: Vec<&str> = lexer
            .warnings()
            .iter()
            .filter_map(|w| match w {
                ParseWarning::UnknownAttribute(_, s) => Some(s.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(names, ["foo"]);
    }

    /// The two nicifier messages that embed a concrete-syntax node, against
    /// `Fail/MultipleEllipses.err` and `Fail/Issue1499.err`.
    #[test]
    fn nicifier_messages_match_the_golden_err_files() {
        assert_eq!(
            nicifier_error_message("f : Set\nf with Set\n... | ... = Set\n").as_deref(),
            Some("Multiple ellipses in left-hand side ... | ...")
        );
        // The golden's candidate lines carry the file name, which a parse
        // from a string does not have; the left-hand side itself — the part
        // this module prints — is `ldom R a`, exactly as in the golden.
        let msg = nicifier_error_message(
            "_=R_ : Rel \u{2192} Rel \u{2192} Set\nR =R S : (R \u{2286} S)\n\n\
             ldom : Rel \u{2192} Pred\nldom R a = b\n",
        )
        .expect("should be ambiguous");
        let mut lines = msg.lines();
        assert_eq!(
            lines.next(),
            Some("More than one matching type signature for left hand side")
        );
        assert_eq!(lines.next(), Some("ldom R a"));
        assert_eq!(lines.next(), Some("Candidates:"));
        assert!(lines.next().unwrap().starts_with("- ldom (at "));
        assert!(lines.next().unwrap().starts_with("- R (at "));
        assert_eq!(lines.next(), None);
    }

    /// A parse-and-reprint round trip: pretty-printing a parsed expression and
    /// re-parsing the result gives the same tree back, up to ranges.  This is
    /// the property the golden files depend on and the one that catches a
    /// missing pair of parentheses.
    #[test]
    fn printing_and_reparsing_is_the_identity_up_to_ranges() {
        use crate::parser::grammar::Parser;
        use crate::parser::lexer::Lexer;
        use crate::position::KillRange;

        let _mode = unicode();
        let srcs = [
            "f a b",
            "\u{3bb} x \u{2192} x",
            "(x : A) \u{2192} B",
            "{x : A} \u{2192} B",
            "let x = a in x",
            "record { x = a ; y = b }",
            "f {x = a}",
            "x \u{2983} y \u{2984}",
            ".x",
            "..x",
            "f | a | b",
            "\u{3bb} ()",
            "\u{3bb} {}",
            "quote",
            "quoteTerm",
        ];
        for src in srcs {
            let e = Parser::new(Lexer::for_expression(src))
                .expr_parser()
                .unwrap_or_else(|e| panic!("{src:?} should parse: {e:?}"));
            let printed = pretty_show(&e);
            let e2 = Parser::new(Lexer::for_expression(&printed))
                .expr_parser()
                .unwrap_or_else(|err| panic!("{printed:?} should re-parse: {err:?}"));
            assert_eq!(
                e.clone().kill_range(),
                e2.kill_range(),
                "round trip of {src:?} printed as {printed:?}"
            );
        }
    }
}
