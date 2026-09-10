//! Mirrors `Agda.Syntax.Common.Pretty`, together with the layout engine that it
//! re-exports, `Text.PrettyPrint.Annotated.HughesPJ` from the `pretty` package
//! (version 1.1.3.6, the one Agda's cabal file pins).
//!
//! Agda's `Doc` is `P.Doc Aspects`: a Hughes/Peyton Jones document annotated
//! with [`Aspects`] so that one pretty-printing pass serves error messages,
//! `--html`, `--latex` and the interaction protocol.  Roughly two thousand
//! golden `.err` files compare Agda's output *byte for byte*, so the layout
//! algorithm is part of the specification: `sep` must pick horizontal or
//! vertical exactly where Hughes-PJ does, `nest` must interact with `$$` in
//! exactly the same way, and lines must break in exactly the same columns.
//! This module is therefore a direct transcription of that algorithm, not a
//! reimplementation of a different one.
//!
//! # Naming
//!
//! Rust cannot spell the Haskell operators, so:
//!
//! | Haskell | here                        |
//! |---------|-----------------------------|
//! | `p <> q`  | `p.beside(q)`             |
//! | `p <+> q` | `p.beside_sp(q)`          |
//! | `p $$ q`  | `p.above(q)`              |
//! | `p $+$ q` | `p.above_no_overlap(q)`   |
//! | `p <?> q` | `p.hang_2(q)`             |
//!
//! Everything else keeps its Haskell name, `snake_case`d.  The internal
//! `beside`/`above` *functions* of the library (which take already-reduced
//! documents) are `beside_r`/`above_r`, to leave the good names for the
//! operators.
//!
//! # Representation notes
//!
//! `Doc` is built once and consumed once per message, but while it is being
//! laid out the algorithm rebuilds document spines repeatedly: `beside`,
//! `above_nest`, `one_liner` and `best` all walk a document and re-wrap every
//! node they pass.  A `Union` hands the *same* tail to two different branches.
//! A representation with unique ownership would have to deep-copy at each of
//! those points, which is exponential on nested `sep`s; Haskell gets sharing
//! for free from laziness.  So:
//!
//! * `Doc<A>` is `enum { Empty, NoDoc, Node(Rc<Node<A>>) }` — 16 bytes, and
//!   cloning is a refcount bump (or nothing at all for the two nullary
//!   constructors, which are by far the most common: every `text` ends in an
//!   `Empty` and every list combinator starts from one).  Rebuilt spines share
//!   their tails with the original instead of copying them.
//! * Text is *not* one node per character.  `text s` is a single node holding
//!   the whole string as an `Rc<str>` plus its precomputed width, so the many
//!   re-wraps above copy a 16-byte fat pointer rather than the string.  A
//!   single character is stored inline as a `char` and never allocates.
//! * Indentation, which upstream materialises as `Str (replicate n ' ')` on
//!   every single output line, is a [`TextDetails::Spaces`] count: no
//!   allocation at all, neither in the document nor while rendering.
//! * An annotation is stored as `Rc<A>`, because `AnnotEnd` payloads are copied
//!   along on every spine rebuild and `Aspects` is a comparatively fat record.
//!
//! # Deviation from the Haskell original
//!
//! * `TextDetails` has no `PStr` constructor.  Upstream documents it as
//!   deprecated and behaviourally identical to `Str`; `ptext` maps to `Str`
//!   here, which is observationally the same.  It gains [`TextDetails::Spaces`]
//!   instead, see above.
//! * `Doc`'s `Eq` instance upstream is `(==) `on` render`, which is quadratic
//!   and surprising.  It is not derived here; compare `render`ed strings
//!   explicitly if you want it.
//! * `renderSpans`, `renderDecorated` and `renderDecoratedM` are one function,
//!   [`render_decorated`], plus [`render_spans`]; the monadic variant is not
//!   needed because Rust closures can do IO.
//! * `Agda.Syntax.Common.Pretty` re-exports `Text.PrettyPrint.Annotated`
//!   wholesale.  Here the engine lives in this module rather than a separate
//!   crate, since it exists only to serve this one client.
//!
//! # Known limitation
//!
//! `best`, `above_nest`, `beside_r` and friends are recursive, one frame per
//! document node on the path, exactly as the Haskell is — but Haskell is lazy
//! and so never actually builds those stacks.  The list combinators
//! ([`vcat`], [`hcat`], [`hsep`], [`reduce_doc`]) are therefore written
//! iteratively here, so that a `vcat` of n lines costs O(1) stack rather than
//! O(n); what remains is proportional to the *depth* of a single document, not
//! to the number of lines in it.

use crate::common::aspect::{
    range_definition_site, Aspect, Aspects, Induction, NameKind,
};
use crate::position::{HasRange, Interval, Position, PositionWithFile, Range, SrcFile};
use agda_utils::{AbsolutePath, List1};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub mod ansi;

/* -------------------------------------------------------------------------- */
/* Text and annotation details                                                */
/* -------------------------------------------------------------------------- */

/// A fragment of text that will be output at some point in a [`Doc`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TextDetails {
    /// A single character.
    Chr(char),
    /// A whole string.
    Str(Rc<str>),
    /// `n` spaces.  See the representation notes: this is where upstream has
    /// `Str (replicate n ' ')`.
    Spaces(u32),
}

impl TextDetails {
    /// Append this fragment to a string.
    pub fn write_to(&self, out: &mut String) {
        match self {
            TextDetails::Chr(c) => out.push(*c),
            TextDetails::Str(s) => out.push_str(s),
            TextDetails::Spaces(n) => {
                for _ in 0..*n {
                    out.push(' ');
                }
            }
        }
    }

    /// The fragment as a `String`.  Only for callers that need it separately;
    /// [`TextDetails::write_to`] avoids the intermediate allocation.
    pub fn to_text(&self) -> String {
        let mut s = String::new();
        self.write_to(&mut s);
        s
    }
}

/// An annotation attached at a particular point in a [`Doc`], interleaved with
/// the text.
///
/// Note the naming, which is upstream's and is confusing at first sight:
/// `AnnotStart` opens a region and carries no payload, `AnnotEnd` closes it and
/// carries the annotation.  (The library's own renderers walk the token stream
/// right to left, which is why the payload sits on the closing marker.)
#[derive(Clone, Debug)]
pub enum AnnotDetails<A> {
    /// Opens an annotated region.
    AnnotStart,
    /// Text, with its width in characters.
    NoAnnot(TextDetails, i32),
    /// Closes an annotated region, carrying its annotation.
    AnnotEnd(Rc<A>),
}

impl<A> AnnotDetails<A> {
    /// `annotSize`.  Annotations are assumed to have zero width; only text has
    /// a width.
    pub fn size(&self) -> i32 {
        match self {
            AnnotDetails::NoAnnot(_, l) => *l,
            _ => 0,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The document type                                                          */
/* -------------------------------------------------------------------------- */

/// A document: a *set* of layouts.  A `Doc` with no occurrence of `Union` or
/// `NoDoc` represents exactly one layout.
///
/// Agda's `Doc` is `Doc<Aspects>`, which is the default.
#[derive(Clone)]
pub struct Doc<A = Aspects>(Repr<A>);

#[derive(Clone)]
enum Repr<A> {
    /// An empty span: no height and no width.  `Empty`.
    Empty,
    /// The empty *set* of documents.  `NoDoc`.
    NoDoc,
    Node(Rc<Node<A>>),
}

enum Node<A> {
    /// `text "" $$ x`.  Its argument is never `Empty`, so a `NilAbove`
    /// occupies at least two lines.
    NilAbove(Doc<A>),
    /// `text s <> x`.  Its argument is never a `Nest`.
    TextBeside(AnnotDetails<A>, Doc<A>),
    /// `nest k x`.
    Nest(i32, Doc<A>),
    /// `ul `union` ur`.  Both sides flatten to the same string, both are
    /// `TextBeside` or `NilAbove`, and the first line of the left one is longer
    /// than the first line of any layout of the right one.
    Union(Doc<A>, Doc<A>),
    /// `p <> q` (`true` = with a space between).
    Beside(Doc<A>, bool, Doc<A>),
    /// `p $$ q` (`true` = never overlap).
    Above(Doc<A>, bool, Doc<A>),
}

/// A borrowed view that flattens [`Repr`] and [`Node`] into one level, so that
/// the ported functions can be read side by side with the Haskell.
enum Kind<'a, A> {
    Empty,
    NoDoc,
    NilAbove(&'a Doc<A>),
    TextBeside(&'a AnnotDetails<A>, &'a Doc<A>),
    Nest(i32, &'a Doc<A>),
    Union(&'a Doc<A>, &'a Doc<A>),
    Beside(&'a Doc<A>, bool, &'a Doc<A>),
    Above(&'a Doc<A>, bool, &'a Doc<A>),
}

impl<A> Doc<A> {
    fn node(n: Node<A>) -> Doc<A> {
        Doc(Repr::Node(Rc::new(n)))
    }

    fn kind(&self) -> Kind<'_, A> {
        match &self.0 {
            Repr::Empty => Kind::Empty,
            Repr::NoDoc => Kind::NoDoc,
            Repr::Node(n) => match &**n {
                Node::NilAbove(p) => Kind::NilAbove(p),
                Node::TextBeside(s, p) => Kind::TextBeside(s, p),
                Node::Nest(k, p) => Kind::Nest(*k, p),
                Node::Union(p, q) => Kind::Union(p, q),
                Node::Beside(p, g, q) => Kind::Beside(p, *g, q),
                Node::Above(p, g, q) => Kind::Above(p, *g, q),
            },
        }
    }

    /// `isEmpty`, which is also `Agda.Utils.Null.null` for documents.
    pub fn is_empty(&self) -> bool {
        matches!(self.0, Repr::Empty)
    }

    fn is_no_doc(&self) -> bool {
        matches!(self.0, Repr::NoDoc)
    }
}

impl<A> Default for Doc<A> {
    fn default() -> Self {
        Doc(Repr::Empty)
    }
}

/* -- smart constructors, mirroring the library's `*_` helpers -------------- */

fn nil_above_<A>(p: Doc<A>) -> Doc<A> {
    Doc::node(Node::NilAbove(p))
}

fn text_beside_<A>(s: AnnotDetails<A>, p: Doc<A>) -> Doc<A> {
    Doc::node(Node::TextBeside(s, p))
}

fn nest_<A>(k: i32, p: Doc<A>) -> Doc<A> {
    Doc::node(Node::Nest(k, p))
}

fn union_<A>(p: Doc<A>, q: Doc<A>) -> Doc<A> {
    Doc::node(Node::Union(p, q))
}

fn no_doc<A>() -> Doc<A> {
    Doc(Repr::NoDoc)
}

fn space_text<A>() -> AnnotDetails<A> {
    AnnotDetails::NoAnnot(TextDetails::Chr(' '), 1)
}

fn nl_text<A>() -> AnnotDetails<A> {
    AnnotDetails::NoAnnot(TextDetails::Chr('\n'), 1)
}

/* -------------------------------------------------------------------------- */
/* Converting values into documents                                           */
/* -------------------------------------------------------------------------- */

/// The empty document, with no height and no width.  `empty`.
///
/// It is the identity for `beside`, `beside_sp`, `above` and
/// `above_no_overlap`, and is dropped anywhere in the argument list of `sep`,
/// `hcat`, `hsep`, `vcat`, `fcat`, ...
pub fn empty<A>() -> Doc<A> {
    Doc(Repr::Empty)
}

/// A document of height and width 1, containing a literal character.  `char`.
pub fn char<A>(c: char) -> Doc<A> {
    text_beside_(
        AnnotDetails::NoAnnot(TextDetails::Chr(c), 1),
        empty(),
    )
}

/// A document of height 1 containing a literal string.  `text`.
///
/// Its width is the number of *characters*, as Haskell's `length` on a
/// `String` counts, not the number of UTF-8 bytes.  Agda's messages are full of
/// `→` and `₁`, so this is load-bearing.
pub fn text<A>(s: impl AsRef<str>) -> Doc<A> {
    let s = s.as_ref();
    let w = s.chars().count() as i32;
    text_beside_(
        AnnotDetails::NoAnnot(TextDetails::Str(Rc::from(s)), w),
        empty(),
    )
}

/// Same as [`text`].  `ptext`.
pub fn ptext<A>(s: impl AsRef<str>) -> Doc<A> {
    text(s)
}

/// Text with a width you choose.  `sizedText`; `text s = sized_text(len, s)`.
pub fn sized_text<A>(l: i32, s: impl AsRef<str>) -> Doc<A> {
    text_beside_(
        AnnotDetails::NoAnnot(TextDetails::Str(Rc::from(s.as_ref())), l),
        empty(),
    )
}

/// Text without any width, for non-printing text such as HTML or LaTeX tags.
/// `zeroWidthText`.
pub fn zero_width_text<A>(s: impl AsRef<str>) -> Doc<A> {
    sized_text(0, s)
}

/// `int n = text (show n)`, and likewise for the other numeric shorthands.
pub fn int<A>(n: i64) -> Doc<A> {
    text(n.to_string())
}

/// `integer`.
pub fn integer<A>(n: i128) -> Doc<A> {
    text(n.to_string())
}

/// `double`, using Haskell's `show` for `Double`.
pub fn double<A>(n: f64) -> Doc<A> {
    text(show_double(n))
}

/* -------------------------------------------------------------------------- */
/* Structural operations                                                      */
/* -------------------------------------------------------------------------- */

/// `reduceDoc`: push the top-level `Beside`/`Above` constructors down, leaving
/// an "RDoc" — a document with no `Above` or `Beside` at the top.
///
/// Written iteratively over the right spine, so that reducing a `vcat` of n
/// lines does not need n stack frames.
pub fn reduce_doc<A>(d: &Doc<A>) -> Doc<A> {
    enum Op {
        Above,
        Beside,
    }
    let mut spine: Vec<(Op, Doc<A>, bool)> = Vec::new();
    let mut cur = d.clone();
    loop {
        let next = match cur.kind() {
            Kind::Above(p, g, q) => {
                spine.push((Op::Above, p.clone(), g));
                q.clone()
            }
            Kind::Beside(p, g, q) => {
                spine.push((Op::Beside, p.clone(), g));
                q.clone()
            }
            _ => break,
        };
        cur = next;
    }
    let mut acc = cur;
    for (op, p, g) in spine.into_iter().rev() {
        acc = match op {
            Op::Above => above_r(&p, g, acc),
            Op::Beside => beside_r(&p, g, acc),
        };
    }
    acc
}

/// `mkNest`, which maintains the invariant that a `Nest` never wraps an
/// `Empty`.
fn mk_nest<A>(mut k: i32, mut p: Doc<A>) -> Doc<A> {
    loop {
        match p.kind() {
            Kind::Nest(k1, q) => {
                let q = q.clone();
                k += k1;
                p = q;
            }
            Kind::NoDoc => return no_doc(),
            Kind::Empty => return empty(),
            _ => {
                return if k == 0 { p } else { nest_(k, p) };
            }
        }
    }
}

/// `mkUnion`, which checks for an empty document.
fn mk_union<A>(p: Doc<A>, q: Doc<A>) -> Doc<A> {
    if p.is_empty() {
        empty()
    } else {
        union_(p, q)
    }
}

/// `reduceHoriz`: normalise a chain of `Beside`s, dropping empty operands.
fn reduce_horiz<A>(d: &Doc<A>) -> Doc<A> {
    let mut spine: Vec<(Doc<A>, bool)> = Vec::new();
    let mut cur = d.clone();
    loop {
        let next = match cur.kind() {
            Kind::Beside(p, g, q) => {
                spine.push((p.clone(), g));
                q.clone()
            }
            _ => break,
        };
        cur = next;
    }
    let mut acc = cur;
    for (p, g) in spine.into_iter().rev() {
        let p = reduce_horiz(&p);
        if !p.is_empty() {
            acc = Doc::node(Node::Beside(p, g, acc));
        }
    }
    acc
}

/// `reduceVert`: normalise a chain of `Above`s, dropping empty operands.
fn reduce_vert<A>(d: &Doc<A>) -> Doc<A> {
    let mut spine: Vec<(Doc<A>, bool)> = Vec::new();
    let mut cur = d.clone();
    loop {
        let next = match cur.kind() {
            Kind::Above(p, g, q) => {
                spine.push((p.clone(), g));
                q.clone()
            }
            _ => break,
        };
        cur = next;
    }
    let mut acc = cur;
    for (p, g) in spine.into_iter().rev() {
        let p = reduce_vert(&p);
        if !p.is_empty() {
            acc = Doc::node(Node::Above(p, g, acc));
        }
    }
    acc
}

/// The common shape of [`hcat`] and [`hsep`]: build `foldr (Beside _ g) empty`
/// and reduce it, fused into one right-to-left pass.
fn h_list<A>(g: bool, ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    let ds: Vec<Doc<A>> = ds.into_iter().collect();
    let mut acc = empty();
    for p in ds.into_iter().rev() {
        let p = reduce_horiz(&p);
        if !p.is_empty() {
            acc = Doc::node(Node::Beside(p, g, acc));
        }
    }
    acc
}

/// List version of `beside` (`<>`).  `hcat`.
pub fn hcat<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    h_list(false, ds)
}

/// List version of `beside_sp` (`<+>`).  `hsep`.
pub fn hsep<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    h_list(true, ds)
}

/// List version of `above` (`$$`).  `vcat`.
pub fn vcat<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    let ds: Vec<Doc<A>> = ds.into_iter().collect();
    let mut acc = empty();
    for p in ds.into_iter().rev() {
        let p = reduce_vert(&p);
        if !p.is_empty() {
            acc = Doc::node(Node::Above(p, false, acc));
        }
    }
    acc
}

/// Nest (or indent) a document by a given number of positions, which may be
/// negative.  `nest`.
///
/// `nest 0 x = x`, `nest k (nest k' x) = nest (k+k') x`,
/// `nest k (x <> y) = nest k x <> nest k y`,
/// `nest k (x $$ y) = nest k x $$ nest k y`, `nest k empty = empty`, and
/// `x <> nest k y = x <> y` when `x` is non-empty.
pub fn nest<A>(k: i32, p: Doc<A>) -> Doc<A> {
    mk_nest(k, reduce_doc(&p))
}

/// `hang d1 n d2 = sep [d1, nest n d2]`.
pub fn hang<A>(d1: Doc<A>, n: i32, d2: Doc<A>) -> Doc<A> {
    sep([d1, nest(n, d2)])
}

/// `punctuate p [d1, ..., dn] = [d1 <> p, ..., dn-1 <> p, dn]`.
pub fn punctuate<A>(p: Doc<A>, ds: impl IntoIterator<Item = Doc<A>>) -> Vec<Doc<A>> {
    let ds: Vec<Doc<A>> = ds.into_iter().collect();
    let n = ds.len();
    ds.into_iter()
        .enumerate()
        .map(|(i, d)| if i + 1 == n { d } else { d.beside(p.clone()) })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Vertical and horizontal composition                                        */
/* -------------------------------------------------------------------------- */

impl<A> Doc<A> {
    /// `$$`: above, except that if the last line of the first argument stops at
    /// least one position before the first line of the second begins, the two
    /// lines overlap.  `text "hi" $$ nest 5 (text "there")` lays out as
    /// `hi   there`.
    ///
    /// Associative, with identity `empty`, and `(x $$ y) <> z = x $$ (y <> z)`
    /// when `y` is non-empty.
    pub fn above(self, q: Doc<A>) -> Doc<A> {
        above_(self, false, q)
    }

    /// `$+$`: above, with no overlapping.  Associative, with identity `empty`.
    pub fn above_no_overlap(self, q: Doc<A>) -> Doc<A> {
        above_(self, true, q)
    }

    /// `<>`: beside.  Associative, with identity `empty`.
    pub fn beside(self, q: Doc<A>) -> Doc<A> {
        beside__(self, false, q)
    }

    /// `<+>`: beside, separated by a space unless one of the arguments is
    /// `empty`.  Associative, with identity `empty`.
    pub fn beside_sp(self, q: Doc<A>) -> Doc<A> {
        beside__(self, true, q)
    }

    /// `<?>`: `hang a 2 b`.
    pub fn hang_2(self, q: Doc<A>) -> Doc<A> {
        hang(self, 2, q)
    }
}

/// `above_`.
fn above_<A>(p: Doc<A>, g: bool, q: Doc<A>) -> Doc<A> {
    if q.is_empty() {
        p
    } else if p.is_empty() {
        q
    } else {
        Doc::node(Node::Above(p, g, q))
    }
}

/// `beside_`.
fn beside__<A>(p: Doc<A>, g: bool, q: Doc<A>) -> Doc<A> {
    if q.is_empty() {
        p
    } else if p.is_empty() {
        q
    } else {
        Doc::node(Node::Beside(p, g, q))
    }
}

/// `above`: the library-internal one, whose third argument is already reduced.
fn above_r<A>(p: &Doc<A>, g: bool, q: Doc<A>) -> Doc<A> {
    match p.kind() {
        Kind::Above(p1, g1, q1) => {
            let inner = above_r(q1, g, q);
            above_r(p1, g1, inner)
        }
        Kind::Beside(..) => above_nest(&reduce_doc(p), g, 0, &reduce_doc(&q)),
        _ => above_nest(p, g, 0, &reduce_doc(&q)),
    }
}

/// `aboveNest p g k q = p $g$ nest k q`.
fn above_nest<A>(p: &Doc<A>, g: bool, k: i32, q: &Doc<A>) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, p2) => union_(
            above_nest(p1, g, k, q),
            above_nest(p2, g, k, q),
        ),
        Kind::Empty => mk_nest(k, q.clone()),
        // `p` cannot be Empty, so `nest_` rather than `mk_nest` is right.
        Kind::Nest(k1, p1) => nest_(k1, above_nest(p1, g, k - k1, q)),
        Kind::NilAbove(p1) => nil_above_(above_nest(p1, g, k, q)),
        Kind::TextBeside(s, p1) => {
            let k1 = k - s.size();
            let rest = if p1.is_empty() {
                nil_above_nest(g, k1, q)
            } else {
                above_nest(p1, g, k1, q)
            };
            text_beside_(s.clone(), rest)
        }
        Kind::Above(..) => unreachable!("above_nest Above"),
        Kind::Beside(..) => unreachable!("above_nest Beside"),
    }
}

/// `text s <> nilAboveNest g k q = text s <> (text "" $g$ nest k q)`.
fn nil_above_nest<A>(g: bool, mut k: i32, q: &Doc<A>) -> Doc<A> {
    let mut q = q.clone();
    loop {
        match q.kind() {
            // Here is why the `text s <>` is in the specification.
            Kind::Empty => return empty(),
            Kind::Nest(k1, q1) => {
                let q1 = q1.clone();
                k += k1;
                q = q1;
            }
            _ => {
                return if !g && k > 0 {
                    // No newline if there is no overlap.
                    text_beside_(
                        AnnotDetails::NoAnnot(TextDetails::Spaces(k as u32), k),
                        q,
                    )
                } else {
                    // Put them really above.
                    nil_above_(mk_nest(k, q))
                };
            }
        }
    }
}

/// `beside`: the library-internal one, whose third argument is already reduced.
fn beside_r<A>(p: &Doc<A>, g: bool, q: Doc<A>) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, p2) => union_(beside_r(p1, g, q.clone()), beside_r(p2, g, q)),
        Kind::Empty => q,
        Kind::Nest(k, p1) => nest_(k, beside_r(p1, g, q)),
        Kind::Beside(p1, g1, q1) => {
            if g1 == g {
                let inner = beside_r(q1, g, q);
                beside_r(p1, g1, inner)
            } else {
                beside_r(&reduce_doc(p), g, q)
            }
        }
        Kind::Above(..) => beside_r(&reduce_doc(p), g, q),
        Kind::NilAbove(p1) => nil_above_(beside_r(p1, g, q)),
        Kind::TextBeside(s, p1) => {
            let rest = if p1.is_empty() {
                nil_beside(g, q)
            } else {
                beside_r(p1, g, q)
            };
            text_beside_(s.clone(), rest)
        }
    }
}

/// `text "" <> nilBeside g p = text "" <g> p`.
fn nil_beside<A>(g: bool, mut p: Doc<A>) -> Doc<A> {
    loop {
        match p.kind() {
            // Hence the `text ""` in the specification.
            Kind::Empty => return empty(),
            Kind::Nest(_, p1) => {
                let p1 = p1.clone();
                p = p1;
            }
            _ => {
                return if g {
                    text_beside_(space_text(), p)
                } else {
                    p
                };
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* sep and cat                                                                */
/* -------------------------------------------------------------------------- */

/// Either [`hsep`] or [`vcat`].  `sep`.
///
/// Specification: `sep ps = oneLiner (hsep ps) `union` vcat ps`.
pub fn sep<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    sep_x(true, ds.into_iter().collect())
}

/// Either [`hcat`] or [`vcat`].  `cat`.
pub fn cat<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    sep_x(false, ds.into_iter().collect())
}

fn sep_x<A>(x: bool, ps: Vec<Doc<A>>) -> Doc<A> {
    let mut it = ps.into_iter();
    match it.next() {
        None => empty(),
        Some(p) => {
            let ps: Vec<Doc<A>> = it.collect();
            sep1(x, &reduce_doc(&p), 0, &ps)
        }
    }
}

/// `sep1 g k ys = sep (x : map (nest k) ys)`.
fn sep1<A>(g: bool, p: &Doc<A>, k: i32, ys: &[Doc<A>]) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, q) => union_(
            sep1(g, p1, k, ys),
            above_nest(q, false, k, &reduce_doc(&vcat(ys.to_vec()))),
        ),
        Kind::Empty => mk_nest(k, sep_x(g, ys.to_vec())),
        Kind::Nest(n, p1) => nest_(n, sep1(g, p1, k - n, ys)),
        Kind::NilAbove(p1) => nil_above_(above_nest(
            p1,
            false,
            k,
            &reduce_doc(&vcat(ys.to_vec())),
        )),
        Kind::TextBeside(s, p1) => {
            text_beside_(s.clone(), sep_nb(g, p1, k - s.size(), ys))
        }
        Kind::Above(..) => unreachable!("sep1 Above"),
        Kind::Beside(..) => unreachable!("sep1 Beside"),
    }
}

/// `sepNB p k ys = sep1 (text "" <> p) k ys`.  Called once we have already
/// found some text in the first item, so we have to eat up nests.
fn sep_nb<A>(g: bool, p: &Doc<A>, k: i32, ys: &[Doc<A>]) -> Doc<A> {
    match p.kind() {
        // Never triggered, because of the `TextBeside` invariant.
        Kind::Nest(_, p1) => sep_nb(g, p1, k, ys),
        Kind::Empty => {
            let rest = if g {
                hsep(ys.to_vec())
            } else {
                hcat(ys.to_vec())
            };
            mk_union(
                one_liner(&nil_beside(g, reduce_doc(&rest))),
                nil_above_nest(false, k, &reduce_doc(&vcat(ys.to_vec()))),
            )
        }
        _ => sep1(g, p, k, ys),
    }
}

/* -------------------------------------------------------------------------- */
/* fill                                                                       */
/* -------------------------------------------------------------------------- */

/// "Paragraph fill" version of [`cat`].  `fcat`.
pub fn fcat<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    fill(false, ds.into_iter().collect())
}

/// "Paragraph fill" version of [`sep`].  `fsep`.
///
/// This is the workhorse of Agda's error messages: `fwords`/`pwords` split a
/// sentence into words and `fsep` reflows it to the line width.
pub fn fsep<A>(ds: impl IntoIterator<Item = Doc<A>>) -> Doc<A> {
    fill(true, ds.into_iter().collect())
}

fn fill<A>(g: bool, ps: Vec<Doc<A>>) -> Doc<A> {
    let mut it = ps.into_iter();
    match it.next() {
        None => empty(),
        Some(p) => {
            let ps: Vec<Doc<A>> = it.collect();
            fill1(g, &reduce_doc(&p), 0, &ps)
        }
    }
}

fn fill1<A>(g: bool, p: &Doc<A>, k: i32, ys: &[Doc<A>]) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, q) => union_(
            fill1(g, p1, k, ys),
            above_nest(q, false, k, &fill(g, ys.to_vec())),
        ),
        Kind::Empty => mk_nest(k, fill(g, ys.to_vec())),
        Kind::Nest(n, p1) => nest_(n, fill1(g, p1, k - n, ys)),
        Kind::NilAbove(p1) => {
            nil_above_(above_nest(p1, false, k, &fill(g, ys.to_vec())))
        }
        Kind::TextBeside(s, p1) => {
            text_beside_(s.clone(), fill_nb(g, p1, k - s.size(), ys))
        }
        Kind::Above(..) => unreachable!("fill1 Above"),
        Kind::Beside(..) => unreachable!("fill1 Beside"),
    }
}

fn fill_nb<A>(g: bool, p: &Doc<A>, k: i32, ys: &[Doc<A>]) -> Doc<A> {
    match p.kind() {
        // Never triggered, because of the `TextBeside` invariant.
        Kind::Nest(_, p1) => fill_nb(g, p1, k, ys),
        Kind::Empty => {
            // Skip leading empty documents, then split off the first real one.
            let mut i = 0;
            while i < ys.len() && ys[i].is_empty() {
                i += 1;
            }
            if i == ys.len() {
                empty()
            } else {
                fill_nbe(g, k, &ys[i], &ys[i + 1..])
            }
        }
        _ => fill1(g, p, k, ys),
    }
}

fn fill_nbe<A>(g: bool, k: i32, y: &Doc<A>, ys: &[Doc<A>]) -> Doc<A> {
    let k1 = if g { k - 1 } else { k };
    let flat = elide_nest(&one_liner(&reduce_doc(y)));
    let mut all: Vec<Doc<A>> = Vec::with_capacity(ys.len() + 1);
    all.push(y.clone());
    all.extend_from_slice(ys);
    mk_union(
        nil_beside(g, fill1(g, &flat, k1, ys)),
        nil_above_nest(false, k, &fill(g, all)),
    )
}

fn elide_nest<A>(d: &Doc<A>) -> Doc<A> {
    match d.kind() {
        Kind::Nest(_, p) => p.clone(),
        _ => d.clone(),
    }
}

/* -------------------------------------------------------------------------- */
/* Selecting the best layout                                                  */
/* -------------------------------------------------------------------------- */

/// `best w r`: resolve every `Union` in favour of the layout that fits.
fn best<A>(w0: i32, r: i32, d: &Doc<A>) -> Doc<A> {
    fn get<A>(w: i32, r: i32, d: &Doc<A>) -> Doc<A> {
        match d.kind() {
            Kind::Empty => empty(),
            Kind::NoDoc => no_doc(),
            Kind::NilAbove(p) => nil_above_(get(w, r, p)),
            Kind::TextBeside(s, p) => {
                text_beside_(s.clone(), get1(w, r, s.size(), p))
            }
            Kind::Nest(k, p) => nest_(k, get(w - k, r, p)),
            Kind::Union(p, q) => nicest(w, r, get(w, r, p), get(w, r, q)),
            Kind::Above(..) => unreachable!("best get Above"),
            Kind::Beside(..) => unreachable!("best get Beside"),
        }
    }

    fn get1<A>(w: i32, r: i32, sl: i32, d: &Doc<A>) -> Doc<A> {
        match d.kind() {
            Kind::Empty => empty(),
            Kind::NoDoc => no_doc(),
            Kind::NilAbove(p) => nil_above_(get(w - sl, r, p)),
            Kind::TextBeside(s, p) => {
                text_beside_(s.clone(), get1(w, r, sl + s.size(), p))
            }
            Kind::Nest(_, p) => get1(w, r, sl, p),
            Kind::Union(p, q) => {
                nicest1(w, r, sl, get1(w, r, sl, p), get1(w, r, sl, q))
            }
            Kind::Above(..) => unreachable!("best get1 Above"),
            Kind::Beside(..) => unreachable!("best get1 Beside"),
        }
    }

    get(w0, r, d)
}

fn nicest<A>(w: i32, r: i32, p: Doc<A>, q: Doc<A>) -> Doc<A> {
    nicest1(w, r, 0, p, q)
}

fn nicest1<A>(w: i32, r: i32, sl: i32, p: Doc<A>, q: Doc<A>) -> Doc<A> {
    if fits(w.min(r) - sl, &p) {
        p
    } else {
        q
    }
}

/// Does the *first line* of the document fit in the space available?
fn fits<A>(n: i32, d: &Doc<A>) -> bool {
    if n < 0 {
        return false;
    }
    match d.kind() {
        Kind::NoDoc => false,
        Kind::Empty => true,
        Kind::NilAbove(_) => true,
        Kind::TextBeside(s, p) => fits(n - s.size(), p),
        Kind::Above(..) => unreachable!("fits Above"),
        Kind::Beside(..) => unreachable!("fits Beside"),
        Kind::Union(..) => unreachable!("fits Union"),
        Kind::Nest(..) => unreachable!("fits Nest"),
    }
}

/// `first`: its first argument if that is a non-empty set, else its second.
fn first<A>(p: Doc<A>, q: Doc<A>) -> Doc<A> {
    if non_empty_set(&p) {
        p
    } else {
        q
    }
}

fn non_empty_set<A>(d: &Doc<A>) -> bool {
    match d.kind() {
        Kind::NoDoc => false,
        Kind::Union(..) => true,
        Kind::Empty => true,
        Kind::NilAbove(_) => true,
        Kind::TextBeside(_, p) => non_empty_set(p),
        Kind::Nest(_, p) => non_empty_set(p),
        Kind::Above(..) => unreachable!("non_empty_set Above"),
        Kind::Beside(..) => unreachable!("non_empty_set Beside"),
    }
}

/// `oneLiner`: the one-line members of a set of documents.
fn one_liner<A>(d: &Doc<A>) -> Doc<A> {
    match d.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Empty => empty(),
        Kind::NilAbove(_) => no_doc(),
        Kind::TextBeside(s, p) => text_beside_(s.clone(), one_liner(p)),
        Kind::Nest(k, p) => nest_(k, one_liner(p)),
        Kind::Union(p, _) => one_liner(p),
        Kind::Above(..) => unreachable!("one_liner Above"),
        Kind::Beside(..) => unreachable!("one_liner Beside"),
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

/// Rendering mode.  `Mode`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Normal rendering: [`Style::line_length`] and [`Style::ribbons_per_line`]
    /// are respected.
    PageMode,
    /// With zig-zag cuts.
    ZigZagMode,
    /// No indentation, infinitely long lines (the line length is ignored), but
    /// explicit newlines (`text "one" $$ text "two"`) are respected.
    LeftMode,
    /// All on one line: the line length is ignored and explicit newlines are
    /// turned into spaces.
    OneLineMode,
}

/// A rendering style.  `Style`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Style {
    pub mode: Mode,
    /// Maximum length of a line, in characters.
    pub line_length: i32,
    /// Ratio of line length to ribbon length.  A *ribbon* is the characters on
    /// a line excluding indentation, so a line length of 100 with 2.0 ribbons
    /// per line allows up to 50 characters of ribbon while allowing 50
    /// characters of indentation.
    pub ribbons_per_line: f32,
}

impl Default for Style {
    /// The `pretty` library's `style`, which is what Agda uses: `PageMode`,
    /// a line length of 100 and 1.5 ribbons per line.
    ///
    /// Agda never changes these; the one place it builds a `Style` of its own
    /// is `Agda.Interaction.InteractionTop.decorate`, which is
    /// `renderStyle (style { mode = OneLineMode })` — see [`Style::one_line`].
    /// The resulting ribbon length is `round (100 / 1.5) = 67`, and that number
    /// is what decides where Agda's error messages wrap.
    fn default() -> Style {
        Style {
            mode: Mode::PageMode,
            line_length: 100,
            ribbons_per_line: 1.5,
        }
    }
}

impl Style {
    /// `style { mode = OneLineMode }`, used by the interaction layer.
    pub fn one_line() -> Style {
        Style {
            mode: Mode::OneLineMode,
            ..Style::default()
        }
    }

    /// The ribbon length this style implies: `round (lineLength / ribbonsPerLine)`.
    ///
    /// Haskell's `round` breaks ties to even, so this does too.
    pub fn ribbon_length(&self) -> i32 {
        round_half_even(self.line_length as f32 / self.ribbons_per_line)
    }
}

/// Haskell's `round :: Float -> Int`: nearest integer, ties to even.
fn round_half_even(x: f32) -> i32 {
    let f = x.floor();
    let d = x - f;
    let n = f as i32;
    if d < 0.5 {
        n
    } else if d > 0.5 {
        n + 1
    } else if n % 2 == 0 {
        n
    } else {
        n + 1
    }
}

/// Render a document to a `String` using the default [`Style`].  `render`.
///
/// There is no trailing newline, exactly as upstream.
pub fn render<A>(d: &Doc<A>) -> String {
    render_style(Style::default(), d)
}

/// Render a document to a `String` using the given [`Style`].  `renderStyle`.
pub fn render_style<A>(s: Style, d: &Doc<A>) -> String {
    let mut out = String::new();
    full_render_ann(s, d, &mut |ad| {
        if let AnnotDetails::NoAnnot(td, _) = ad {
            td.write_to(&mut out);
        }
    });
    out
}

/// The general rendering interface, ignoring annotations.  `fullRender`.
pub fn full_render<A>(s: Style, d: &Doc<A>, txt: &mut dyn FnMut(&TextDetails)) {
    full_render_ann(s, d, &mut |ad| {
        if let AnnotDetails::NoAnnot(td, _) = ad {
            txt(td);
        }
    });
}

/// The general rendering interface, supporting annotations.  `fullRenderAnn`.
///
/// `txt` is called once per token, in document order.
pub fn full_render_ann<A>(
    s: Style,
    doc: &Doc<A>,
    txt: &mut dyn FnMut(&AnnotDetails<A>),
) {
    match s.mode {
        Mode::OneLineMode => {
            easy_display(space_text(), false, &reduce_doc(doc), txt)
        }
        Mode::LeftMode => easy_display(nl_text(), true, &reduce_doc(doc), txt),
        _ => {
            let ribbon_len = s.ribbon_length();
            let best_line_len = match s.mode {
                // Upstream uses `maxBound`; any value that dominates the
                // ribbon length behaves identically, because `nicest1` only
                // ever looks at `min w r`.  Halving it avoids overflow when
                // `nest` subtracts from it.
                Mode::ZigZagMode => i32::MAX / 2,
                _ => s.line_length,
            };
            let d = best(best_line_len, ribbon_len, &reduce_doc(doc));
            display(s.mode, s.line_length, ribbon_len, &d, txt);
        }
    }
}

/// `easyDisplay`, for [`Mode::OneLineMode`] and [`Mode::LeftMode`].
///
/// `choose_first` selects between the branches of a `Union`: `LeftMode` takes
/// `first p q`, `OneLineMode` takes `q`.
fn easy_display<A>(
    nl_space_text: AnnotDetails<A>,
    choose_first: bool,
    doc: &Doc<A>,
    txt: &mut dyn FnMut(&AnnotDetails<A>),
) {
    let mut cur = doc.clone();
    loop {
        let next = match cur.kind() {
            Kind::NoDoc => unreachable!("easy_display: NoDoc"),
            Kind::Union(p, q) => {
                if choose_first {
                    first(p.clone(), q.clone())
                } else {
                    q.clone()
                }
            }
            Kind::Nest(_, p) => p.clone(),
            Kind::Empty => return,
            Kind::NilAbove(p) => {
                txt(&nl_space_text);
                p.clone()
            }
            Kind::TextBeside(s, p) => {
                txt(s);
                p.clone()
            }
            Kind::Above(..) => unreachable!("easy_display Above"),
            Kind::Beside(..) => unreachable!("easy_display Beside"),
        };
        cur = next;
    }
}

/// `display`, written as a loop over `lay`/`lay1`/`lay2` rather than as three
/// mutually recursive functions, so that the stack does not grow with the
/// number of output lines.
fn display<A>(
    m: Mode,
    page_width: i32,
    ribbon_width: i32,
    doc: &Doc<A>,
    txt: &mut dyn FnMut(&AnnotDetails<A>),
) {
    let gap_width = page_width - ribbon_width;
    let shift = gap_width / 2;
    let nl: AnnotDetails<A> = nl_text();

    let mut k: i32 = 0;
    let mut cur = doc.clone();
    'lay: loop {
        // lay k cur
        let (s, p) = match cur.kind() {
            Kind::Nest(k1, p) => {
                let p = p.clone();
                k += k1;
                cur = p;
                continue 'lay;
            }
            Kind::Empty => return,
            Kind::NilAbove(p) => {
                let p = p.clone();
                txt(&nl);
                cur = p;
                continue 'lay;
            }
            Kind::TextBeside(s, p) => (s.clone(), p.clone()),
            Kind::Above(..) => unreachable!("display lay Above"),
            Kind::Beside(..) => unreachable!("display lay Beside"),
            Kind::NoDoc => unreachable!("display lay NoDoc"),
            Kind::Union(..) => unreachable!("display lay Union"),
        };

        if m == Mode::ZigZagMode {
            if k >= gap_width {
                txt(&nl);
                txt(&AnnotDetails::NoAnnot(
                    TextDetails::Str(Rc::from("/".repeat(shift.max(0) as usize).as_str())),
                    shift,
                ));
                txt(&nl);
                k -= shift;
            } else if k < 0 {
                txt(&nl);
                txt(&AnnotDetails::NoAnnot(
                    TextDetails::Str(Rc::from("\\".repeat(shift.max(0) as usize).as_str())),
                    shift,
                ));
                txt(&nl);
                k += shift;
            }
        }

        // lay1 k s p
        txt(&AnnotDetails::NoAnnot(
            TextDetails::Spaces(k.max(0) as u32),
            k,
        ));
        txt(&s);
        let mut r = k + s.size();

        // lay2 r p
        let mut d2 = p;
        loop {
            let next = match d2.kind() {
                Kind::NilAbove(q) => {
                    let q = q.clone();
                    txt(&nl);
                    k = r;
                    cur = q;
                    continue 'lay;
                }
                Kind::TextBeside(s2, q) => {
                    txt(s2);
                    r += s2.size();
                    q.clone()
                }
                Kind::Nest(_, q) => q.clone(),
                Kind::Empty => return,
                Kind::Above(..) => unreachable!("display lay2 Above"),
                Kind::Beside(..) => unreachable!("display lay2 Beside"),
                Kind::NoDoc => unreachable!("display lay2 NoDoc"),
                Kind::Union(..) => unreachable!("display lay2 Union"),
            };
            d2 = next;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering annotations                                                      */
/* -------------------------------------------------------------------------- */

/// Where an annotation ended up in a rendered document.  `Span`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span<A> {
    /// Offset of the start of the annotated region, in characters of width.
    pub start: i32,
    /// Width of the annotated region.
    pub length: i32,
    pub annotation: Rc<A>,
}

/// The token stream a laid-out document produces, in document order.
///
/// This is materialised so that `AnnotStart` — which upstream carries no
/// payload, because the library's renderers fold from the right — can be paired
/// with the `AnnotEnd` that carries the annotation.
fn tokens<A>(s: Style, doc: &Doc<A>) -> Vec<AnnotDetails<A>> {
    let mut ts = Vec::new();
    full_render_ann(s, doc, &mut |ad| ts.push(ad.clone()));
    ts
}

/// Render out a `String`, interpreting the annotations as part of the result.
/// `renderDecorated`.
///
/// **Important**: the size of the text a start/end marker expands to does *not*
/// figure into the layout, so the document is laid out as though the
/// annotations were not there.  That is what makes it safe to emit ANSI escapes
/// or HTML tags this way.
pub fn render_decorated<A>(
    doc: &Doc<A>,
    start_ann: impl Fn(&A) -> String,
    end_ann: impl Fn(&A) -> String,
) -> String {
    let ts = tokens(Style::default(), doc);
    let starts = match_annotations(&ts);
    let mut out = String::new();
    for (i, t) in ts.iter().enumerate() {
        match t {
            AnnotDetails::AnnotStart => {
                if let Some(a) = &starts[i] {
                    out.push_str(&start_ann(a));
                }
            }
            AnnotDetails::AnnotEnd(a) => out.push_str(&end_ann(a)),
            AnnotDetails::NoAnnot(td, _) => td.write_to(&mut out),
        }
    }
    out
}

/// Render an annotated document to a `String` plus the list of annotated
/// regions.  `renderSpans`.
pub fn render_spans<A>(doc: &Doc<A>) -> (String, Vec<Span<A>>) {
    let ts = tokens(Style::default(), doc);
    let starts = match_annotations(&ts);
    let mut out = String::new();
    let mut spans = Vec::new();
    let mut open: Vec<(usize, i32)> = Vec::new();
    let mut offset = 0;
    for (i, t) in ts.iter().enumerate() {
        match t {
            AnnotDetails::AnnotStart => open.push((i, offset)),
            AnnotDetails::AnnotEnd(a) => {
                if let Some((_, start)) = open.pop() {
                    spans.push(Span {
                        start,
                        length: offset - start,
                        annotation: a.clone(),
                    });
                }
            }
            AnnotDetails::NoAnnot(td, l) => {
                td.write_to(&mut out);
                offset += l;
            }
        }
    }
    let _ = starts;
    (out, spans)
}

/// For every `AnnotStart` in the stream, the annotation of the `AnnotEnd` that
/// closes it.
fn match_annotations<A>(ts: &[AnnotDetails<A>]) -> Vec<Option<Rc<A>>> {
    let mut starts: Vec<Option<Rc<A>>> = vec![None; ts.len()];
    let mut stack: Vec<Rc<A>> = Vec::new();
    for i in (0..ts.len()).rev() {
        match &ts[i] {
            AnnotDetails::AnnotEnd(a) => stack.push(a.clone()),
            AnnotDetails::AnnotStart => starts[i] = stack.pop(),
            AnnotDetails::NoAnnot(..) => {}
        }
    }
    starts
}
