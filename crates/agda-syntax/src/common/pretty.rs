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
//! # Strictness
//!
//! The one thing that does not survive transcription is laziness, and here it
//! is not an optimisation: `fsep` builds a document whose `Union`s share their
//! tails, and every rewriting pass over it (`above_nest`, `beside_r`, `sep1`,
//! `fill1`, `best`) walks that sharing.  A strict transcription unfolds the
//! sharing into a tree with `2^(number of line breaks)` paths, which makes a
//! three-line `fsep` take seconds.  Sharing is restored explicitly, by
//! memoising each of those passes at its `Union` nodes; see [`UnionMemo`].
//! The documents built are identical — the whole module is checked against the
//! Haskell `pretty` package on a few thousand generated documents.
//!
//! Recursion depth is proportional to the *depth* of a document, not to the
//! number of lines in it: the list combinators ([`vcat`], [`hcat`], [`hsep`],
//! [`reduce_doc`]) and [`display`] are written iteratively, so a `vcat` of n
//! lines costs O(1) stack.

use crate::common::aspect::{
    range_definition_site, Aspect, Aspects, Induction, NameKind,
};
use crate::position::{HasRange, Interval, Position, PositionWithFile, Range, SrcFile};
use agda_utils::{AbsolutePath, List1};
use std::cell::OnceCell;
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
#[derive(Debug)]
pub enum AnnotDetails<A> {
    /// Opens an annotated region.
    AnnotStart,
    /// Text, with its width in characters.
    NoAnnot(TextDetails, i32),
    /// Closes an annotated region, carrying its annotation.
    AnnotEnd(Rc<A>),
}

/// Cloning never touches `A`: the payload is behind an [`Rc`].  A derived
/// instance would demand `A: Clone`, which upstream does not.
impl<A> Clone for AnnotDetails<A> {
    fn clone(&self) -> Self {
        match self {
            AnnotDetails::AnnotStart => AnnotDetails::AnnotStart,
            AnnotDetails::NoAnnot(td, l) => AnnotDetails::NoAnnot(td.clone(), *l),
            AnnotDetails::AnnotEnd(a) => AnnotDetails::AnnotEnd(a.clone()),
        }
    }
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
pub struct Doc<A = Aspects>(Repr<A>);

/// Cloning a document is a refcount bump — or nothing at all for the two
/// nullary constructors — and never requires `A: Clone`.
impl<A> Clone for Doc<A> {
    fn clone(&self) -> Self {
        Doc(match &self.0 {
            Repr::Empty => Repr::Empty,
            Repr::NoDoc => Repr::NoDoc,
            Repr::Node(n) => Repr::Node(n.clone()),
        })
    }
}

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
    /// A suspended rewrite: Haskell's unforced thunk.  [`Doc::kind`] forces
    /// it on first look and reads through it from then on.  See
    /// "Strictness" in the module documentation.
    Susp(OnceCell<Doc<A>>, std::cell::RefCell<Option<Susp<A>>>),
}

/// The rewrites that upstream leaves as thunks in the branches of a `Union`
/// (and that `best` leaves unforced below the first line).  Forcing one runs
/// the same function the strict code would have run.
enum Susp<A> {
    /// `aboveNest p g k q`.
    AboveNest(Doc<A>, bool, i32, Doc<A>),
    /// `beside p g q`.
    BesideR(Doc<A>, bool, Doc<A>),
    /// `sep1 g p k ys`.
    Sep1(Rc<SepCtx<A>>, Doc<A>, i32),
    /// `fill1 g p k ys`.
    Fill1(Rc<FillCtx<A>>, Doc<A>, i32, usize),
    /// `best`'s `get w r p`.
    Get(i32, i32, Doc<A>),
}

fn susp<A>(s: Susp<A>) -> Doc<A> {
    Doc::node(Node::Susp(OnceCell::new(), std::cell::RefCell::new(Some(s))))
}

fn force_susp<A>(s: Susp<A>) -> Doc<A> {
    match s {
        Susp::AboveNest(p, g, k, q) => above_nest(&p, g, k, &q),
        Susp::BesideR(p, g, q) => beside_r(&p, g, q),
        Susp::Sep1(ctx, p, k) => sep1(&ctx, &p, k, &mut UnionMemo::new()),
        Susp::Fill1(ctx, p, k, j) => fill1(&ctx, &p, k, j, &mut UnionMemo::new()),
        Susp::Get(w, r, p) => best_get(w, r, &p),
    }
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
                Node::Susp(v, s) => v
                    .get_or_init(|| {
                        let s = s.borrow_mut().take().expect("a suspension is forced once");
                        force_susp(s)
                    })
                    .kind(),
            },
        }
    }

    /// `isEmpty`, which is also `Agda.Utils.Null.null` for documents.  Like
    /// upstream's pattern match, it forces a suspension.
    pub fn is_empty(&self) -> bool {
        matches!(self.kind(), Kind::Empty)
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
    while let Some(next) = match cur.kind() {
        Kind::Beside(p, g, q) => {
            spine.push((p.clone(), g));
            Some(q.clone())
        }
        _ => None,
    } {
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
    while let Some(next) = match cur.kind() {
        Kind::Above(p, g, q) => {
            spine.push((p.clone(), g));
            Some(q.clone())
        }
        _ => None,
    } {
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
/* Sharing while rewriting documents                                          */
/* -------------------------------------------------------------------------- */

/// # Deviation from the Haskell original
///
/// `fsep`/`fcat` build a document whose `Union`s share their tails: in Haskell
/// the two branches of a fill point at the *same* thunk for "the rest of the
/// paragraph", so the document is a DAG with `O(n^2)` nodes, and every function
/// that rewrites a document — `above_nest`, `beside_r`, `sep1`, `fill1`, and
/// `best` itself — walks that DAG in linear time because a forced thunk stays
/// forced.
///
/// Evaluated strictly, the same walk unfolds the DAG into a tree, and the
/// number of root-to-leaf paths is `2^(number of line breaks)`: an `fsep` of a
/// three-line sentence already takes seconds, and one of five hundred words
/// never finishes.  Every such function therefore carries a memo table, keyed
/// by the identity of the node it is rewriting plus whatever else it varies
/// (an indentation, a column).  Branching only happens at `Union`, so only
/// `Union` nodes are memoised; the straight-line stretches between them are
/// short and are re-walked, which keeps the tables small.
///
/// The table holds on to the key document as well as the result, so the address
/// used as the key cannot be recycled by a later allocation while the entry is
/// live.
/// The key documents kept alive, and the rewritten document.
type MemoEntry<A> = (Doc<A>, Option<Doc<A>>, Doc<A>);

struct UnionMemo<A, K> {
    map: rustc_hash::FxHashMap<K, MemoEntry<A>>,
}

impl<A, K: std::hash::Hash + Eq> UnionMemo<A, K> {
    fn new() -> Self {
        // `FxHashMap::default` does not allocate, so making one per rewrite is
        // free for the documents that have no `Union` at all.
        UnionMemo {
            map: rustc_hash::FxHashMap::default(),
        }
    }

    fn get(&self, key: &K) -> Option<Doc<A>> {
        self.map.get(key).map(|(_, _, v)| v.clone())
    }

    fn put(&mut self, key: K, keep: &Doc<A>, keep2: Option<&Doc<A>>, v: Doc<A>) -> Doc<A> {
        self.map
            .insert(key, (keep.clone(), keep2.cloned(), v.clone()));
        v
    }
}

/// The identity of a document node, for use as a memo key.  `Empty` and `NoDoc`
/// get sentinels that no real allocation can collide with.
fn doc_id<A>(d: &Doc<A>) -> usize {
    match &d.0 {
        Repr::Empty => 0,
        Repr::NoDoc => 1,
        Repr::Node(n) => Rc::as_ptr(n) as usize,
    }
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
///
/// `g` and `q` are the same at every step, so the memo key is the node being
/// rewritten together with the indentation.
fn above_nest<A>(p: &Doc<A>, g: bool, k: i32, q: &Doc<A>) -> Doc<A> {
    above_nest_m(p, g, k, q, &mut UnionMemo::new())
}

fn above_nest_m<A>(
    p: &Doc<A>,
    g: bool,
    k: i32,
    q: &Doc<A>,
    memo: &mut UnionMemo<A, (usize, i32)>,
) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, p2) => {
            let key = (doc_id(p), k);
            if let Some(d) = memo.get(&key) {
                return d;
            }
            // Both branches are thunks upstream; `best` forces one of them
            // (and the first line of the other).
            let d = union_(
                susp(Susp::AboveNest(p1.clone(), g, k, q.clone())),
                susp(Susp::AboveNest(p2.clone(), g, k, q.clone())),
            );
            memo.put(key, p, None, d)
        }
        Kind::Empty => mk_nest(k, q.clone()),
        // `p` cannot be Empty, so `nest_` rather than `mk_nest` is right.
        Kind::Nest(k1, p1) => nest_(k1, above_nest_m(p1, g, k - k1, q, memo)),
        Kind::NilAbove(p1) => nil_above_(above_nest_m(p1, g, k, q, memo)),
        Kind::TextBeside(s, p1) => {
            let k1 = k - s.size();
            let rest = if p1.is_empty() {
                nil_above_nest(g, k1, q)
            } else {
                above_nest_m(p1, g, k1, q, memo)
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
///
/// Unlike [`above_nest`], the `Beside` case changes both `g` and `q`, so all
/// three go into the memo key.
fn beside_r<A>(p: &Doc<A>, g: bool, q: Doc<A>) -> Doc<A> {
    beside_r_m(p, g, q, &mut UnionMemo::new())
}

fn beside_r_m<A>(
    p: &Doc<A>,
    g: bool,
    q: Doc<A>,
    memo: &mut UnionMemo<A, (usize, bool, usize)>,
) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, p2) => {
            let key = (doc_id(p), g, doc_id(&q));
            if let Some(d) = memo.get(&key) {
                return d;
            }
            let d = union_(
                susp(Susp::BesideR(p1.clone(), g, q.clone())),
                susp(Susp::BesideR(p2.clone(), g, q.clone())),
            );
            memo.put(key, p, Some(&q), d)
        }
        Kind::Empty => q,
        Kind::Nest(k, p1) => nest_(k, beside_r_m(p1, g, q, memo)),
        Kind::Beside(p1, g1, q1) => {
            if g1 == g {
                let inner = beside_r_m(q1, g, q, memo);
                beside_r_m(p1, g1, inner, memo)
            } else {
                beside_r_m(&reduce_doc(p), g, q, memo)
            }
        }
        Kind::Above(..) => beside_r_m(&reduce_doc(p), g, q, memo),
        Kind::NilAbove(p1) => nil_above_(beside_r_m(p1, g, q, memo)),
        Kind::TextBeside(s, p1) => {
            let rest = if p1.is_empty() {
                nil_beside(g, q)
            } else {
                beside_r_m(p1, g, q, memo)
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
            // `vcat ys` is the same document at every step of `sep1`, so build
            // it once rather than once per `Union`.
            let ctx = Rc::new(SepCtx {
                g: x,
                ys: ps,
                vys: OnceCell::new(),
            });
            sep1(&ctx, &reduce_doc(&p), 0, &mut UnionMemo::new())
        }
    }
}

/// The parts of `sep1`/`sepNB` that do not change as the recursion descends.
struct SepCtx<A> {
    g: bool,
    ys: Vec<Doc<A>>,
    vys: OnceCell<Doc<A>>,
}

impl<A> SepCtx<A> {
    /// `reduceDoc (vcat ys)`.
    fn vcat_ys(&self) -> &Doc<A> {
        self.vys
            .get_or_init(|| reduce_doc(&vcat(self.ys.iter().cloned())))
    }
}

/// `sep1 g k ys = sep (x : map (nest k) ys)`.
fn sep1<A>(
    ctx: &Rc<SepCtx<A>>,
    p: &Doc<A>,
    k: i32,
    memo: &mut UnionMemo<A, (usize, i32)>,
) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, q) => {
            let key = (doc_id(p), k);
            if let Some(d) = memo.get(&key) {
                return d;
            }
            let left = susp(Susp::Sep1(ctx.clone(), p1.clone(), k));
            let d = union_(left, susp(Susp::AboveNest(q.clone(), false, k, ctx.vcat_ys().clone())));
            memo.put(key, p, None, d)
        }
        Kind::Empty => mk_nest(k, sep_x(ctx.g, ctx.ys.clone())),
        Kind::Nest(n, p1) => nest_(n, sep1(ctx, p1, k - n, memo)),
        Kind::NilAbove(p1) => {
            nil_above_(above_nest(p1, false, k, ctx.vcat_ys()))
        }
        Kind::TextBeside(s, p1) => {
            let size = s.size();
            text_beside_(s.clone(), sep_nb(ctx, p1, k - size, memo))
        }
        Kind::Above(..) => unreachable!("sep1 Above"),
        Kind::Beside(..) => unreachable!("sep1 Beside"),
    }
}

/// `sepNB p k ys = sep1 (text "" <> p) k ys`.  Called once we have already
/// found some text in the first item, so we have to eat up nests.
fn sep_nb<A>(
    ctx: &Rc<SepCtx<A>>,
    p: &Doc<A>,
    k: i32,
    memo: &mut UnionMemo<A, (usize, i32)>,
) -> Doc<A> {
    match p.kind() {
        // Never triggered, because of the `TextBeside` invariant.
        Kind::Nest(_, p1) => sep_nb(ctx, p1, k, memo),
        Kind::Empty => {
            let rest = if ctx.g {
                hsep(ctx.ys.iter().cloned())
            } else {
                hcat(ctx.ys.iter().cloned())
            };
            mk_union(
                one_liner(&nil_beside(ctx.g, reduce_doc(&rest))),
                nil_above_nest(false, k, ctx.vcat_ys()),
            )
        }
        _ => sep1(ctx, p, k, memo),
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

/// The parts of `fill` that do not change as the recursion descends, and
/// `fill g (all[i..])` memoised on `i`.
///
/// See [`fill_all`] for why the memo table is not an optimisation but a
/// requirement.
struct FillCtx<A> {
    g: bool,
    all: Vec<Doc<A>>,
    /// `fill g (all[i..])`, keyed by `i`.
    tails: std::cell::RefCell<rustc_hash::FxHashMap<usize, Doc<A>>>,
}

/// `fill1`, memoised on the node being rewritten, the indentation, and the
/// position of the first remaining document.
type FillUnions<A> = UnionMemo<A, (usize, i32, usize)>;

fn fill<A>(g: bool, ps: Vec<Doc<A>>) -> Doc<A> {
    let ctx = Rc::new(FillCtx {
        g,
        all: ps,
        tails: Default::default(),
    });
    fill_all(&ctx, 0, &mut UnionMemo::new())
}

/// # Deviation from the Haskell original
///
/// Upstream is `fill g (p:ps) = fill1 g (reduceDoc p) 0 ps`, and the recursion
/// on the tail happens in two places inside `fillNBE` — once for "keep this
/// word on the line" and once for "break before it".  In Haskell those two are
/// *the same thunk*, so the document `fsep` builds is a DAG with `O(n^2)`
/// nodes.  Evaluated strictly it would be a tree with `2^n` of them: an `fsep`
/// of a two-line sentence already takes seconds.
///
/// So the recursion is indexed by position in the (single, owned) list of
/// documents rather than by cons cell, and memoised on that index, which
/// restores the sharing.  The document built is identical.
fn fill_all<A>(ctx: &Rc<FillCtx<A>>, i: usize, memo: &mut FillUnions<A>) -> Doc<A> {
    if let Some(d) = ctx.tails.borrow().get(&i) {
        return d.clone();
    }
    let d = match ctx.all.get(i) {
        None => empty(),
        Some(p) => {
            let p = reduce_doc(p);
            fill1(ctx, &p, 0, i + 1, memo)
        }
    };
    ctx.tails.borrow_mut().insert(i, d.clone());
    d
}

/// `fill1 g p k (all[j..])`.
fn fill1<A>(
    ctx: &Rc<FillCtx<A>>,
    p: &Doc<A>,
    k: i32,
    j: usize,
    memo: &mut FillUnions<A>,
) -> Doc<A> {
    match p.kind() {
        Kind::NoDoc => no_doc(),
        Kind::Union(p1, q) => {
            let key = (doc_id(p), k, j);
            if let Some(d) = memo.get(&key) {
                return d;
            }
            // Both branches are thunks upstream.
            let left = susp(Susp::Fill1(ctx.clone(), p1.clone(), k, j));
            let tail = fill_all(ctx, j, memo);
            let d = union_(left, susp(Susp::AboveNest(q.clone(), false, k, tail)));
            memo.put(key, p, None, d)
        }
        Kind::Empty => {
            let tail = fill_all(ctx, j, memo);
            mk_nest(k, tail)
        }
        Kind::Nest(n, p1) => nest_(n, fill1(ctx, p1, k - n, j, memo)),
        Kind::NilAbove(p1) => {
            let tail = fill_all(ctx, j, memo);
            nil_above_(above_nest(p1, false, k, &tail))
        }
        Kind::TextBeside(s, p1) => {
            let size = s.size();
            let s = s.clone();
            text_beside_(s, fill_nb(ctx, p1, k - size, j, memo))
        }
        Kind::Above(..) => unreachable!("fill1 Above"),
        Kind::Beside(..) => unreachable!("fill1 Beside"),
    }
}

fn fill_nb<A>(
    ctx: &Rc<FillCtx<A>>,
    p: &Doc<A>,
    k: i32,
    j: usize,
    memo: &mut FillUnions<A>,
) -> Doc<A> {
    match p.kind() {
        // Never triggered, because of the `TextBeside` invariant.
        Kind::Nest(_, p1) => fill_nb(ctx, p1, k, j, memo),
        Kind::Empty => {
            // `fillNB g Empty k (Empty:ys) = fillNB g Empty k ys`.
            let mut i = j;
            while i < ctx.all.len() && ctx.all[i].is_empty() {
                i += 1;
            }
            if i == ctx.all.len() {
                empty()
            } else {
                fill_nbe(ctx, k, i, memo)
            }
        }
        _ => fill1(ctx, p, k, j, memo),
    }
}

/// `fillNBE g k y ys` with `y = all[i]` and `ys = all[i+1..]`.
fn fill_nbe<A>(ctx: &Rc<FillCtx<A>>, k: i32, i: usize, memo: &mut FillUnions<A>) -> Doc<A> {
    let g = ctx.g;
    let k1 = if g { k - 1 } else { k };
    let flat = elide_nest(&one_liner(&reduce_doc(&ctx.all[i])));
    let on_this_line = nil_beside(g, fill1(ctx, &flat, k1, i + 1, memo));
    let on_a_new_line = fill_all(ctx, i, memo);
    mk_union(
        on_this_line,
        nil_above_nest(false, k, &on_a_new_line),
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
///
/// Both halves memoise at `Union` nodes; `get` varies the line width as it
/// passes a `nest`, and `get1` varies the column reached so far.  Everything
/// below the first line of a layout is a suspension, as it is a thunk
/// upstream: `nicest` looks only at the first line of the left branch, so a
/// branch that does not fit is never laid out beyond it.
struct BestMemo<A> {
    get: UnionMemo<A, (usize, i32)>,
    get1: UnionMemo<A, (usize, i32, i32)>,
}

impl<A> BestMemo<A> {
    fn new() -> Self {
        BestMemo {
            get: UnionMemo::new(),
            get1: UnionMemo::new(),
        }
    }
}

fn best<A>(w0: i32, r: i32, d: &Doc<A>) -> Doc<A> {
    best_get(w0, r, d)
}

fn best_get<A>(w: i32, r: i32, d: &Doc<A>) -> Doc<A> {
    get(w, r, d, &mut BestMemo::new())
}

fn get<A>(w: i32, r: i32, d: &Doc<A>, m: &mut BestMemo<A>) -> Doc<A> {
    match d.kind() {
        Kind::Empty => empty(),
        Kind::NoDoc => no_doc(),
        Kind::NilAbove(p) => nil_above_(susp(Susp::Get(w, r, p.clone()))),
        Kind::TextBeside(s, p) => text_beside_(s.clone(), get1(w, r, s.size(), p, m)),
        Kind::Nest(k, p) => nest_(k, get(w - k, r, p, m)),
        // `nicest w r (get w p) (get w q)`, but only laying out the right
        // branch if the left one does not fit: `nicest1` inspects just the
        // first line of its left argument, and in Haskell the right one is
        // an unforced thunk.
        Kind::Union(p, q) => {
            let key = (doc_id(d), w);
            if let Some(x) = m.get.get(&key) {
                return x;
            }
            let a = get(w, r, p, m);
            let x = if fits(w.min(r), &a) { a } else { get(w, r, q, m) };
            m.get.put(key, d, None, x)
        }
        Kind::Above(..) => unreachable!("best get Above"),
        Kind::Beside(..) => unreachable!("best get Beside"),
    }
}

fn get1<A>(w: i32, r: i32, sl: i32, d: &Doc<A>, m: &mut BestMemo<A>) -> Doc<A> {
    match d.kind() {
        Kind::Empty => empty(),
        Kind::NoDoc => no_doc(),
        Kind::NilAbove(p) => nil_above_(susp(Susp::Get(w - sl, r, p.clone()))),
        Kind::TextBeside(s, p) => {
            let size = s.size();
            text_beside_(s.clone(), get1(w, r, sl + size, p, m))
        }
        Kind::Nest(_, p) => get1(w, r, sl, p, m),
        Kind::Union(p, q) => {
            let key = (doc_id(d), w, sl);
            if let Some(x) = m.get1.get(&key) {
                return x;
            }
            let a = get1(w, r, sl, p, m);
            let x = if fits(w.min(r) - sl, &a) { a } else { get1(w, r, sl, q, m) };
            m.get1.put(key, d, None, x)
        }
        Kind::Above(..) => unreachable!("best get1 Above"),
        Kind::Beside(..) => unreachable!("best get1 Beside"),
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
                    Doc::clone(q)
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
    let mut ts: Vec<AnnotDetails<A>> = Vec::new();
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
    let mut out = String::new();
    // Slots are allocated when a region opens and filled when it closes, so
    // that the spans come out ordered by their start, as upstream's
    // right-to-left fold happens to order them.
    let mut slots: Vec<Option<Span<A>>> = Vec::new();
    let mut open: Vec<(usize, i32)> = Vec::new();
    let mut offset = 0;
    for t in ts.iter() {
        match t {
            AnnotDetails::AnnotStart => {
                open.push((slots.len(), offset));
                slots.push(None);
            }
            AnnotDetails::AnnotEnd(a) => {
                if let Some((slot, start)) = open.pop() {
                    slots[slot] = Some(Span {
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
    (out, slots.into_iter().flatten().collect())
}

/// `treeToTextWithAnn . renderToTree` (`Agda.Utils.DocTree`): the text
/// [`render`] produces, and every annotated region as `(from, to,
/// annotation)` in character offsets from 0, in the order upstream's
/// linearizer (`linNode`) inserts them into its `RangeMap`: a region after
/// every region nested in it, siblings left to right — i.e. in the order
/// the regions close.  Empty regions are dropped (`RangeMap.insert` of an
/// empty range is the identity).
pub fn render_annotated<A>(doc: &Doc<A>) -> (String, Vec<(usize, usize, Rc<A>)>) {
    let ts = tokens(Style::default(), doc);
    let mut out = String::new();
    let mut pos = 0usize;
    let mut open: Vec<usize> = Vec::new();
    let mut spans = Vec::new();
    for t in ts.iter() {
        match t {
            AnnotDetails::AnnotStart => open.push(pos),
            AnnotDetails::AnnotEnd(a) => {
                if let Some(start) = open.pop() {
                    if start < pos {
                        spans.push((start, pos, a.clone()));
                    }
                }
            }
            AnnotDetails::NoAnnot(td, _) => {
                let before = out.len();
                td.write_to(&mut out);
                // `linText`: `Text.length`, characters.
                pos += out[before..].chars().count();
            }
        }
    }
    (out, spans)
}

/// A rendered document with its annotations: what upstream's info-buffer
/// encoders get from `treeToTextWithAnn (renderToTree doc)`.  `ann` is in
/// [`render_annotated`]'s order, offsets in characters from 0.
///
/// Text put together from several documents is concatenated here, with the
/// offsets shifted, where upstream would `vcat` (or `$$`) the documents and
/// render once; that is the same text and the same regions as long as each
/// part is laid out on lines of its own, which is what `vcat` does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AnnText {
    pub text: String,
    pub ann: Vec<(usize, usize, Aspects)>,
}

impl AnnText {
    /// [`render_annotated`].
    pub fn of_doc(d: &Doc) -> AnnText {
        let (text, ann) = render_annotated(d);
        AnnText {
            text,
            ann: ann.into_iter().map(|(a, b, x)| (a, b, (*x).clone())).collect(),
        }
    }

    /// Text with no annotations.
    pub fn plain(s: impl Into<String>) -> AnnText {
        AnnText {
            text: s.into(),
            ann: Vec::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    /// Append `o`, shifting its regions past this text.
    pub fn push(&mut self, o: &AnnText) {
        let off = self.text.chars().count();
        self.text.push_str(&o.text);
        self.ann.extend(o.ann.iter().map(|(a, b, x)| (a + off, b + off, x.clone())));
    }

    /// Append plain text.
    pub fn push_str(&mut self, s: &str) {
        self.text.push_str(s);
    }

    /// The parts joined by `sep`.
    pub fn join(parts: &[AnnText], sep: &str) -> AnnText {
        let mut out = AnnText::default();
        for (i, p) in parts.iter().enumerate() {
            if i > 0 {
                out.push_str(sep);
            }
            out.push(p);
        }
        out
    }
}

/* -------------------------------------------------------------------------- */
/* Rich messages (ragda only)                                                 */
/* -------------------------------------------------------------------------- */

static RICH_MESSAGES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Turn ragda's `--rich-messages` on or off (`docs/rich-messages.md`): set
/// once from the command line, before anything is printed.  Off, every
/// message is agda 2.9.0's, byte for byte.
pub fn set_rich_messages(on: bool) {
    RICH_MESSAGES.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Is `--rich-messages` on?  Every printer that departs from upstream under
/// it asks this.
pub fn rich_messages() -> bool {
    RICH_MESSAGES.load(std::sync::atomic::Ordering::Relaxed)
}

/// `d` annotated with `other`, under `--rich-messages` only.
pub fn rich_annotate(other: crate::common::aspect::OtherAspect, d: Doc) -> Doc {
    if !rich_messages() {
        return d;
    }
    let mut a = Aspects::default();
    a.other_aspects.insert(other);
    annotate(a, d)
}

/// The aspects of a section header named `name` (`docs/rich-messages.md`):
/// [`OtherAspect::Section`](crate::common::aspect::OtherAspect::Section), the
/// name as the note.
pub fn section_aspects(name: &str) -> Aspects {
    let mut a = Aspects::default();
    a.other_aspects.insert(crate::common::aspect::OtherAspect::Section);
    a.note = name.to_owned();
    a
}

/// `d`, a section header named `name`, under `--rich-messages` only.
pub fn rich_section(name: &str, d: Doc) -> Doc {
    if !rich_messages() {
        return d;
    }
    annotate(section_aspects(name), d)
}

/// `d` with aspect `asp`, under `--rich-messages` only.
pub fn rich_annotate_aspect(asp: Aspect, d: Doc) -> Doc {
    if !rich_messages() {
        return d;
    }
    annotate_aspect(asp, d)
}

impl AnnText {
    /// The text split at its newlines, each line with the regions inside it
    /// (a region across a line break is cut at it).
    pub fn lines(&self) -> Vec<AnnText> {
        let mut out = Vec::new();
        let mut start = 0usize;
        for l in self.text.split('\n') {
            let end = start + l.chars().count();
            let ann = self
                .ann
                .iter()
                .filter(|(a, b, _)| *a < end && *b > start)
                .map(|(a, b, x)| ((*a).max(start) - start, (*b).min(end) - start, x.clone()))
                .filter(|(a, b, _)| a < b)
                .collect();
            out.push(AnnText { text: l.to_owned(), ann });
            start = end + 1;
        }
        out
    }

    /// Annotate characters `from..to` with `a`.
    pub fn annotate_range(&mut self, from: usize, to: usize, a: Aspects) {
        if from < to {
            self.ann.push((from, to, a));
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Noted message bodies                                                       */
/* -------------------------------------------------------------------------- */

// Upstream keeps a diagnostic as a `Doc` until the frontend encodes it
// (`tcWarningDoc`, `prettyError`), so the info buffer gets the regions of
// every name and symbol in it.  This port hands most diagnostics on as text
// (`agda_tc` renders them, `agda_cli` assembles and sorts them, an interface
// stores them).  So the bodies rendered from a document are *noted* here,
// text to regions, and the Emacs encoder gives a body the regions noted for
// its text ([`annotate_noted`]).  A text noted twice with different regions
// is ambiguous and gets none.

/// [`Aspect`] without its `Rc`, so that a note can cross the checker's
/// worker threads.
#[derive(Clone, PartialEq, Eq, Debug)]
enum NotedAspect {
    Comment,
    Keyword,
    String,
    Number,
    Hole,
    Symbol,
    PrimitiveType,
    Name(Option<crate::common::aspect::NameKind>, bool),
    Pragma,
    Background,
    Markup,
    URL(String),
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct NotedAspects {
    aspect: Option<NotedAspect>,
    other_aspects: BTreeSet<crate::common::aspect::OtherAspect>,
    note: String,
    definition_site: Option<crate::common::aspect::DefinitionSite>,
    token_based: crate::common::aspect::TokenBased,
}

impl NotedAspects {
    fn of(a: &Aspects) -> NotedAspects {
        NotedAspects {
            aspect: a.aspect.as_ref().map(|x| match x {
                Aspect::Comment => NotedAspect::Comment,
                Aspect::Keyword => NotedAspect::Keyword,
                Aspect::String => NotedAspect::String,
                Aspect::Number => NotedAspect::Number,
                Aspect::Hole => NotedAspect::Hole,
                Aspect::Symbol => NotedAspect::Symbol,
                Aspect::PrimitiveType => NotedAspect::PrimitiveType,
                Aspect::Name(k, b) => NotedAspect::Name(*k, *b),
                Aspect::Pragma => NotedAspect::Pragma,
                Aspect::Background => NotedAspect::Background,
                Aspect::Markup => NotedAspect::Markup,
                Aspect::URL(u) => NotedAspect::URL(u.to_string()),
            }),
            other_aspects: a.other_aspects.clone(),
            note: a.note.clone(),
            definition_site: a.definition_site.clone(),
            token_based: a.token_based,
        }
    }

    fn get(&self) -> Aspects {
        Aspects {
            aspect: self.aspect.as_ref().map(|x| match x {
                NotedAspect::Comment => Aspect::Comment,
                NotedAspect::Keyword => Aspect::Keyword,
                NotedAspect::String => Aspect::String,
                NotedAspect::Number => Aspect::Number,
                NotedAspect::Hole => Aspect::Hole,
                NotedAspect::Symbol => Aspect::Symbol,
                NotedAspect::PrimitiveType => Aspect::PrimitiveType,
                NotedAspect::Name(k, b) => Aspect::Name(*k, *b),
                NotedAspect::Pragma => Aspect::Pragma,
                NotedAspect::Background => Aspect::Background,
                NotedAspect::Markup => Aspect::Markup,
                NotedAspect::URL(u) => Aspect::URL(Rc::from(u.as_str())),
            }),
            other_aspects: self.other_aspects.clone(),
            note: self.note.clone(),
            definition_site: self.definition_site.clone(),
            token_based: self.token_based,
        }
    }
}

/// `None`: noted with different regions.
type Noted = Option<Vec<(usize, usize, NotedAspects)>>;

#[derive(Default)]
struct NoteBook {
    texts: std::collections::HashMap<String, Noted>,
    /// The noted texts by their first line, with their number of lines.
    by_first_line: std::collections::HashMap<String, Vec<(usize, String)>>,
}

fn noted() -> std::sync::MutexGuard<'static, NoteBook> {
    static NOTED: std::sync::OnceLock<std::sync::Mutex<NoteBook>> = std::sync::OnceLock::new();
    NOTED
        .get_or_init(Default::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

/// Note `t`'s regions under its text, for [`annotate_noted`].
pub fn note_annotations(t: &AnnText) {
    if t.text.is_empty() {
        return;
    }
    let ann: Vec<_> = t.ann.iter().map(|(a, b, x)| (*a, *b, NotedAspects::of(x))).collect();
    let mut m = noted();
    match m.texts.get_mut(&t.text) {
        None => {
            m.texts.insert(t.text.clone(), Some(ann));
            let first = t.text.split('\n').next().unwrap_or("").to_owned();
            let n = t.text.split('\n').count();
            m.by_first_line.entry(first).or_default().push((n, t.text.clone()));
        }
        Some(old) => {
            if old.as_ref() != Some(&ann) {
                *old = None;
            }
        }
    }
}

/// `render d`, its regions noted ([`note_annotations`]): for a diagnostic's
/// body, which goes on as text.
pub fn render_noted(d: &Doc) -> String {
    let s = render(d);
    let t = AnnText::of_doc(d);
    if t.text == s {
        note_annotations(&t);
    }
    s
}

/// Forget every note: a new load renders its diagnostics afresh, and a name's
/// site may have moved since.
pub fn clear_noted() {
    let mut m = noted();
    m.texts.clear();
    m.by_first_line.clear();
}

/// The regions noted for exactly `s`: `None` if it was not noted, or noted
/// ambiguously.
pub fn noted_annotations(s: &str) -> Option<AnnText> {
    let m = noted();
    let ann = m.texts.get(s)?.as_ref()?;
    Some(AnnText {
        text: s.to_owned(),
        ann: ann.iter().map(|(a, b, x)| (*a, *b, x.get())).collect(),
    })
}

/// `s`, a diagnostic's body, with the regions noted for it: the lines are
/// covered from the top by the longest runs of lines that were noted
/// ([`noted_annotations`]), possibly as a whole indented by some spaces (a
/// `nest` applied to the text); lines no run covers are plain.  `None` when
/// no line is covered.
pub fn annotate_noted(s: &str) -> Option<AnnText> {
    let lines: Vec<&str> = s.split('\n').collect();
    // `(lines, indentation, text)` of the longest noted run from `i`.
    let run_at = |i: usize| -> Option<(usize, usize, String)> {
        let m = noted();
        let line = lines[i];
        let indent = line.len() - line.trim_start_matches(' ').len();
        let mut best: Option<(usize, usize, String)> = None;
        for k in 0..=indent {
            let Some(cands) = m.by_first_line.get(&line[k..]) else { continue };
            let pad = " ".repeat(k);
            for (n, text) in cands {
                if i + n > lines.len() || best.as_ref().is_some_and(|b| b.0 >= *n) {
                    continue;
                }
                let seg = &lines[i..i + n];
                if !seg.iter().all(|l| l.is_empty() || l.starts_with(&pad)) {
                    continue;
                }
                let inner: Vec<&str> = seg.iter().map(|l| if l.is_empty() { *l } else { &l[k..] }).collect();
                if inner.join("\n") == *text && matches!(m.texts.get(text), Some(Some(_))) {
                    best = Some((*n, k, text.clone()));
                }
            }
        }
        best
    };
    let mut out = AnnText::default();
    let mut any = false;
    let mut i = 0;
    while i < lines.len() {
        if i > 0 {
            out.push_str("\n");
        }
        match run_at(i).and_then(|(n, k, text)| Some((n, k, noted_annotations(&text)?))) {
            Some((n, k, t)) => {
                let t = if k > 0 { indent_ann(&t, k) } else { t };
                any |= !t.ann.is_empty();
                out.push(&t);
                i += n;
            }
            None => {
                out.push_str(lines[i]);
                i += 1;
            }
        }
    }
    any.then_some(out)
}

/// `t` with every non-empty line indented by `k` spaces, its regions moved
/// along.
fn indent_ann(t: &AnnText, k: usize) -> AnnText {
    // The shift of each character offset: `k` per non-empty line started
    // at or before it.
    let mut starts: Vec<(usize, usize)> = Vec::new(); // (offset of line start, shift from there on)
    let mut text = String::new();
    let mut off = 0usize;
    let mut shift = 0usize;
    for (n, l) in t.text.split('\n').enumerate() {
        if n > 0 {
            text.push('\n');
            off += 1;
        }
        if !l.is_empty() {
            shift += k;
            text.push_str(&" ".repeat(k));
        }
        starts.push((off, shift));
        text.push_str(l);
        off += l.chars().count();
    }
    let at = |p: usize, end: bool| -> usize {
        // The line `p` is in; an end offset at a line's start belongs to the
        // line before.
        let idx = starts
            .iter()
            .rposition(|(s, _)| if end { *s < p } else { *s <= p })
            .unwrap_or(0);
        p + starts[idx].1
    };
    AnnText {
        text,
        ann: t.ann.iter().map(|(a, b, x)| (at(*a, false), at(*b, true), x.clone())).collect(),
    }
}

impl From<String> for AnnText {
    fn from(s: String) -> AnnText {
        AnnText::plain(s)
    }
}

impl From<&str> for AnnText {
    fn from(s: &str) -> AnnText {
        AnnText::plain(s)
    }
}

impl std::fmt::Display for AnnText {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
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

/* -------------------------------------------------------------------------- */
/* Annotating documents                                                       */
/* -------------------------------------------------------------------------- */

impl<A> Doc<A> {
    /// Attach an annotation to a document, unconditionally.  `P.annotate`.
    ///
    /// Agda's own [`annotate`] wraps this and skips null `Aspects`.
    pub fn annotate_with(self, a: Rc<A>) -> Doc<A> {
        text_beside_(
            AnnotDetails::AnnotStart,
            beside_r(
                &reduce_doc(&self),
                false,
                text_beside_(AnnotDetails::AnnotEnd(a), empty()),
            ),
        )
    }
}

/* -------------------------------------------------------------------------- */
/* The Pretty class                                                           */
/* -------------------------------------------------------------------------- */

/// While `Show`/`Debug` is for rendering data in source syntax, `Pretty` is for
/// displaying data to the world, i.e. to the user and the environment.
///
/// Atomic data has no inner document structure, so just implement `pretty` as
/// `text(...)`.
///
/// # Deviation from the Haskell original
///
/// The Haskell class has `{-# MINIMAL pretty | prettyPrec #-}`, which Rust
/// cannot express: the two defaults are mutually recursive, so an
/// implementation that overrides *neither* will loop.  Override at least one.
pub trait Pretty {
    /// `pretty`.
    fn pretty(&self) -> Doc {
        self.pretty_prec(0)
    }

    /// `prettyPrec`: pretty-print at the given precedence level, adding
    /// parentheses where the level requires them.
    fn pretty_prec(&self, _p: i32) -> Doc {
        self.pretty()
    }

    /// `prettyList`, an associated function because it prints a whole list at
    /// once: `[a, b, c]` by default, but `String` overrides it.
    fn pretty_list(xs: &[Self]) -> Doc
    where
        Self: Sized,
    {
        brackets(pretty_list_(xs))
    }
}

/// Use instead of `show` when printing to the world.  `prettyShow`.
pub fn pretty_show<T: Pretty + ?Sized>(x: &T) -> String {
    render(&x.pretty())
}

macro_rules! pretty_via_display {
    ($($t:ty),* $(,)?) => {$(
        impl Pretty for $t {
            fn pretty(&self) -> Doc {
                text(self.to_string())
            }
        }
    )*};
}

// `instance Pretty Bool/Int/Int32/Integer/Word32/Word64`, plus the Rust
// integer types the port actually uses where Haskell used `Int`.
pretty_via_display!(bool, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);

impl Pretty for f64 {
    /// `instance Pretty Double`, via `Agda.Utils.Float.toStringWithoutDotZero`.
    fn pretty(&self) -> Doc {
        text(to_string_without_dot_zero(*self))
    }
}

impl Pretty for str {
    /// `instance Pretty Text`, and `instance Pretty [Char]` via `prettyList`.
    fn pretty(&self) -> Doc {
        text(self)
    }
}

impl Pretty for String {
    fn pretty(&self) -> Doc {
        text(self)
    }
}

impl Pretty for char {
    fn pretty(&self) -> Doc {
        text(self.to_string())
    }

    /// `prettyList = text`: a list of characters prints as the string itself,
    /// not as `[a, b, c]`.
    fn pretty_list(xs: &[char]) -> Doc {
        text(xs.iter().collect::<String>())
    }
}

impl Pretty for Doc {
    fn pretty(&self) -> Doc {
        self.clone()
    }
}

impl Pretty for () {
    fn pretty(&self) -> Doc {
        empty()
    }
}

impl<A: Pretty, B: Pretty> Pretty for (A, B) {
    fn pretty(&self) -> Doc {
        parens(self.0.pretty().beside(comma()).beside_sp(self.1.pretty()))
    }
}

impl<T: Pretty> Pretty for Option<T> {
    fn pretty_prec(&self, p: i32) -> Doc {
        match self {
            None => empty(),
            Some(x) => x.pretty_prec(p),
        }
    }
}

impl<T: Pretty> Pretty for Vec<T> {
    fn pretty(&self) -> Doc {
        T::pretty_list(self)
    }
}

impl<T: Pretty> Pretty for [T] {
    fn pretty(&self) -> Doc {
        T::pretty_list(self)
    }
}

impl<T: Pretty> Pretty for List1<T> {
    fn pretty(&self) -> Doc {
        T::pretty_list(self.as_slice())
    }
}

impl<T: Pretty + ?Sized> Pretty for &T {
    fn pretty_prec(&self, p: i32) -> Doc {
        (**self).pretty_prec(p)
    }
}

impl<T: Pretty + ?Sized> Pretty for Box<T> {
    fn pretty_prec(&self, p: i32) -> Doc {
        (**self).pretty_prec(p)
    }
}

impl<T: Pretty + ?Sized> Pretty for Rc<T> {
    fn pretty_prec(&self, p: i32) -> Doc {
        (**self).pretty_prec(p)
    }
}

impl<T: Pretty> Pretty for BTreeSet<T> {
    /// `instance Pretty (Set a)` (and `IntSet`).
    fn pretty(&self) -> Doc {
        pretty_set(self.iter())
    }
}

impl<K: Pretty, V: Pretty> Pretty for BTreeMap<K, V> {
    /// `instance Pretty (Map k v)` (and `IntMap`).
    fn pretty(&self) -> Doc {
        pretty_map(self.iter())
    }
}

/* -- the position instances, which live here to avoid an import cycle ------ */

impl Pretty for AbsolutePath {
    fn pretty(&self) -> Doc {
        text(self.as_str())
    }
}

impl Pretty for SrcFile {
    /// `instance Pretty RangeFile`, plus the `Strict.Maybe` wrapper: an absent
    /// file prints as nothing.
    fn pretty(&self) -> Doc {
        match self.path() {
            None => empty(),
            Some(p) => p.pretty(),
        }
    }
}

// The position instances render the same text as the `Display` impls of
// `crate::position` (`12.5`, `3.5-14`, `3.5-7.2`, `f:3.5-14`), with
// upstream's annotations: the `.` and the file's `:` are `dot` and `colon`,
// highlighted as symbols (`Agda.Syntax.Common.Pretty`); the numbers and the
// `-` are plain text.

/// `prettyLineColumn (Pn _ _ l c) = pretty l <> dot <> pretty c`.
pub fn pretty_line_column(p: Position) -> Doc {
    text(p.line.to_string()).beside(dot()).beside(text(p.col.to_string()))
}

/// `applyUnlessNull (pretty f) (\ d -> ((d <> colon) <>))`: the file, if
/// any, and a `colon` before `d`.
fn with_file(file: Option<String>, d: Doc) -> Doc {
    match file {
        Some(f) if !f.is_empty() => text(f).beside(colon()).beside(d),
        _ => d,
    }
}

impl Pretty for Position {
    /// `instance Pretty PositionWithoutFile`.
    fn pretty(&self) -> Doc {
        pretty_line_column(*self)
    }
}

impl Pretty for PositionWithFile {
    /// `instance Pretty (Position' (Strict.Maybe a))`.
    fn pretty(&self) -> Doc {
        with_file(self.file.path().map(|p| p.to_string()), pretty_line_column(self.position))
    }
}

/// `prettyInterval`.
pub fn pretty_interval(s: Position, e: Position) -> Doc {
    let start = pretty_line_column(s);
    if s == e {
        return start;
    }
    let end = if s.line == e.line {
        text(e.col.to_string())
    } else {
        pretty_line_column(e)
    };
    start.beside(text("-")).beside(end)
}

impl Pretty for Interval {
    /// `instance Pretty (Interval' a)`.  The Rust `Interval` carries no file —
    /// it is upstream's `IntervalWithoutFile` — so there is no `f:` prefix
    /// here; [`Range`] adds it.
    fn pretty(&self) -> Doc {
        pretty_interval(self.start, self.end)
    }
}

impl Pretty for Range {
    /// `instance Pretty (Range' a)`: the convex hull of the range, prefixed
    /// with the file when there is one.
    ///
    /// A range with no intervals is `empty`, not `text ""`: it has to vanish
    /// from the `hsep` that builds an error header, rather than contribute a
    /// zero-width line.
    fn pretty(&self) -> Doc {
        match self.to_interval() {
            None => empty(),
            Some(iv) => with_file(self.file().path().map(|p| p.to_string()), iv.pretty()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Doc utilities                                                              */
/* -------------------------------------------------------------------------- */

/// `vsep`: like [`vcat`], but with a blank line between the documents.
///
/// Note that the separator is `text ""`, which is one line high and zero wide,
/// not [`empty`], which would be dropped.
pub fn vsep(ds: impl IntoIterator<Item = Doc>) -> Doc {
    let ds: Vec<Doc> = ds.into_iter().collect();
    let mut out: Vec<Doc> = Vec::with_capacity(ds.len() * 2);
    for (i, d) in ds.into_iter().enumerate() {
        if i > 0 {
            out.push(text(""));
        }
        out.push(d);
    }
    vcat(out)
}

/// Haskell's `words`: split on whitespace, dropping empty fields.
fn haskell_words(s: &str) -> impl Iterator<Item = &str> {
    s.split_whitespace()
}

/// Haskell's `lines`: split on `'\n'`, with no trailing empty field for a
/// string that ends in a newline.  (Unlike Rust's `str::lines` it does not
/// strip a preceding `'\r'`.)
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

/// `twords`/`pwords`: split a sentence into one document per word.
pub fn pwords(s: &str) -> Vec<Doc> {
    haskell_words(s).map(text).collect()
}

/// `fwords`: [`pwords`] reflowed with [`fsep`].
pub fn fwords(s: &str) -> Doc {
    fsep(pwords(s))
}

/// Separate, but only if both separees are non-null.  `hsepWith`.
pub fn hsep_with(sep: Doc, d1: Doc, d2: Doc) -> Doc {
    if d2.is_empty() {
        d1
    } else if d1.is_empty() {
        d2
    } else {
        d1.beside_sp(sep).beside_sp(d2)
    }
}

/// Comma separated list, without the brackets.  `prettyList_`.
pub fn pretty_list_<'a, T: Pretty + 'a>(xs: impl IntoIterator<Item = &'a T>) -> Doc {
    fsep(punctuate(comma(), xs.into_iter().map(Pretty::pretty)))
}

/// Pretty print a set.  `prettySet`.
pub fn pretty_set<'a, T: Pretty + 'a>(xs: impl IntoIterator<Item = &'a T>) -> Doc {
    braces(pretty_list_(xs))
}

/// Pretty print an association list.  `prettyMap`.
pub fn pretty_map<'a, K: Pretty + 'a, V: Pretty + 'a>(
    xs: impl IntoIterator<Item = (&'a K, &'a V)>,
) -> Doc {
    braces(fsep(punctuate(
        comma(),
        xs.into_iter().map(|(k, v)| pretty_assign(k, v)),
    )))
}

/// Pretty print a single association.  `prettyAssign`.
pub fn pretty_assign<K: Pretty + ?Sized, V: Pretty + ?Sized>(k: &K, v: &V) -> Doc {
    sep([
        k.pretty_prec(1).beside_sp(hl_symbol(text("->"))),
        nest(2, v.pretty()),
    ])
}

/// Apply [`parens`] to a document if the boolean is true.  `mparens`.
///
/// (Upstream notes that `pretty >= 1.1.2.0` calls this `maybeParens`, but that
/// name was not used because of haskell/pretty#40.)
pub fn mparens(b: bool, d: Doc) -> Doc {
    if b {
        parens(d)
    } else {
        d
    }
}

/// Only wrap in parentheses if not [`empty`].  `parensNonEmpty`.
pub fn parens_non_empty(d: Doc) -> Doc {
    if d.is_empty() {
        empty()
    } else {
        parens(d)
    }
}

/// Return [`empty`] for empty strings.  `textNonEmpty`.
pub fn text_non_empty(s: &str) -> Doc {
    if s.is_empty() {
        empty()
    } else {
        text(s)
    }
}

/// `align max rows` lays out the elements of `rows` in two columns, with the
/// second components aligned.  The alignment column of the second components is
/// at most `max` characters to the right of the left-most column.
///
/// Precondition: `max > 0`.
pub fn align(max: usize, rows: Vec<(String, Doc)>) -> Doc {
    let max_len = rows
        .iter()
        .map(|(s, _)| s.chars().count())
        .filter(|&l| l < max)
        .max()
        .unwrap_or(0);
    vcat(
        rows.into_iter()
            .map(|(s, d)| text(s).above(nest(max_len as i32 + 1, d)))
            .collect::<Vec<_>>(),
    )
}

/// [`align`], each label a document of its own (its text the string, for
/// the width): ragda's `--rich-messages`, where the labels are annotated.
pub fn align_docs(max: usize, rows: Vec<(String, Doc, Doc)>) -> Doc {
    let max_len = rows
        .iter()
        .map(|(s, _, _)| s.chars().count())
        .filter(|&l| l < max)
        .max()
        .unwrap_or(0);
    vcat(
        rows.into_iter()
            .map(|(_, l, d)| l.above(nest(max_len as i32 + 1, d)))
            .collect::<Vec<_>>(),
    )
}

/// Handles strings with newlines properly, preserving indentation.
/// `multiLineText`.
pub fn multi_line_text(s: &str) -> Doc {
    vcat(haskell_lines(s).into_iter().map(text).collect::<Vec<Doc>>())
}

/// `pshow = text . show`.  Rust's nearest equivalent of `Show` is `Debug`.
pub fn pshow<T: std::fmt::Debug + ?Sized>(x: &T) -> Doc {
    text(format!("{x:?}"))
}

/// `singPlural xs singular plural`.
///
/// # Deviation from the Haskell original
///
/// Upstream takes the collection and calls `natSize` on it through the `Sized`
/// class, which is not ported yet; this takes the size directly.
pub fn sing_plural<C>(n: usize, singular: C, plural: C) -> C {
    if n == 1 {
        singular
    } else {
        plural
    }
}

/// `pluralS xs d`: append an `s` to `d` unless there is exactly one thing.
pub fn plural_s(n: usize, d: Doc) -> Doc {
    if n == 1 {
        d
    } else {
        d.beside(text("s"))
    }
}

/// Used for with-like telescopes.  `prefixedThings`.
pub fn prefixed_things(kw: Doc, docs: Vec<Doc>) -> Doc {
    let mut it = docs.into_iter();
    match it.next() {
        None => empty(),
        Some(doc) => {
            let mut out = vec![kw.beside_sp(doc)];
            out.extend(it.map(|d| hl_symbol(text("|")).beside_sp(d)));
            fsep(out)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Annotations                                                                */
/* -------------------------------------------------------------------------- */

/// Only adds an annotation node if the [`Aspects`] is non-null.  `annotate`.
pub fn annotate(a: Aspects, x: Doc) -> Doc {
    if a.is_null() {
        x
    } else {
        x.annotate_with(Rc::new(a))
    }
}

/// Attach a simple [`Aspect`], rather than a full set of [`Aspects`], to a
/// document.  `annotateAspect`.
pub fn annotate_aspect(a: Aspect, x: Doc) -> Doc {
    annotate(Aspects::of_aspect(a), x)
}

/// Attach a link to a document (cf. LaTeX `\href`).  `href`.
pub fn href(target: &str, x: Doc) -> Doc {
    annotate_aspect(Aspect::URL(Rc::from(target)), x)
}

/// A URL formatted as a link (cf. LaTeX `\url`).  `url`.
pub fn url(s: &str) -> Doc {
    href(s, text(s))
}

/// Link to an issue on the Agda bug tracker.  `githubIssue`.
pub fn github_issue(n: u32) -> Doc {
    url(&format!("https://github.com/agda/agda/issues/{n}"))
}

/// Attach the position of something as the "binding site" of a document.
/// `definedAt`.
pub fn defined_at<T: HasRange + ?Sized>(doc: Doc, p: &T) -> Doc {
    annotate(range_definition_site(p), doc)
}

/* -- basic syntax highlighting helpers ------------------------------------- */

/// `hlComment`.
pub fn hl_comment(d: Doc) -> Doc {
    annotate_aspect(Aspect::Comment, d)
}
/// `hlSymbol`.
pub fn hl_symbol(d: Doc) -> Doc {
    annotate_aspect(Aspect::Symbol, d)
}
/// `hlKeyword`.
pub fn hl_keyword(d: Doc) -> Doc {
    annotate_aspect(Aspect::Keyword, d)
}
/// `hlString`.
pub fn hl_string(d: Doc) -> Doc {
    annotate_aspect(Aspect::String, d)
}
/// `hlNumber`.
pub fn hl_number(d: Doc) -> Doc {
    annotate_aspect(Aspect::Number, d)
}
/// `hlHole`.
pub fn hl_hole(d: Doc) -> Doc {
    annotate_aspect(Aspect::Hole, d)
}
/// `hlPrimitiveType`.
pub fn hl_primitive_type(d: Doc) -> Doc {
    annotate_aspect(Aspect::PrimitiveType, d)
}
/// `hlPragma`.
pub fn hl_pragma(d: Doc) -> Doc {
    annotate_aspect(Aspect::Pragma, d)
}

/* -- helpers introducing NameKinds ----------------------------------------- */

/// `hlNameKind`.
pub fn hl_name_kind(k: NameKind, d: Doc) -> Doc {
    annotate_aspect(Aspect::Name(Some(k), false), d)
}

/// `hlBound`.
pub fn hl_bound(d: Doc) -> Doc {
    hl_name_kind(NameKind::Bound, d)
}
/// `hlGeneralizable`.
pub fn hl_generalizable(d: Doc) -> Doc {
    hl_name_kind(NameKind::Generalizable, d)
}
/// `hlDatatype`.
pub fn hl_datatype(d: Doc) -> Doc {
    hl_name_kind(NameKind::Datatype, d)
}
/// `hlField`.
pub fn hl_field(d: Doc) -> Doc {
    hl_name_kind(NameKind::Field, d)
}
/// `hlFunction`.
pub fn hl_function(d: Doc) -> Doc {
    hl_name_kind(NameKind::Function, d)
}
/// `hlModule`.
pub fn hl_module(d: Doc) -> Doc {
    hl_name_kind(NameKind::Module, d)
}
/// `hlPostulate`.
pub fn hl_postulate(d: Doc) -> Doc {
    hl_name_kind(NameKind::Postulate, d)
}
/// `hlPrimitive`.
pub fn hl_primitive(d: Doc) -> Doc {
    hl_name_kind(NameKind::Primitive, d)
}
/// `hlRecord`.
pub fn hl_record(d: Doc) -> Doc {
    hl_name_kind(NameKind::Record, d)
}
/// `hlArgument`.
pub fn hl_argument(d: Doc) -> Doc {
    hl_name_kind(NameKind::Argument, d)
}
/// `hlMacro`.
pub fn hl_macro(d: Doc) -> Doc {
    hl_name_kind(NameKind::Macro, d)
}
/// `hlConstructor`.
pub fn hl_constructor(i: Induction, d: Doc) -> Doc {
    hl_name_kind(NameKind::Constructor(i), d)
}

/* -------------------------------------------------------------------------- */
/* Delimiter wrappers                                                         */
/* -------------------------------------------------------------------------- */
//
// These use the `Symbol` highlight for the punctuation characters, which is why
// they shadow the unannotated versions the library exports.

/// Wrap a document in `(...)`.
pub fn parens(p: Doc) -> Doc {
    lparen().beside(p).beside(rparen())
}
/// Wrap a document in `[...]`.
pub fn brackets(p: Doc) -> Doc {
    lbrack().beside(p).beside(rbrack())
}
/// Wrap a document in `{...}`.
pub fn braces(p: Doc) -> Doc {
    lbrace().beside(p).beside(rbrace())
}
/// Wrap a document in `'...'`.
pub fn quotes(p: Doc) -> Doc {
    hl_symbol(char('\'')).beside(p).beside(hl_symbol(char('\'')))
}
/// Wrap a document in `"..."`.
pub fn double_quotes(p: Doc) -> Doc {
    hl_symbol(char('"')).beside(p).beside(hl_symbol(char('"')))
}

macro_rules! symbol_doc {
    ($($name:ident => $c:expr, $doc:expr;)*) => {$(
        #[doc = $doc]
        pub fn $name() -> Doc {
            hl_symbol(char($c))
        }
    )*};
}

symbol_doc! {
    semi   => ';', "A `;` character, highlighted as a symbol.";
    comma  => ',', "A `,` character, highlighted as a symbol.";
    colon  => ':', "A `:` character, highlighted as a symbol.";
    dot    => '.', "A `.` character, highlighted as a symbol.";
    pipe   => '|', "A `|` character, highlighted as a symbol.";
    equals => '=', "An `=` character, highlighted as a symbol.";
    lparen => '(', "A `(` character, highlighted as a symbol.";
    rparen => ')', "A `)` character, highlighted as a symbol.";
    lbrack => '[', "A `[` character, highlighted as a symbol.";
    rbrack => ']', "A `]` character, highlighted as a symbol.";
    lbrace => '{', "A `{` character, highlighted as a symbol.";
    rbrace => '}', "A `}` character, highlighted as a symbol.";
}

/// A space character.  `space`; unlike the delimiters it carries no aspect.
pub fn space<A>() -> Doc<A> {
    char(' ')
}

/* -------------------------------------------------------------------------- */
/* Show for Double                                                            */
/* -------------------------------------------------------------------------- */

// `Agda.Utils.Float.toStringWithoutDotZero` and GHC's `show :: Double ->
// String` now live where upstream has them, in `agda_utils::float`.  The copy
// that stood here took its digits from Rust's `{:e}`, the closest shortest
// digit string with *inclusive* rounding boundaries; GHC's `floatToDigits`
// has exclusive ones, so the two disagree on a boundary-exact value (`show
// 1e23` is `9.999999999999999e22`).  Re-exported so callers keep their path.
pub use agda_utils::float::{show_double, to_string_without_dot_zero};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{Interval as Iv, Position as Pn, Range as Rg, SrcFile};

    /// Shorthand for the annotated documents Agda actually uses.
    fn t(s: &str) -> Doc {
        text(s)
    }

    fn ts(ss: &[&str]) -> Vec<Doc> {
        ss.iter().map(|s| t(s)).collect()
    }

    /// Nested applications, laid out as Agda lays out terms (`sep [f, nest 2
    /// arg]` with parenthesised arguments), deep enough that every `sep`
    /// has to break.  Strictly evaluated, every `Union` rewrote both of its
    /// branches and `best` laid out the whole of a left branch before
    /// looking at its first line, which doubled the work per level: a
    /// `suc (n + m * ...)` term from an `UnequalTerms` error (`4 != 48` on
    /// unary factorials) took more than 8 GB.  Suspended branches (upstream's
    /// thunks) make it linear.
    #[test]
    fn deeply_nested_seps_lay_out_in_linear_time() {
        let mut d = t("zero");
        for i in 0..60 {
            let op = if i % 2 == 0 { "suc" } else { "f" };
            d = sep([t(op), nest(2, parens(sep([d.clone(), t("+"), t("x")])))]);
        }
        let start = std::time::Instant::now();
        let s = render(&d);
        assert!(s.lines().count() > 60, "the layout breaks lines");
        assert!(start.elapsed() < std::time::Duration::from_secs(5), "{:?}", start.elapsed());
    }

    /// A balanced tree of infix applications (`l + r`, both sides
    /// parenthesised and nested), the shape of the factorial term above.
    #[test]
    fn a_tree_of_infix_seps_lays_out_quickly() {
        fn tree(n: u32) -> Doc {
            if n == 0 {
                return t("suc zero");
            }
            let l = tree(n - 1);
            let r = tree(n - 1);
            sep([parens(l), nest(2, hsep([t("+"), parens(r)]))])
        }
        // On the pipeline's stack size, as `ragda` runs it.
        let lines = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let d = tree(12);
                let start = std::time::Instant::now();
                let s = render(&d);
                assert!(start.elapsed() < std::time::Duration::from_secs(5), "{:?}", start.elapsed());
                s.lines().count()
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(lines > 100, "the layout breaks lines");
    }

    /* -- representation ---------------------------------------------------- */

    #[test]
    fn a_document_is_a_small_handle() {
        // `Empty`/`NoDoc` are constructor tags, everything else is one
        // refcounted node, so a `Doc` is a pointer plus a discriminant and
        // cloning never walks the tree.
        assert_eq!(std::mem::size_of::<Doc>(), 16);
        assert_eq!(std::mem::size_of::<Doc<()>>(), 16);
        // `text` is one node for the whole string, not one per character.
        let d: Doc = t("a rather long piece of text");
        match d.kind() {
            Kind::TextBeside(AnnotDetails::NoAnnot(TextDetails::Str(s), w), rest) => {
                assert_eq!(&**s, "a rather long piece of text");
                assert_eq!(*w, 27);
                assert!(rest.is_empty());
            }
            _ => panic!("text should be a single TextBeside node"),
        }
        // A single character does not allocate a string at all.
        let c: Doc = char('(');
        assert!(matches!(
            c.kind(),
            Kind::TextBeside(AnnotDetails::NoAnnot(TextDetails::Chr('('), 1), _)
        ));
    }

    #[test]
    fn text_width_counts_characters_not_bytes() {
        // Agda's messages are full of `→` and `₁`; Haskell's `length` counts
        // characters, so the widths that drive the layout must too.
        let d: Doc = t("→ Set₁");
        match d.kind() {
            Kind::TextBeside(s, _) => assert_eq!(s.size(), 6),
            _ => unreachable!(),
        }
        assert_eq!("→ Set₁".len(), 10, "…and it is 10 bytes");
    }

    /* -- the layout algorithm ---------------------------------------------- */

    #[test]
    fn dollar_dollar_overlaps_when_the_nesting_leaves_room() {
        // The documented behaviour of `$$`: `text "hi" $$ nest 5 (text "there")`
        // lays out as `hi   there`, because the last line of the left operand
        // stops before the first line of the right one begins.
        assert_eq!(render(&t("hi").above(nest(5, t("there")))), "hi   there");
        // `$+$` never overlaps.
        assert_eq!(
            render(&t("hi").above_no_overlap(nest(5, t("there")))),
            "hi\n     there"
        );
        // Exactly no room: the indentation equals the width of the left line.
        assert_eq!(render(&t("hi").above(nest(2, t("there")))), "hi\n  there");
        // Not enough room: no overlap either.
        assert_eq!(
            render(&t("hello").above(nest(2, t("there")))),
            "hello\n  there"
        );
    }

    #[test]
    fn nest_accumulates_and_distributes() {
        // `nest k (nest k' x) = nest (k+k') x`.
        assert_eq!(render(&nest(2, nest(3, t("x")))), "     x");
        // `nest k empty = empty`.
        assert!(nest(4, empty::<Aspects>()).is_empty());
        // Accumulation down a chain of `$$`s, each of which overlaps.
        let d = nest(
            2,
            t("a").above(nest(2, t("b").above(nest(2, t("c"))))),
        );
        assert_eq!(render(&d), "  a b c");
        // A negative nest can pull a line back out to the margin.
        assert_eq!(render(&t("aaaa").above(nest(-2, t("b")))), "aaaa\nb");
        // `x <> nest k y = x <> y` when `x` is non-empty: `<>` eats nests.
        assert_eq!(render(&t("abc").beside(nest(10, t("d")))), "abcd");
    }

    #[test]
    fn sep_is_hsep_when_it_fits_and_vcat_when_it_does_not() {
        assert_eq!(render(&sep(ts(&["alpha", "beta", "gamma"]))), "alpha beta gamma");
        let long = sep(ts(&[&"x".repeat(40), &"y".repeat(40), &"z".repeat(40)]));
        assert_eq!(
            render(&long),
            format!("{}\n{}\n{}", "x".repeat(40), "y".repeat(40), "z".repeat(40))
        );
    }

    #[test]
    fn sep_switches_at_the_ribbon_width_not_the_line_width() {
        // The default style is 100 columns with 1.5 ribbons per line, so the
        // ribbon — the part of a line that is not indentation — is
        // `round (100 / 1.5) = 67` columns.  `nicest1` measures against
        // `min lineLength ribbonLength`, so 67 is what decides the break, even
        // though there are 100 columns available.
        assert_eq!(Style::default().ribbon_length(), 67);
        let fits = sep(ts(&[&"a".repeat(30), &"b".repeat(36)]));
        assert_eq!(render(&fits).lines().count(), 1, "30 + 1 + 36 = 67");
        let does_not = sep(ts(&[&"a".repeat(30), &"b".repeat(37)]));
        assert_eq!(render(&does_not).lines().count(), 2, "68 > 67");
    }

    #[test]
    fn nesting_a_sep_shifts_where_it_breaks() {
        let d = nest(4, sep(ts(&[&"a".repeat(40), &"b".repeat(40)])));
        assert_eq!(
            render(&d),
            format!("    {}\n    {}", "a".repeat(40), "b".repeat(40))
        );
    }

    #[test]
    fn hang_is_sep_of_the_head_and_the_nested_body() {
        assert_eq!(render(&hang(t("foo"), 2, t("bar"))), "foo bar");
        assert_eq!(
            render(&hang(t("foo"), 2, t(&"b".repeat(80)))),
            format!("foo\n  {}", "b".repeat(80))
        );
        // A multi-line body always hangs, because `oneLiner` rejects it.
        let d = hang(t("case x of"), 2, vcat(ts(&["a -> 1", "b -> 2"])));
        assert_eq!(render(&d), "case x of\n  a -> 1\n  b -> 2");
        // `<?>` is `hang _ 2 _`.
        assert_eq!(render(&t("foo").hang_2(t("bar"))), "foo bar");
    }

    #[test]
    fn fsep_reflows_a_paragraph_at_the_ribbon_width() {
        let d = fsep(pwords(
            "the quick brown fox jumps over the lazy dog and keeps on running \
             past the end of the line to force a break",
        ));
        assert_eq!(
            render(&d),
            "the quick brown fox jumps over the lazy dog and keeps on running\n\
             past the end of the line to force a break"
        );
        // `fwords` is exactly this.
        assert_eq!(render(&d), render(&fwords(
            "the quick brown fox jumps over the lazy dog and keeps on running \
             past the end of the line to force a break"
        )));
    }

    #[test]
    fn fsep_fills_greedily_and_cannot_break_a_word() {
        // 60 + 1 + 6 = 67 fits exactly; the next word starts a new line.
        let d = fsep(vec![t(&"a".repeat(60)), t("bbbbbb"), t("c")]);
        assert_eq!(render(&d), format!("{} bbbbbb\nc", "a".repeat(60)));
        // A word wider than the whole line still goes out in one piece, on a
        // line of its own.
        let w = "w".repeat(120);
        let d = fsep(vec![t("short"), t(&w), t("tail")]);
        assert_eq!(render(&d), format!("short\n{w}\ntail"));
    }

    #[test]
    fn fcat_packs_without_separating_spaces() {
        let d = fcat(pwords(
            "aaaa bbbb cccc dddd eeee ffff gggg hhhh iiii jjjj kkkk llll \
             mmmm nnnn oooo pppp qqqq",
        ));
        assert_eq!(
            render(&d),
            "aaaabbbbccccddddeeeeffffgggghhhhiiiijjjjkkkkllllmmmmnnnnoooopppp\nqqqq"
        );
    }

    #[test]
    fn empty_is_absorbed_but_the_empty_string_is_a_line() {
        // `empty` disappears from list combinators and from the operators.
        assert_eq!(render(&vcat(vec![t("a"), empty(), t("b")])), "a\nb");
        assert_eq!(render(&hsep(vec![t("a"), empty(), t("b"), empty()])), "a b");
        assert_eq!(render(&empty::<Aspects>().beside(t("cd"))), "cd");
        assert_eq!(render(&t("ab").beside_sp(empty())), "ab");
        // `text ""` is one line high and zero wide, so it *does* show up.
        assert_eq!(render(&vcat(vec![t("a"), t(""), t("b")])), "a\n\nb");
        assert_eq!(render(&vsep(vec![t("a"), t("b")])), "a\n\nb");
    }

    #[test]
    fn the_doc_calculus_laws() {
        // <m1> (text s <> x) $$ y
        assert_eq!(render(&t("abc").beside(t("de")).above(t("xyz"))), "abcde\nxyz");
        // <m2> (x $$ y) <> z = x $$ (y <> z), for non-empty y.
        assert_eq!(render(&t("a").above(t("b")).beside(t("c"))), "a\nbc");
        // <t1> text s <> text t = text (s ++ t)
        assert_eq!(render(&t("ab").beside(t("cd"))), render(&t("abcd")));
        // <n1> nest 0 x = x
        assert_eq!(render(&nest(0, t("x"))), "x");
    }

    #[test]
    fn a_union_survives_being_combined_with_more_material() {
        // The choice `sep` makes is still open when the result is put beside or
        // above something else; the vertical branch wins here either way.
        let s = sep(ts(&[&"a".repeat(40), &"b".repeat(40)]));
        assert_eq!(
            render(&s.clone().beside(t("!"))),
            format!("{}\n{}!", "a".repeat(40), "b".repeat(40))
        );
        assert_eq!(
            render(&s.above(t("tail"))),
            format!("{}\n{}\ntail", "a".repeat(40), "b".repeat(40))
        );
    }

    #[test]
    fn punctuate_puts_the_separator_after_all_but_the_last() {
        assert_eq!(
            render(&fsep(punctuate(t(","), ts(&["one", "two", "three", "four", "five"])))),
            "one, two, three, four, five"
        );
        assert_eq!(
            render(&vcat(punctuate(t(";"), ts(&["one", "two", "three"])))),
            "one;\ntwo;\nthree"
        );
        assert_eq!(render(&fsep(punctuate(t(","), ts(&["only"])))), "only");
        assert!(punctuate(t(","), Vec::<Doc>::new()).is_empty());
    }

    #[test]
    fn the_other_rendering_modes() {
        let d = t("one").above(nest(5, t("two"))).beside(t("!"));
        assert_eq!(render(&d), "one  two!");
        // OneLineMode turns newlines into spaces and ignores the width.
        let wide = sep(ts(&[&"a".repeat(40), &"b".repeat(40)]));
        assert_eq!(
            render_style(Style::one_line(), &wide),
            format!("{} {}", "a".repeat(40), "b".repeat(40))
        );
        // LeftMode keeps explicit newlines but drops indentation.
        let left = Style {
            mode: Mode::LeftMode,
            ..Style::default()
        };
        assert_eq!(render_style(left, &nest(8, vcat(ts(&["a", "b"])))), "a\nb");
    }

    /* -- annotations -------------------------------------------------------- */

    #[test]
    fn annotations_are_zero_width_and_do_not_move_the_breaks() {
        let plain = fsep(vec![t(&"a".repeat(60)), t("bbbbbb"), t("c")]);
        let fancy = fsep(vec![
            hl_string(t(&"a".repeat(60))),
            hl_keyword(t("bbbbbb")),
            t("c"),
        ]);
        assert_eq!(render(&plain), render(&fancy));
    }

    #[test]
    fn a_null_aspects_does_not_produce_an_annotation_node() {
        let d = annotate(Aspects::empty(), t("x"));
        let (_, spans) = render_spans(&d);
        assert!(spans.is_empty(), "null Aspects are skipped");
        let d = annotate_aspect(Aspect::Keyword, t("x"));
        let (_, spans) = render_spans(&d);
        assert_eq!(spans.len(), 1);
    }

    #[test]
    fn render_decorated_brackets_each_annotated_region() {
        let d: Doc<()> = text::<()>("a")
            .beside(text::<()>("b").annotate_with(Rc::new(())))
            .beside(text::<()>("c"))
            .annotate_with(Rc::new(()));
        assert_eq!(
            render_decorated(&d, |_| "<".to_string(), |_| ">".to_string()),
            "<a<b>c>"
        );
    }

    #[test]
    fn render_spans_reports_offsets_ordered_by_where_regions_open() {
        let d: Doc<()> = text::<()>("a")
            .beside(text::<()>("b").annotate_with(Rc::new(())))
            .annotate_with(Rc::new(()));
        let (s, spans) = render_spans(&d);
        assert_eq!(s, "ab");
        let got: Vec<(i32, i32)> = spans.iter().map(|x| (x.start, x.length)).collect();
        assert_eq!(got, vec![(0, 2), (1, 1)]);
    }

    /* -- golden files ------------------------------------------------------- */

    /// `hsep [ <range> <> ":", "error:", brackets (text <code>) ]`, the header
    /// `Agda.TypeChecking.Errors.prettyTCM` puts on every type error.
    fn err_header(loc: &str, code: &str) -> Doc {
        hsep(vec![
            t(loc).beside(t(":")),
            t("error:"),
            brackets(t(code)),
        ])
    }

    const WITH_ABSTRACTION_URL: &str = "https://agda.readthedocs.io/en/v2.9.0/\
         language/with-abstraction.html#ill-typed-with-abstractions";

    /// The `UnequalTerms` error inside a `CheckWithFunctionType` call, which is
    /// what a good handful of `test/Fail/*.err` files are.
    ///
    /// * `Agda.TypeChecking.Conversion.Errors` builds the `vcat`;
    /// * `Agda.TypeChecking.Pretty.Call` builds the `fsep`;
    /// * `Agda.TypeChecking.Errors` puts them under the header with `vcat`.
    fn with_function_type_error(
        loc: &str,
        lhs: &str,
        rhs: &str,
        ty: &str,
        fn_ty: &str,
    ) -> Doc {
        vcat(vec![
            err_header(loc, "UnequalTerms"),
            vcat(vec![
                t("The terms"),
                nest(2, t(lhs)),
                t("and"),
                nest(2, t(rhs)),
                t("are not equal at type ").beside(t(ty)),
                empty(),
            ]),
            fsep(
                pwords("when checking that the type")
                    .into_iter()
                    .chain([t(fn_ty)])
                    .chain(pwords("of the generated with function is well-formed"))
                    .chain([parens(url(WITH_ABSTRACTION_URL))])
                    .collect::<Vec<_>>(),
            ),
        ])
    }

    #[test]
    fn golden_issue206_err() {
        // agda/test/Fail/Issue206.err, byte for byte.
        let d = with_function_type_error(
            "Issue206.agda:12.1-19",
            "w",
            "i",
            "I",
            "(w : I) (p : P w) (q : Q p) → Set₁",
        );
        assert_eq!(
            render(&d),
            "Issue206.agda:12.1-19: error: [UnequalTerms]\n\
             The terms\n\
             \x20 w\n\
             and\n\
             \x20 i\n\
             are not equal at type I\n\
             when checking that the type (w : I) (p : P w) (q : Q p) → Set₁ of\n\
             the generated with function is well-formed\n\
             (https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#ill-typed-with-abstractions)"
        );
    }

    #[test]
    fn golden_magicwith_err() {
        // agda/test/Fail/MagicWith.err.  Here the type is too long to sit on
        // the first line at all, so `fsep` breaks before it.
        let d = with_function_type_error(
            "MagicWith.agda:35.1-36.16",
            "fst p",
            "w",
            "Nat",
            "(p : Nat × IsZero) (w : Nat) → F w (snd p)",
        );
        assert_eq!(
            render(&d),
            "MagicWith.agda:35.1-36.16: error: [UnequalTerms]\n\
             The terms\n\
             \x20 fst p\n\
             and\n\
             \x20 w\n\
             are not equal at type Nat\n\
             when checking that the type\n\
             (p : Nat × IsZero) (w : Nat) → F w (snd p) of the generated with\n\
             function is well-formed\n\
             (https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#ill-typed-with-abstractions)"
        );
    }

    #[test]
    fn golden_issue530_err() {
        // agda/test/Fail/Issue530.err.
        let d = with_function_type_error(
            "Issue530.agda:20.1-10",
            "k a",
            "w",
            "Unit",
            "(w : Unit) → F w p",
        );
        assert_eq!(
            render(&d),
            "Issue530.agda:20.1-10: error: [UnequalTerms]\n\
             The terms\n\
             \x20 k a\n\
             and\n\
             \x20 w\n\
             are not equal at type Unit\n\
             when checking that the type (w : Unit) → F w p of the generated\n\
             with function is well-formed\n\
             (https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#ill-typed-with-abstractions)"
        );
    }

    #[test]
    fn golden_issue2771_err() {
        // agda/test/Fail/Issue2771.err.
        let d = with_function_type_error(
            "Issue2771.agda:15.1-19",
            "¬ho-shr-morph ind",
            "w",
            "IndexL",
            "(ind : IndexL) → ⊤ → (w : IndexL) → ¬ord-morph w (pres-¬ord ind)",
        );
        assert_eq!(
            render(&d),
            "Issue2771.agda:15.1-19: error: [UnequalTerms]\n\
             The terms\n\
             \x20 ¬ho-shr-morph ind\n\
             and\n\
             \x20 w\n\
             are not equal at type IndexL\n\
             when checking that the type\n\
             (ind : IndexL) → ⊤ → (w : IndexL) → ¬ord-morph w (pres-¬ord ind) of\n\
             the generated with function is well-formed\n\
             (https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#ill-typed-with-abstractions)"
        );
    }

    #[test]
    fn golden_ambiguous_parse_err() {
        // The first five lines of agda/test/Fail/AmbiguousParseForApplication.err.
        // (The rest of that file is a table laid out by `Text.PrettyPrint.Boxes`,
        // which is a different printer.)  This is `fsep ... $$ nest 2 (vcat ...)`
        // from `Agda.TypeChecking.Errors.AmbiguousParseForApplication`.
        let alternatives = ["if x then (if x then x else x)", "if x then (if x then x) else x"];
        let d = vcat(vec![
            err_header(
                "AmbiguousParseForApplication.agda:12.9-37",
                "AmbiguousParseForApplication",
            ),
            fsep(
                pwords("Don't know how to parse")
                    .into_iter()
                    .chain([t("if x then if x then x else x").beside(t("."))])
                    .chain(pwords("Could mean any one of:"))
                    .collect::<Vec<_>>(),
            )
            .above(nest(2, vcat(ts(&alternatives)))),
        ]);
        assert_eq!(
            render(&d),
            "AmbiguousParseForApplication.agda:12.9-37: error: [AmbiguousParseForApplication]\n\
             Don't know how to parse if x then if x then x else x. Could mean\n\
             any one of:\n\
             \x20 if x then (if x then x else x)\n\
             \x20 if x then (if x then x) else x"
        );
    }

    /* -- the Agda layer ----------------------------------------------------- */

    #[test]
    fn delimiters_wrap_and_are_highlighted_as_symbols() {
        assert_eq!(render(&parens(t("x"))), "(x)");
        assert_eq!(render(&brackets(t("x"))), "[x]");
        assert_eq!(render(&braces(t("x"))), "{x}");
        assert_eq!(render(&quotes(t("x"))), "'x'");
        assert_eq!(render(&double_quotes(t("x"))), "\"x\"");
        assert_eq!(render(&mparens(true, t("x"))), "(x)");
        assert_eq!(render(&mparens(false, t("x"))), "x");
        assert!(parens_non_empty(empty()).is_empty());
        assert_eq!(render(&parens_non_empty(t("x"))), "(x)");
        assert!(text_non_empty("").is_empty());
        // Each delimiter carries the `Symbol` aspect.
        let (_, spans) = render_spans(&parens(t("x")));
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0].annotation.aspect, Some(Aspect::Symbol));
        assert_eq!((spans[0].start, spans[0].length), (0, 1));
        assert_eq!((spans[1].start, spans[1].length), (2, 1));
    }

    #[test]
    fn pretty_instances_for_primitives() {
        assert_eq!(pretty_show(&true), "true");
        assert_eq!(pretty_show(&42i32), "42");
        assert_eq!(pretty_show(&(-7i64)), "-7");
        assert_eq!(pretty_show(&"hi"), "hi");
        assert_eq!(pretty_show(&'c'), "c");
        assert_eq!(pretty_show(&()), "");
        assert_eq!(pretty_show(&(1i32, 2i32)), "(1, 2)");
        assert_eq!(pretty_show(&None::<i32>), "");
        assert_eq!(pretty_show(&Some(3i32)), "3");
        assert_eq!(pretty_show(&vec![1i32, 2, 3]), "[1, 2, 3]");
        // `prettyList` for `Char` is `text`, so a list of characters is a word.
        assert_eq!(pretty_show(&vec!['a', 'b', 'c']), "abc");
        assert_eq!(pretty_show(&t("already a doc")), "already a doc");
    }

    #[test]
    fn pretty_instances_for_containers() {
        let s: BTreeSet<i32> = [3, 1, 2].into_iter().collect();
        assert_eq!(pretty_show(&s), "{1, 2, 3}");
        let m: BTreeMap<i32, &str> = [(1, "one"), (2, "two")].into_iter().collect();
        assert_eq!(pretty_show(&m), "{1 -> one, 2 -> two}");
        assert_eq!(render(&pretty_list_(&[1i32, 2, 3])), "1, 2, 3");
    }

    #[test]
    fn pretty_instances_for_positions_and_ranges() {
        let f = SrcFile::NONE;
        let p = |pos, l, c| Pn::new(pos, l, c);
        assert_eq!(pretty_show(&p(1, 12, 1)), "12.1");
        // A single-line range prints only the end column, as in `12.1-19`.
        let r = Rg::interval(f, Iv::new(p(1, 12, 1), p(19, 12, 19)));
        assert_eq!(pretty_show(&r), "12.1-19");
        // A multi-line one prints both.
        let r = Rg::interval(f, Iv::new(p(1, 35, 1), p(90, 36, 16)));
        assert_eq!(pretty_show(&r), "35.1-36.16");
        // A point range collapses.
        let r = Rg::interval(f, Iv::new(p(5, 2, 3), p(5, 2, 3)));
        assert_eq!(pretty_show(&r), "2.3");
        // `noRange` prints as nothing.
        assert_eq!(pretty_show(&Rg::None), "");
    }

    #[test]
    fn align_lines_up_the_second_column() {
        let d = align(
            20,
            vec![
                ("short".to_string(), t("a")),
                ("much longer key".to_string(), t("b")),
            ],
        );
        assert_eq!(render(&d), "short           a\nmuch longer key b");
        // Keys at or beyond `max` do not widen the column.
        let d = align(
            8,
            vec![
                ("k".to_string(), t("a")),
                ("a very long key".to_string(), t("b")),
            ],
        );
        assert_eq!(render(&d), "k a\na very long key\n  b");
    }

    #[test]
    fn multi_line_text_preserves_the_line_structure() {
        assert_eq!(render(&multi_line_text("a\nb\nc")), "a\nb\nc");
        assert_eq!(render(&multi_line_text("a\n")), "a");
        assert!(multi_line_text("").is_empty());
        assert_eq!(render(&nest(2, multi_line_text("a\nb"))), "  a\n  b");
    }

    #[test]
    fn assorted_helpers() {
        assert_eq!(render(&hsep_with(t("|"), t("a"), t("b"))), "a | b");
        assert_eq!(render(&hsep_with(t("|"), t("a"), empty())), "a");
        assert_eq!(render(&hsep_with(t("|"), empty(), t("b"))), "b");
        assert_eq!(render(&plural_s(1, t("thing"))), "thing");
        assert_eq!(render(&plural_s(2, t("thing"))), "things");
        assert_eq!(sing_plural(1, "is", "are"), "is");
        assert_eq!(sing_plural(0, "is", "are"), "are");
        assert_eq!(
            render(&prefixed_things(t("with"), ts(&["p", "q", "r"]))),
            "with p | q | r"
        );
        assert!(prefixed_things(t("with"), vec![]).is_empty());
        assert_eq!(render(&pretty_assign(&1i32, &"x")), "1 -> x");
        assert_eq!(render(&pshow(&Some(1i32))), "Some(1)");
        assert_eq!(render(&github_issue(8161)), "https://github.com/agda/agda/issues/8161");
    }

    #[test]
    fn haskell_show_for_doubles() {
        assert_eq!(show_double(1.0), "1.0");
        assert_eq!(show_double(-1.5), "-1.5");
        assert_eq!(show_double(0.0), "0.0");
        assert_eq!(show_double(0.1), "0.1");
        assert_eq!(show_double(100.0), "100.0");
        assert_eq!(show_double(1.0e7), "1.0e7");
        assert_eq!(show_double(1.0e-2), "1.0e-2");
        assert_eq!(show_double(0.5), "0.5");
        assert_eq!(show_double(1234567.0), "1234567.0");
        assert_eq!(show_double(f64::INFINITY), "Infinity");
        assert!(show_double(f64::NAN) == "NaN");
        // `toStringWithoutDotZero` drops a trailing `.0`.
        assert_eq!(to_string_without_dot_zero(1.0), "1");
        assert_eq!(to_string_without_dot_zero(1.5), "1.5");
        assert_eq!(pretty_show(&2.0f64), "2");
    }

    #[test]
    fn style_defaults_are_agdas() {
        let s = Style::default();
        assert_eq!(s.mode, Mode::PageMode);
        assert_eq!(s.line_length, 100);
        assert_eq!(s.ribbons_per_line, 1.5);
        assert_eq!(s.ribbon_length(), 67);
        assert_eq!(Style::one_line().mode, Mode::OneLineMode);
        // Haskell's `round` breaks ties to even.
        assert_eq!(round_half_even(0.5), 0);
        assert_eq!(round_half_even(1.5), 2);
        assert_eq!(round_half_even(2.5), 2);
        assert_eq!(round_half_even(-0.5), 0);
    }
}

#[cfg(test)]
mod sharing_tests {
    //! Regression tests for the strictness problem described in the module
    //! documentation.  Without the memo tables these do not terminate.

    use super::*;

    fn many_words(n: usize) -> Vec<Doc> {
        (0..n).map(|i| text("w".repeat(1 + i % 11))).collect()
    }

    #[test]
    fn fsep_of_five_hundred_words_terminates() {
        let d = fsep(many_words(500));
        let out = render(&d);
        assert!(out.lines().count() > 40);
        assert!(out.lines().all(|l| l.chars().count() <= 100));
        // No word was lost or duplicated.
        assert_eq!(out.split_whitespace().count(), 500);
    }

    #[test]
    fn a_paragraph_can_be_put_above_and_beside_other_things() {
        // `above_nest`/`beside_r` walk the fill's union DAG.
        let p = fsep(many_words(200));
        assert_eq!(
            render(&p.clone().above(nest(2, text("tail")))).lines().count(),
            render(&p).lines().count() + 1
        );
        let beside = render(&p.clone().beside(text("!")));
        assert!(beside.ends_with('!'));
    }

    #[test]
    fn paragraphs_nest_inside_sep_and_fsep() {
        // `sep1` and `fill1` walk it too.
        let a = fsep(many_words(60));
        let b = fsep(many_words(60));
        assert!(!render(&sep(vec![a.clone(), b.clone(), text("z")])).is_empty());
        assert!(!render(&fsep(vec![a, b])).is_empty());
        assert!(!render(&hang(fsep(many_words(80)), 4, fsep(many_words(80)))).is_empty());
    }

    #[test]
    fn every_word_forcing_a_break_is_still_linear() {
        // The worst case for `best`: no two items ever share a line.
        let d = fsep((0..200).map(|_| text("x".repeat(80))).collect::<Vec<Doc>>());
        assert_eq!(render(&d).lines().count(), 200);
    }
}
