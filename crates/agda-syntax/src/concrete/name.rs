//! Mirrors `Agda.Syntax.Concrete.Name`.
//!
//! A concrete [`Name`] is what the user wrote: a non-empty, alternating list of
//! identifier parts and holes.  An ordinary name is one identifier part; a
//! mixfix operator is several, with a [`NamePart::Hole`] wherever an argument
//! goes, so that `_+_` is `[Hole, Id "+", Hole]` and `if_then_else_` is
//! `[Id "if", Hole, Id "then", Hole, Id "else", Hole]`.  The operator parser
//! (`Agda.Syntax.Concrete.Operators`) reads exactly these hole positions to
//! build its grammar, so the representation is load-bearing and is ported
//! literally.
//!
//! # Deviation from the Haskell original
//!
//! * `RawName` is `String` upstream; here an identifier part holds an
//!   [`agda_utils::Symbol`], so a [`NamePart`] is 8 bytes, `Copy`, and compares
//!   by integer.  To keep the *observable* order the same as upstream's
//!   `compare :: String -> String -> Ordering`, [`NamePart`]'s `Ord` compares
//!   the interned text rather than the symbol index — the interner assigns
//!   indices in first-seen order, which would otherwise make the order of a
//!   sorted scope depend on parse order.
//! * The record field `nameNameParts` becomes the variant field `parts` rather
//!   than the mechanical `name_parts`, so that it does not collide with the
//!   method [`Name::name_parts`], which ports the *function* `nameParts`.
//! * `Suffix` and its operations belong to `Agda.Utils.Suffix`
//!   (`agda_utils::suffix`), which has not been ported yet.  They live here for
//!   now — see the [`Suffix`] documentation — because the fresh-name machinery
//!   below is unusable without them.  `Integer` becomes `u64`, saturating: a
//!   name whose numeric suffix does not fit in 64 bits cannot arise from
//!   [`next_name`], which counts up from 1.
//! * The `Lens'` interfaces (`lensNameParts`, `nameSuffix`, `lensQNameName`,
//!   `lensInScope`) become getter/setter pairs; there is no lens vocabulary in
//!   the port.
//! * The classes `Underscore` and `Null` live in `Agda.Syntax.Common` and
//!   `Agda.Utils.Null`, which are being ported separately; their `Name` and
//!   `QName` instances appear here as the inherent methods
//!   [`Name::is_underscore`], [`Name::underscore`], [`Name::empty`] and
//!   [`Name::is_null`] (and likewise on [`QName`]), so that this module does not
//!   have to guess at a trait it does not own.  `IsNoName`, which *is* declared
//!   in this Haskell module, is a real trait here.

use crate::common::pretty::{hcat, text, Doc, Pretty};
use crate::common::NameId;
use crate::position::{fuse_range, HasRange, KillRange, Range, SetRange};
use crate::top_level_module_name::boot::ModuleNameHash;
use agda_utils::{intern, List1, Symbol};
use std::cmp::Ordering;
use std::sync::OnceLock;

/* -------------------------------------------------------------------------- */
/* Name parts                                                                 */
/* -------------------------------------------------------------------------- */

/// One piece of a (possibly mixfix) identifier.
///
/// Mixfix identifiers are composed of words and holes, e.g. `_+_`,
/// `if_then_else_` or `[_/_]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NamePart {
    /// The `_` part: an argument position.
    Hole,
    /// An identifier part.
    Id(Symbol),
}

impl NamePart {
    /// `isHole`.
    pub fn is_hole(self) -> bool {
        matches!(self, NamePart::Hole)
    }

    /// The identifier text, for an [`NamePart::Id`].
    pub fn id(self) -> Option<Symbol> {
        match self {
            NamePart::Hole => None,
            NamePart::Id(s) => Some(s),
        }
    }
}

/// `Hole < Id`, and identifier parts compare by their text, exactly as
/// upstream's `compare (Id s1) (Id s2) = compare s1 s2` on `String`s does.
impl Ord for NamePart {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (NamePart::Hole, NamePart::Hole) => Ordering::Equal,
            (NamePart::Hole, NamePart::Id(_)) => Ordering::Less,
            (NamePart::Id(_), NamePart::Hole) => Ordering::Greater,
            // Interned: the same symbol is the same text, so equal parts
            // (the usual outcome of a scope lookup) need not read the text.
            (NamePart::Id(a), NamePart::Id(b)) if a == b => Ordering::Equal,
            (NamePart::Id(a), NamePart::Id(b)) => a.as_str().cmp(b.as_str()),
        }
    }
}

impl PartialOrd for NamePart {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::fmt::Display for NamePart {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NamePart::Hole => f.write_str("_"),
            NamePart::Id(s) => f.write_str(s.as_str()),
        }
    }
}

/// The parts of a name: non-empty, as upstream's `List1 NamePart`.
///
/// # Deviation from the Haskell original
///
/// Shared, as a Haskell list is: cloning a concrete name (every scope-map
/// key, every `WhyInScope`, every abstract name's spelling) copies a pointer
/// rather than the list.  Compared, ordered, hashed and printed exactly as
/// the list.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NameParts(std::sync::Arc<List1<NamePart>>);

impl std::ops::Deref for NameParts {
    type Target = List1<NamePart>;
    #[inline]
    fn deref(&self) -> &List1<NamePart> {
        &self.0
    }
}

impl From<List1<NamePart>> for NameParts {
    fn from(l: List1<NamePart>) -> NameParts {
        NameParts(std::sync::Arc::new(l))
    }
}

impl std::fmt::Debug for NameParts {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&*self.0, f)
    }
}

impl NameParts {
    /// The list, owned.
    pub fn into_list1(self) -> List1<NamePart> {
        std::sync::Arc::unwrap_or_clone(self.0)
    }

    /// `List1::singleton`.
    pub fn singleton(p: NamePart) -> NameParts {
        List1::singleton(p).into()
    }
}

/// The interned `"_"`, cached so that the very common `NoName` paths do not
/// take the interner lock.
fn underscore_symbol() -> Symbol {
    static S: OnceLock<Symbol> = OnceLock::new();
    *S.get_or_init(|| intern("_"))
}

/// Parse a string into the parts of a concrete name.
///
/// Note: `string_name_parts("_") == [Id "_"] == Name::no_name(..).name_parts()`,
/// i.e. a lone underscore is an *identifier* part, not a hole; that is what
/// makes `_` parse as the anonymous name rather than as a nullary operator with
/// one argument.
///
/// ```text
/// ""              => [Id "_"]
/// "_"             => [Id "_"]
/// "x"             => [Id "x"]
/// "_+_"           => [Hole, Id "+", Hole]
/// "if_then_else_" => [Id "if", Hole, Id "then", Hole, Id "else", Hole]
/// "[_/_]"         => [Id "[", Hole, Id "/", Hole, Id "]"]
/// ```
pub fn string_name_parts(s: &str) -> NameParts {
    if s.is_empty() || s == "_" {
        return List1::singleton(NamePart::Id(underscore_symbol())).into();
    }
    // Upstream's `loop` emits a `Hole` for every `_` and an `Id` for every
    // maximal run of non-`_` characters.  Splitting on `_` gives exactly the
    // runs, with one separator (hence one hole) between consecutive ones; empty
    // runs (at the ends, or between two adjacent underscores) contribute no
    // `Id`, matching `break (== '_')` never returning an empty prefix there.
    let mut parts: Vec<NamePart> = Vec::new();
    for (i, seg) in s.split('_').enumerate() {
        if i > 0 {
            parts.push(NamePart::Hole);
        }
        if !seg.is_empty() {
            parts.push(NamePart::Id(intern(seg)));
        }
    }
    List1::from_vec(parts).expect("string_name_parts: non-empty input yields at least one part").into()
}

/* -------------------------------------------------------------------------- */
/* Names in scope                                                             */
/* -------------------------------------------------------------------------- */

/// Whether a name is in scope under the name it is printed with.
///
/// The scope checker marks names it has invented (see [`next_name`]) as
/// [`NameInScope::NotInScope`] so that the pretty printer knows they may need
/// disambiguation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NameInScope {
    InScope,
    NotInScope,
}

/// `LensInScope`, as a getter/setter pair.
pub trait LensInScope: Sized {
    /// `isInScope`.
    fn is_in_scope(&self) -> NameInScope;

    /// `mapInScope`.
    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(self, f: F) -> Self;

    /// `setInScope`.
    fn set_in_scope(self) -> Self {
        self.map_in_scope(|_| NameInScope::InScope)
    }

    /// `setNotInScope`.
    fn set_not_in_scope(self) -> Self {
        self.map_in_scope(|_| NameInScope::NotInScope)
    }
}

impl LensInScope for NameInScope {
    fn is_in_scope(&self) -> NameInScope {
        *self
    }
    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(self, f: F) -> Self {
        f(self)
    }
}

/* -------------------------------------------------------------------------- */
/* Names                                                                      */
/* -------------------------------------------------------------------------- */

/// A concrete name: a (mixfix) identifier, or the anonymous name `_`.
///
/// Equality and ordering ignore the range, so that the same name written in two
/// places is one key in a map.
#[derive(Clone, Debug)]
pub enum Name {
    /// A (mixfix) identifier.
    Name {
        range: Range,
        in_scope: NameInScope,
        /// `nameNameParts`; see the module deviation note for the field name.
        parts: NameParts,
    },
    /// `_`.
    NoName { range: Range, id: NameId },
}

/// `NameId 0 noModuleNameHash`, i.e. `empty` at type `NameId`.
///
/// This is the only place in the module that builds a [`NameId`], so that
/// reconciling with `crate::common`'s final shape is a one-line change.
fn empty_name_id() -> NameId {
    NameId(0, ModuleNameHash::NONE)
}

impl Name {
    /// `noName`: the anonymous name at a given range.
    pub fn no_name(range: Range) -> Name {
        Name::NoName {
            range,
            id: empty_name_id(),
        }
    }

    /// `noName_ = noName noRange`.
    pub fn no_name_() -> Name {
        Name::no_name(Range::None)
    }

    /// `underscore` at type `Name`.
    ///
    /// Upstream this is `NoName noRange __IMPOSSIBLE__`: the identifier is
    /// deliberately bottom, because `isUnderscore` is overridden and never
    /// looks at it.  We cannot store a bottom, so we store the empty
    /// [`NameId`], which makes this the same value as [`Name::empty`] — and any
    /// program that could tell the difference would have crashed upstream.
    pub fn underscore() -> Name {
        Name::no_name(Range::None)
    }

    /// `isUnderscore`.
    pub fn is_underscore(&self) -> bool {
        match self {
            Name::NoName { .. } => true,
            Name::Name { parts, .. } => match parts.as_slice() {
                [NamePart::Id(x)] => x.as_str() == "_",
                _ => false,
            },
        }
    }

    /// `empty` at type `Name`: `NoName empty empty`.
    pub fn empty() -> Name {
        Name::NoName {
            range: Range::None,
            id: empty_name_id(),
        }
    }

    /// `null` at type `Name`: an anonymous name with the empty identifier.
    pub fn is_null(&self) -> bool {
        match self {
            Name::NoName { id, .. } => *id == empty_name_id(),
            Name::Name { .. } => false,
        }
    }

    /// `nameParts`: the parts of a name, using `[Id "_"]` for `NoName` so that
    /// the result is never empty.
    pub fn name_parts(&self) -> NameParts {
        match self {
            Name::Name { parts, .. } => parts.clone(),
            Name::NoName { .. } => List1::singleton(NamePart::Id(underscore_symbol())).into(),
        }
    }

    /// `nameStringParts`: the identifier parts, holes dropped.
    pub fn string_parts(&self) -> Vec<Symbol> {
        self.name_parts().iter().filter_map(|p| p.id()).collect()
    }

    /// `lensNameParts`, as a mutable accessor.  Do not use on `NoName`.
    ///
    /// # Panics
    /// On `NoName`, where upstream has `__IMPOSSIBLE__`.
    pub fn parts_mut(&mut self) -> &mut List1<NamePart> {
        match self {
            Name::Name { parts, .. } => std::sync::Arc::make_mut(&mut parts.0),
            Name::NoName { .. } => unreachable!("lensNameParts: NoName has no name parts"),
        }
    }

    /// `nameToRawName`: the name as the user would write it.
    ///
    /// Upstream this is `prettyShow`, which is what [`std::fmt::Display`] is
    /// here, so the two agree by construction.
    pub fn to_raw_name(&self) -> String {
        self.to_string()
    }

    /// `isSimpleName`: is this an identifier with no holes?
    pub fn is_simple_name(&self) -> Option<Symbol> {
        match self {
            Name::Name { parts, .. } => match parts.as_slice() {
                [NamePart::Id(x)] => Some(*x),
                _ => None,
            },
            Name::NoName { .. } => None,
        }
    }

    /// `isOperator`: does the name have at least two parts?
    pub fn is_operator(&self) -> bool {
        match self {
            Name::Name { parts, .. } => parts.len() >= 2,
            Name::NoName { .. } => false,
        }
    }

    /// `isOpenMixfix`: is at least one extremity a hole, i.e. is the operator
    /// prefix, infix or postfix (as opposed to closed, like `[_]`)?
    ///
    /// Note that, as upstream, a one-part name is never open: the `x :| x' : xs`
    /// pattern requires at least two parts.
    pub fn is_open_mixfix(&self) -> bool {
        match self {
            Name::Name { parts, .. } if parts.len() >= 2 => {
                *parts.head() == NamePart::Hole || *parts.last() == NamePart::Hole
            }
            _ => false,
        }
    }

    /// The first and last part, using `Id "_"` for `NoName` as `nameParts`
    /// does.
    fn ends(&self) -> (NamePart, NamePart) {
        match self {
            Name::Name { parts, .. } => (*parts.head(), *parts.last()),
            Name::NoName { .. } => {
                let u = NamePart::Id(underscore_symbol());
                (u, u)
            }
        }
    }

    /// `isPrefix`: `if_then_else_`, `foo_`.
    pub fn is_prefix(&self) -> bool {
        let (h, l) = self.ends();
        !h.is_hole() && l.is_hole()
    }

    /// `isPostfix`: `_!`.
    pub fn is_postfix(&self) -> bool {
        let (h, l) = self.ends();
        h.is_hole() && !l.is_hole()
    }

    /// `isInfix`: `_+_`.
    pub fn is_infix(&self) -> bool {
        let (h, l) = self.ends();
        h.is_hole() && l.is_hole()
    }

    /// `isNonfix`: an ordinary name, or a closed mixfix name like `[_]`.
    pub fn is_nonfix(&self) -> bool {
        let (h, l) = self.ends();
        !h.is_hole() && !l.is_hole()
    }
}

/// `simpleName`: an ordinary `InScope` name.
pub fn simple_name(s: &str) -> Name {
    Name::Name {
        range: Range::None,
        in_scope: NameInScope::InScope,
        parts: List1::singleton(NamePart::Id(intern(s))).into(),
    }
}

/// `simpleBinaryOperator`: the in-scope infix name `_s_`.
pub fn simple_binary_operator(s: &str) -> Name {
    Name::Name {
        range: Range::None,
        in_scope: NameInScope::InScope,
        parts: List1::cons(
            NamePart::Hole,
            vec![NamePart::Id(intern(s)), NamePart::Hole],
        )
        .into(),
    }
}

/// `simpleHole`: the in-scope name consisting of a single hole.
pub fn simple_hole() -> Name {
    Name::Name {
        range: Range::None,
        in_scope: NameInScope::InScope,
        parts: List1::singleton(NamePart::Hole).into(),
    }
}

/// Equality ignores the range, so that the same name in two places is equal.
///
/// (Upstream comment: "when using names as keys in maps you really don't want
/// to have to get the range right to be able to do a lookup".)
impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Name::Name { parts: xs, .. }, Name::Name { parts: ys, .. }) => xs == ys,
            (Name::NoName { id: i, .. }, Name::NoName { id: j, .. }) => i == j,
            _ => false,
        }
    }
}

impl Eq for Name {}

/// `NoName < Name`, as the Haskell `Ord` instance spells out.
impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Name::Name { parts: xs, .. }, Name::Name { parts: ys, .. }) => {
                xs.as_slice().cmp(ys.as_slice())
            }
            (Name::NoName { id: i, .. }, Name::NoName { id: j, .. }) => i.cmp(j),
            (Name::NoName { .. }, Name::Name { .. }) => Ordering::Less,
            (Name::Name { .. }, Name::NoName { .. }) => Ordering::Greater,
        }
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Consistent with [`PartialEq`]: the range is not hashed.
impl std::hash::Hash for Name {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Name::Name { parts, .. } => {
                0u8.hash(state);
                parts.as_slice().hash(state);
            }
            Name::NoName { id, .. } => {
                1u8.hash(state);
                id.hash(state);
            }
        }
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Name::Name { parts, .. } => {
                for p in parts.iter() {
                    write!(f, "{p}")?;
                }
                Ok(())
            }
            Name::NoName { .. } => f.write_str("_"),
        }
    }
}

impl LensInScope for Name {
    fn is_in_scope(&self) -> NameInScope {
        match self {
            Name::Name { in_scope, .. } => *in_scope,
            // Upstream: `n@NoName{} -> n <$ f InScope`.
            Name::NoName { .. } => NameInScope::InScope,
        }
    }

    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(self, f: F) -> Self {
        match self {
            Name::Name {
                range,
                in_scope,
                parts,
            } => Name::Name {
                range,
                in_scope: f(in_scope),
                parts,
            },
            // The update is discarded for `NoName`, as upstream.
            n @ Name::NoName { .. } => n,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Qualified names                                                            */
/* -------------------------------------------------------------------------- */

/// A list of namespaces plus the name of the constant.
///
/// As upstream, namespaces are assumed generative and are compared by derived
/// equality on their [`Name`]s.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum QName {
    /// `A.rest`.
    Qual(Name, std::sync::Arc<QName>),
    /// `x`.
    QName(Name),
}

impl QName {
    /// `underscore` at type `QName`.
    pub fn underscore() -> QName {
        QName::QName(Name::underscore())
    }

    /// `isUnderscore`.
    pub fn is_underscore(&self) -> bool {
        match self {
            QName::QName(x) => x.is_underscore(),
            QName::Qual(..) => false,
        }
    }

    /// `empty` at type `QName`.
    pub fn empty() -> QName {
        QName::QName(Name::empty())
    }

    /// `null` at type `QName`.
    pub fn is_null(&self) -> bool {
        match self {
            QName::QName(x) => x.is_null(),
            QName::Qual(..) => false,
        }
    }

    /// `lensQNameName`: the unqualified part, in place.
    pub fn name_mut(&mut self) -> &mut Name {
        match self {
            QName::QName(n) => n,
            QName::Qual(_, rest) => std::sync::Arc::make_mut(rest).name_mut(),
        }
    }

    /// `qualify A.B x == A.B.x`.
    pub fn qualify(self, x: Name) -> QName {
        match self {
            QName::QName(m) => QName::Qual(m, std::sync::Arc::new(QName::QName(x))),
            QName::Qual(m, m2) => QName::Qual(m, std::sync::Arc::new(std::sync::Arc::unwrap_or_clone(m2).qualify(x))),
        }
    }

    /// `unqualify A.B.x == x`.  The range of the whole qualified name is
    /// preserved on the result, as upstream's `withRangeOf`.
    pub fn unqualify(&self) -> Name {
        fn go(q: &QName) -> Name {
            match q {
                QName::QName(x) => x.clone(),
                QName::Qual(_, x) => go(x),
            }
        }
        go(self).set_range(self.range())
    }

    /// `qnameParts A.B.x = [A, B, x]`.
    pub fn qname_parts(&self) -> List1<Name> {
        let mut out = Vec::new();
        let mut q = self;
        loop {
            match q {
                QName::Qual(x, rest) => {
                    out.push(x.clone());
                    q = rest;
                }
                QName::QName(x) => {
                    out.push(x.clone());
                    break;
                }
            }
        }
        List1::from_vec(out).expect("qname_parts: at least one part")
    }

    /// `isQualified`.
    pub fn is_qualified(&self) -> bool {
        matches!(self, QName::Qual(..))
    }

    /// `isUnqualified`.
    pub fn is_unqualified(&self) -> Option<&Name> {
        match self {
            QName::Qual(..) => None,
            QName::QName(n) => Some(n),
        }
    }
}

impl LensInScope for QName {
    fn is_in_scope(&self) -> NameInScope {
        match self {
            QName::Qual(x, _) => x.is_in_scope(),
            QName::QName(x) => x.is_in_scope(),
        }
    }

    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(self, f: F) -> Self {
        match self {
            QName::Qual(x, xs) => QName::Qual(x.map_in_scope(f), xs),
            QName::QName(x) => QName::QName(x.map_in_scope(f)),
        }
    }
}

/// Anonymous modules are not printed, so `_.x` renders as `x`.
impl std::fmt::Display for QName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            QName::Qual(m, x) => {
                if m.is_underscore() {
                    write!(f, "{x}")
                } else {
                    write!(f, "{m}.{x}")
                }
            }
            QName::QName(x) => write!(f, "{x}"),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Pretty                                                                     */
/* -------------------------------------------------------------------------- */

// The three `Pretty` instances of `Agda.Syntax.Concrete.Name`.  They agree
// with the `Display` instances above character for character — upstream's
// `prettyShow` *is* this crate's `Display` — but they are transcribed from the
// Haskell rather than defined as `text(self.to_string())`, so that a document
// built from a name is a document tree with the right shape (one `text` node
// per name part) instead of one flat string.

impl Pretty for NamePart {
    fn pretty(&self) -> Doc {
        match self {
            NamePart::Hole => text("_"),
            NamePart::Id(s) => text(s.as_str()),
        }
    }
}

impl Pretty for Name {
    fn pretty(&self) -> Doc {
        match self {
            Name::Name { parts, .. } => hcat(parts.iter().map(Pretty::pretty)),
            Name::NoName { .. } => text("_"),
        }
    }
}

/// Anonymous modules are not printed, so `_.x` renders as `x`.
impl Pretty for QName {
    fn pretty(&self) -> Doc {
        match self {
            QName::Qual(m, x) => {
                if m.is_underscore() {
                    x.pretty()
                } else {
                    m.pretty().beside(text(".")).beside(x.pretty())
                }
            }
            QName::QName(x) => x.pretty(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Number of holes                                                            */
/* -------------------------------------------------------------------------- */

/// `NumHoles`: the arity of a mixfix operator.
pub trait NumHoles {
    fn num_holes(&self) -> usize;
}

impl NumHoles for NameParts {
    fn num_holes(&self) -> usize {
        self.iter().filter(|p| p.is_hole()).count()
    }
}

impl NumHoles for Name {
    fn num_holes(&self) -> usize {
        match self {
            Name::NoName { .. } => 0,
            Name::Name { parts, .. } => parts.num_holes(),
        }
    }
}

impl NumHoles for QName {
    fn num_holes(&self) -> usize {
        match self {
            QName::QName(x) => x.num_holes(),
            QName::Qual(_, x) => x.num_holes(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The empty name                                                             */
/* -------------------------------------------------------------------------- */

/// `IsNoName`: is this the empty name `_`?
pub trait IsNoName {
    fn is_no_name(&self) -> bool;
}

impl IsNoName for str {
    fn is_no_name(&self) -> bool {
        self == "_"
    }
}

impl IsNoName for String {
    fn is_no_name(&self) -> bool {
        self.as_str().is_no_name()
    }
}

impl IsNoName for Symbol {
    fn is_no_name(&self) -> bool {
        self.as_str().is_no_name()
    }
}

impl IsNoName for Name {
    fn is_no_name(&self) -> bool {
        match self {
            Name::NoName { .. } => true,
            Name::Name { parts, .. } => match parts.as_slice() {
                [NamePart::Hole] => true,
                [NamePart::Id(x)] => x.is_no_name(),
                _ => false,
            },
        }
    }
}

impl IsNoName for QName {
    fn is_no_name(&self) -> bool {
        match self {
            QName::QName(x) => x.is_no_name(),
            // `M.A._` does not qualify as the empty name.
            QName::Qual(..) => false,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Suffixes (temporarily hosted here; see the module deviation note)          */
/* -------------------------------------------------------------------------- */

/// Is the character one of the subscripts `'₀'`-`'₉'`?
pub fn is_subscript_digit(c: char) -> bool {
    ('\u{2080}'..='\u{2089}').contains(&c)
}

/// Converts `'0'`-`'9'` to `'₀'`-`'₉'`.
///
/// # Panics
/// If the character is not an ASCII digit.
pub fn to_subscript_digit(d: char) -> char {
    assert!(d.is_ascii_digit(), "to_subscript_digit: {d:?}");
    char::from_u32('\u{2080}' as u32 + (d as u32 - '0' as u32)).expect("subscript digit")
}

/// Converts `'₀'`-`'₉'` to `'0'`-`'9'`.
///
/// # Panics
/// If the character is not a subscript digit.
pub fn from_subscript_digit(d: char) -> char {
    assert!(is_subscript_digit(d), "from_subscript_digit: {d:?}");
    char::from_u32('0' as u32 + (d as u32 - '\u{2080}' as u32)).expect("digit")
}

/// Classification of identifier variants.  `Agda.Utils.Suffix.Suffix`.
///
/// This belongs in `agda_utils::suffix`; it is defined here only until that
/// module is ported, because [`next_name`] and [`Name::suffix`] cannot be
/// written without it.  The `Integer` payload becomes a `u64`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Suffix {
    /// Identifier ends in that many primes.
    Prime(u64),
    /// Identifier ends in that number, in ordinary digits.
    Index(u64),
    /// Identifier ends in that number, in subscript digits.
    Subscript(u64),
}

impl Suffix {
    /// `nextSuffix`: increase the suffix by one.
    pub fn next(self) -> Suffix {
        match self {
            Suffix::Prime(i) => Suffix::Prime(i.saturating_add(1)),
            Suffix::Index(i) => Suffix::Index(i.saturating_add(1)),
            Suffix::Subscript(i) => Suffix::Subscript(i.saturating_add(1)),
        }
    }

    /// `renderSuffix`.
    pub fn render(self) -> String {
        match self {
            Suffix::Prime(n) => "'".repeat(usize::try_from(n).unwrap_or(usize::MAX)),
            Suffix::Index(i) => i.to_string(),
            Suffix::Subscript(i) => i.to_string().chars().map(to_subscript_digit).collect(),
        }
    }
}

/// Parse a decimal string, saturating instead of overflowing.
fn read_digits(digits: &str) -> u64 {
    digits.bytes().fold(0u64, |acc, b| {
        acc.saturating_mul(10).saturating_add(u64::from(b - b'0'))
    })
}

/// `suffixView`: split a raw name into a root and its suffix.
///
/// Primes take priority over ASCII digits, which take priority over subscript
/// digits, exactly as in the Haskell guard order.
pub fn suffix_view(s: &str) -> (&str, Option<Suffix>) {
    let root = s.trim_end_matches('\'');
    if root.len() < s.len() {
        let n = (s.len() - root.len()) as u64; // ASCII, so bytes = chars
        return (root, Some(Suffix::Prime(n)));
    }
    let root = s.trim_end_matches(|c: char| c.is_ascii_digit());
    if root.len() < s.len() {
        return (root, Some(Suffix::Index(read_digits(&s[root.len()..]))));
    }
    let root = s.trim_end_matches(is_subscript_digit);
    if root.len() < s.len() {
        let digits: String = s[root.len()..].chars().map(from_subscript_digit).collect();
        return (root, Some(Suffix::Subscript(read_digits(&digits))));
    }
    (s, None)
}

/// `addSuffix`.
pub fn add_suffix(root: &str, suffix: Suffix) -> String {
    let mut s = root.to_owned();
    s.push_str(&suffix.render());
    s
}

/* -------------------------------------------------------------------------- */
/* Generating fresh names                                                     */
/* -------------------------------------------------------------------------- */

/// Method by which to generate fresh unshadowed names.
///
/// (`Agda.Utils.Suffix` also supports the `Prime` style, but Agda only ever
/// *extends* an existing primed name; the initial suffix is chosen by this
/// flag, which tracks `--no-unicode`.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FreshNameMode {
    /// Append an integer Unicode subscript: `x`, `x₁`, `x₂`, …
    UnicodeSubscript,
    /// Append an integer ASCII counter: `x`, `x1`, `x2`, …
    AsciiCounter,
}

impl FreshNameMode {
    /// The suffix given to a name that does not have one yet.
    fn initial_suffix(self) -> Suffix {
        match self {
            FreshNameMode::UnicodeSubscript => Suffix::Subscript(1),
            FreshNameMode::AsciiCounter => Suffix::Index(1),
        }
    }
}

/// `nextRawName`: `"x"` becomes `"x₁"`, `"x₁"` becomes `"x₂"`, `"x'"` becomes
/// `"x''"`.
pub fn next_raw_name(mode: FreshNameMode, s: &str) -> String {
    let (root, suffix) = suffix_view(s);
    add_suffix(
        root,
        suffix.map_or_else(|| mode.initial_suffix(), Suffix::next),
    )
}

/// The index of the part that `lastIdPart` focuses on: the last identifier
/// part, which upstream requires to be either final or followed by exactly one
/// trailing hole.
///
/// # Panics
/// Where upstream has `__IMPOSSIBLE__`: a name whose parts end in a hole that
/// is not preceded by an identifier (`[Hole]`, `[Hole, Hole]`, …).
fn last_id_index(parts: &[NamePart]) -> usize {
    let mut i = 0;
    loop {
        match &parts[i..] {
            [NamePart::Id(_)] => return i,
            [NamePart::Id(_), NamePart::Hole] => return i,
            [_, _, ..] => i += 1,
            _ => unreachable!("lastIdPart: name has no final identifier part"),
        }
    }
}

impl Name {
    /// `over (lensNameParts . lastIdPart) f`: rewrite the last identifier part.
    ///
    /// # Panics
    /// On `NoName`, and where [`last_id_index`] does.
    pub fn map_last_id_part<F: FnOnce(&str) -> String>(mut self, f: F) -> Name {
        let parts = self.parts_mut();
        let i = last_id_index(parts.as_slice());
        match parts.iter_mut().nth(i) {
            Some(NamePart::Id(s)) => *s = intern(&f(s.as_str())),
            _ => unreachable!("last_id_index points at an Id part"),
        }
        self
    }

    /// `nameSuffix`, as a getter: the suffix of the last identifier part.
    ///
    /// The suffix of a `NoName` is always `None`.
    pub fn suffix(&self) -> Option<Suffix> {
        match self {
            Name::NoName { .. } => None,
            Name::Name { parts, .. } => {
                let i = last_id_index(parts.as_slice());
                match parts[i] {
                    NamePart::Id(s) => suffix_view(s.as_str()).1,
                    NamePart::Hole => unreachable!("last_id_index points at an Id part"),
                }
            }
        }
    }

    /// `setNameSuffix`: replace the suffix of the last identifier part.
    /// `None` strips the suffix.
    ///
    /// # Panics
    /// Setting a suffix on a `NoName`, where upstream has `__IMPOSSIBLE__`.
    /// Setting `None` on a `NoName` leaves it alone, as upstream.
    pub fn set_suffix(self, suffix: Option<Suffix>) -> Name {
        match self {
            Name::NoName { .. } => {
                assert!(
                    suffix.is_none(),
                    "setNameSuffix: cannot give a suffix to NoName"
                );
                self
            }
            Name::Name { .. } => self.map_last_id_part(|s| {
                let (root, _) = suffix_view(s);
                match suffix {
                    None => root.to_owned(),
                    Some(suf) => add_suffix(root, suf),
                }
            }),
        }
    }

    /// `nameSuffixView`: the suffix, and the name with the suffix removed.
    pub fn suffix_view(self) -> (Option<Suffix>, Name) {
        let suffix = self.suffix();
        (suffix, self.set_suffix(None))
    }

    /// `nameRoot`: the raw name with all suffixes removed.
    /// For instance, `nameRoot "x₁₂₃" = "x"`.
    pub fn root(&self) -> String {
        self.clone().suffix_view().1.to_raw_name()
    }

    /// `sameRoot`.
    pub fn same_root(&self, other: &Name) -> bool {
        self.root() == other.root()
    }
}

/// `nextName`: the next version of a concrete name, e.g. `nextName "x" = "x₁"`.
///
/// The result is marked [`NameInScope::NotInScope`], since a freshly invented
/// name is by construction not in scope yet.
///
/// # Panics
/// On `NoName`, where upstream has `__IMPOSSIBLE__`.
pub fn next_name(mode: FreshNameMode, x: Name) -> Name {
    match x {
        Name::NoName { .. } => unreachable!("nextName: NoName has no next name"),
        Name::Name { .. } => x
            .map_last_id_part(|s| next_raw_name(mode, s))
            .set_not_in_scope(),
    }
}

/// `firstNonTakenName`: the first version of the name that is not `taken`.
pub fn first_non_taken_name(
    mode: FreshNameMode,
    taken: impl Fn(&Name) -> bool,
    mut x: Name,
) -> Name {
    while taken(&x) {
        x = next_name(mode, x);
    }
    x
}

/* -------------------------------------------------------------------------- */
/* Range instances                                                            */
/* -------------------------------------------------------------------------- */

impl HasRange for Name {
    fn range(&self) -> Range {
        match self {
            Name::Name { range, .. } | Name::NoName { range, .. } => range.clone(),
        }
    }
}

impl HasRange for QName {
    fn range(&self) -> Range {
        match self {
            QName::QName(x) => x.range(),
            QName::Qual(n, x) => fuse_range(n, &**x),
        }
    }
}

impl SetRange for Name {
    fn set_range(self, r: Range) -> Name {
        match self {
            Name::Name {
                in_scope, parts, ..
            } => Name::Name {
                range: r,
                in_scope,
                parts,
            },
            Name::NoName { id, .. } => Name::NoName { range: r, id },
        }
    }
}

impl SetRange for QName {
    /// Note that, as upstream, this sets the range of *every* part.
    fn set_range(self, r: Range) -> QName {
        match self {
            QName::QName(x) => QName::QName(x.set_range(r)),
            QName::Qual(n, x) => QName::Qual(n.set_range(r.clone()), std::sync::Arc::new(std::sync::Arc::unwrap_or_clone(x).set_range(r))),
        }
    }
}

impl KillRange for Name {
    fn kill_range(self) -> Name {
        self.set_range(Range::None)
    }
}

impl KillRange for QName {
    fn kill_range(self) -> QName {
        match self {
            QName::QName(x) => QName::QName(x.kill_range()),
            QName::Qual(n, x) => QName::Qual(n.kill_range(), std::sync::Arc::new(std::sync::Arc::unwrap_or_clone(x).kill_range())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{Interval, Position, SrcFile};

    fn parts(s: &str) -> Vec<NamePart> {
        string_name_parts(s).into_list1().into_vec()
    }

    fn id(s: &str) -> NamePart {
        NamePart::Id(intern(s))
    }

    fn some_range() -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(4, 1, 4)),
        )
    }

    /* --- stringNameParts -------------------------------------------------- */

    #[test]
    fn string_name_parts_examples_from_the_comments() {
        assert_eq!(parts("_"), vec![id("_")]);
        assert_eq!(parts(""), vec![id("_")]);
        assert_eq!(parts("x"), vec![id("x")]);
        assert_eq!(parts("_+_"), vec![NamePart::Hole, id("+"), NamePart::Hole]);
        assert_eq!(
            parts("if_then_else_"),
            vec![
                id("if"),
                NamePart::Hole,
                id("then"),
                NamePart::Hole,
                id("else"),
                NamePart::Hole
            ]
        );
        assert_eq!(
            parts("[_/_]"),
            vec![id("["), NamePart::Hole, id("/"), NamePart::Hole, id("]")]
        );
    }

    #[test]
    fn string_name_parts_of_underscore_agrees_with_no_name() {
        // The comment in the Haskell source:
        //   stringNameParts "_" == [Id "_"] == nameParts NoName{}
        assert_eq!(
            string_name_parts("_").as_slice(),
            Name::no_name_().name_parts().as_slice()
        );
    }

    #[test]
    fn adjacent_underscores_give_adjacent_holes() {
        assert_eq!(
            parts("a__b"),
            vec![id("a"), NamePart::Hole, NamePart::Hole, id("b")]
        );
        assert_eq!(parts("__"), vec![NamePart::Hole, NamePart::Hole]);
    }

    #[test]
    fn round_tripping_a_raw_name_through_the_parts() {
        for s in ["x", "_+_", "if_then_else_", "[_/_]", "_!", "a__b"] {
            let n = Name::Name {
                range: Range::None,
                in_scope: NameInScope::InScope,
                parts: string_name_parts(s),
            };
            assert_eq!(n.to_raw_name(), s);
        }
    }

    /* --- classification --------------------------------------------------- */

    fn name(s: &str) -> Name {
        Name::Name {
            range: Range::None,
            in_scope: NameInScope::InScope,
            parts: string_name_parts(s),
        }
    }

    #[test]
    fn num_holes_is_the_operator_arity() {
        assert_eq!(name("x").num_holes(), 0);
        assert_eq!(name("_+_").num_holes(), 2);
        assert_eq!(name("if_then_else_").num_holes(), 3);
        assert_eq!(Name::no_name_().num_holes(), 0);
        let q = QName::QName(name("_+_")).qualify(name("if_then_else_"));
        // numHoles of a qualified name is that of its last component.
        assert_eq!(q.num_holes(), 3);
    }

    #[test]
    fn is_operator_needs_two_parts() {
        assert!(!name("x").is_operator());
        assert!(!Name::no_name_().is_operator());
        assert!(name("_+_").is_operator());
        assert!(name("x_").is_operator());
    }

    #[test]
    fn fixity_shape_predicates() {
        assert!(name("if_then_else_").is_prefix());
        assert!(name("_!").is_postfix());
        assert!(name("_+_").is_infix());
        assert!(name("[_/_]").is_nonfix());
        assert!(name("x").is_nonfix());
        // NoName behaves like the identifier "_".
        assert!(Name::no_name_().is_nonfix());
    }

    #[test]
    fn open_mixfix_needs_at_least_two_parts_and_a_hole_at_an_end() {
        assert!(name("_+_").is_open_mixfix());
        assert!(name("if_then_else_").is_open_mixfix());
        assert!(name("_!").is_open_mixfix());
        assert!(!name("[_/_]").is_open_mixfix());
        assert!(!name("x").is_open_mixfix());
        // A single hole is not "open": upstream's pattern needs two parts.
        assert!(!simple_hole().is_open_mixfix());
    }

    #[test]
    fn simple_constructors() {
        assert_eq!(simple_name("x").is_simple_name(), Some(intern("x")));
        assert_eq!(simple_binary_operator("<|>").to_raw_name(), "_<|>_");
        assert!(simple_binary_operator("<|>").is_infix());
        assert_eq!(simple_hole().to_raw_name(), "_");
        assert_eq!(simple_hole().is_simple_name(), None);
    }

    #[test]
    fn empty_and_underscore_and_no_name() {
        assert!(Name::no_name_().is_underscore());
        assert!(simple_name("_").is_underscore());
        assert!(!simple_name("x").is_underscore());
        assert!(Name::empty().is_null());
        assert!(!simple_name("x").is_null());
        // isNoName is weaker than isUnderscore: a lone hole counts too.
        assert!(simple_hole().is_no_name());
        assert!(!simple_hole().is_underscore());
        assert!(Name::no_name_().is_no_name());
        assert!(!name("_+_").is_no_name());
        assert!(!QName::QName(simple_name("x")).is_no_name());
        assert!(!QName::QName(Name::no_name_())
            .qualify(Name::no_name_())
            .is_no_name());
    }

    /* --- equality and order ----------------------------------------------- */

    #[test]
    fn equality_ignores_the_range() {
        let a = simple_name("x");
        let b = simple_name("x").set_range(some_range());
        assert_eq!(a, b);
        assert!(!b.range().is_none());
        assert_eq!(Name::no_name_(), Name::no_name(some_range()));
    }

    #[test]
    fn no_name_sorts_before_name() {
        assert!(Name::no_name_() < simple_name("a"));
        assert!(simple_name("a") > Name::no_name_());
        assert_ne!(Name::no_name_(), simple_name("_"));
    }

    #[test]
    fn name_parts_order_holes_first_then_text() {
        assert!(NamePart::Hole < id("a"));
        assert!(id("a") < id("b"));
        // Interning "zzz" before "aaa" must not make it sort first.
        let z = id("zzzz-order-test");
        let a = id("aaaa-order-test");
        assert!(a < z);
        assert!(name("_+_") < name("x"));
    }

    /* --- qualified names -------------------------------------------------- */

    #[test]
    fn qualify_unqualify_and_parts() {
        let q = QName::QName(simple_name("A"))
            .qualify(simple_name("B"))
            .qualify(simple_name("x"));
        assert_eq!(q.to_string(), "A.B.x");
        assert!(q.is_qualified());
        assert_eq!(q.is_unqualified(), None);
        assert_eq!(q.unqualify(), simple_name("x"));
        let ps: Vec<String> = q.qname_parts().iter().map(Name::to_raw_name).collect();
        assert_eq!(ps, vec!["A", "B", "x"]);
    }

    #[test]
    fn anonymous_modules_are_not_printed() {
        let q = QName::QName(Name::no_name_()).qualify(simple_name("x"));
        assert_eq!(q.to_string(), "x");
    }

    #[test]
    fn unqualify_keeps_the_range_of_the_whole_name() {
        let q = QName::Qual(
            simple_name("A").set_range(some_range()),
            std::sync::Arc::new(QName::QName(simple_name("x"))),
        );
        assert_eq!(q.unqualify().range(), q.range());
        assert!(!q.unqualify().range().is_none());
    }

    #[test]
    fn qual_sorts_before_qname() {
        let qual = QName::QName(simple_name("A")).qualify(simple_name("x"));
        let plain = QName::QName(simple_name("x"));
        assert!(qual < plain);
    }

    /* --- in scope --------------------------------------------------------- */

    #[test]
    fn in_scope_flag_round_trips() {
        let n = simple_name("x");
        assert_eq!(n.is_in_scope(), NameInScope::InScope);
        let n = n.set_not_in_scope();
        assert_eq!(n.is_in_scope(), NameInScope::NotInScope);
        assert_eq!(n.set_in_scope().is_in_scope(), NameInScope::InScope);
        // NoName reports InScope and ignores updates.
        let u = Name::no_name_();
        assert_eq!(u.is_in_scope(), NameInScope::InScope);
        assert_eq!(u.set_not_in_scope().is_in_scope(), NameInScope::InScope);
        // On a QName the flag lives on the head.
        let q = QName::QName(simple_name("A")).qualify(simple_name("x"));
        assert_eq!(q.set_not_in_scope().is_in_scope(), NameInScope::NotInScope);
    }

    /* --- suffixes and fresh names ----------------------------------------- */

    #[test]
    fn suffix_view_classifies_the_three_styles() {
        assert_eq!(suffix_view("x"), ("x", None));
        assert_eq!(suffix_view("x'''"), ("x", Some(Suffix::Prime(3))));
        assert_eq!(suffix_view("x123"), ("x", Some(Suffix::Index(123))));
        assert_eq!(suffix_view("x₁₂₃"), ("x", Some(Suffix::Subscript(123))));
        // Primes win over digits.
        assert_eq!(suffix_view("x1'"), ("x1", Some(Suffix::Prime(1))));
        // A name that is all suffix has an empty root.
        assert_eq!(suffix_view("123"), ("", Some(Suffix::Index(123))));
        // Leading zeros are read as a number, and rendered without them.
        assert_eq!(suffix_view("x007"), ("x", Some(Suffix::Index(7))));
    }

    #[test]
    fn rendering_a_suffix_inverts_reading_it() {
        for s in ["x'", "x''", "x1", "x42", "x₁", "x₄₂"] {
            let (root, suf) = suffix_view(s);
            assert_eq!(add_suffix(root, suf.unwrap()), s);
        }
    }

    #[test]
    fn next_raw_name_counts_up_in_the_chosen_style() {
        use FreshNameMode::*;
        assert_eq!(next_raw_name(UnicodeSubscript, "x"), "x₁");
        assert_eq!(next_raw_name(UnicodeSubscript, "x₁"), "x₂");
        assert_eq!(next_raw_name(UnicodeSubscript, "x₉"), "x₁₀");
        assert_eq!(next_raw_name(AsciiCounter, "x"), "x1");
        assert_eq!(next_raw_name(AsciiCounter, "x1"), "x2");
        assert_eq!(next_raw_name(AsciiCounter, "x9"), "x10");
        // An existing suffix keeps its own style, whatever the mode.
        assert_eq!(next_raw_name(AsciiCounter, "x₁"), "x₂");
        assert_eq!(next_raw_name(UnicodeSubscript, "x1"), "x2");
        assert_eq!(next_raw_name(UnicodeSubscript, "x'"), "x''");
    }

    #[test]
    fn next_name_marks_the_name_not_in_scope() {
        let x = simple_name("x");
        let y = next_name(FreshNameMode::UnicodeSubscript, x);
        assert_eq!(y.to_raw_name(), "x₁");
        assert_eq!(y.is_in_scope(), NameInScope::NotInScope);
        let z = next_name(FreshNameMode::UnicodeSubscript, y);
        assert_eq!(z.to_raw_name(), "x₂");
    }

    #[test]
    fn next_name_rewrites_the_last_identifier_part() {
        // The last Id, whether or not a single trailing hole follows it.
        assert_eq!(
            next_name(FreshNameMode::AsciiCounter, name("_+_")).to_raw_name(),
            "_+1_"
        );
        assert_eq!(
            next_name(FreshNameMode::AsciiCounter, name("if_then_else_")).to_raw_name(),
            "if_then_else1_"
        );
        assert_eq!(
            next_name(FreshNameMode::AsciiCounter, name("_!")).to_raw_name(),
            "_!1"
        );
        assert_eq!(
            next_name(FreshNameMode::AsciiCounter, name("[_/_]")).to_raw_name(),
            "[_/_]1"
        );
    }

    #[test]
    fn first_non_taken_name_skips_taken_names() {
        let taken = |n: &Name| ["x", "x₁", "x₂"].contains(&n.to_raw_name().as_str());
        let got = first_non_taken_name(FreshNameMode::UnicodeSubscript, taken, simple_name("x"));
        assert_eq!(got.to_raw_name(), "x₃");
        // A name that is already free is returned unchanged, still in scope.
        let got = first_non_taken_name(FreshNameMode::UnicodeSubscript, taken, simple_name("y"));
        assert_eq!(got.to_raw_name(), "y");
        assert_eq!(got.is_in_scope(), NameInScope::InScope);
    }

    #[test]
    fn name_suffix_view_and_root() {
        let x = simple_name("x₁₂₃");
        assert_eq!(x.suffix(), Some(Suffix::Subscript(123)));
        assert_eq!(x.root(), "x");
        let (suf, stripped) = x.clone().suffix_view();
        assert_eq!(suf, Some(Suffix::Subscript(123)));
        assert_eq!(stripped.to_raw_name(), "x");
        assert!(x.same_root(&simple_name("x₄")));
        assert!(!x.same_root(&simple_name("y₄")));
        // Setting a suffix replaces the old one.
        assert_eq!(
            simple_name("x₁")
                .set_suffix(Some(Suffix::Index(9)))
                .to_raw_name(),
            "x9"
        );
        // NoName has no suffix, and stripping it is a no-op.
        assert_eq!(Name::no_name_().suffix(), None);
        assert_eq!(Name::no_name_().set_suffix(None), Name::no_name_());
    }

    #[test]
    fn suffix_of_an_operator_is_that_of_its_last_identifier_part() {
        let n = name("_+₁_");
        assert_eq!(n.suffix(), Some(Suffix::Subscript(1)));
        assert_eq!(n.root(), "_+_");
    }

    #[test]
    #[should_panic]
    fn next_name_of_no_name_is_impossible() {
        let _ = next_name(FreshNameMode::AsciiCounter, Name::no_name_());
    }

    #[test]
    #[should_panic]
    fn a_name_ending_in_two_holes_has_no_last_id_part() {
        // Upstream's `lastIdPart` reaches `Hole :| []` and hits __IMPOSSIBLE__.
        let _ = name("x__").suffix();
    }

    /* --- ranges ----------------------------------------------------------- */

    #[test]
    fn qname_range_is_the_fusion_of_its_parts() {
        let a = simple_name("A").set_range(Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(2, 1, 2)),
        ));
        let x = simple_name("x").set_range(Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(3, 1, 3), Position::new(4, 1, 4)),
        ));
        let q = QName::Qual(a, std::sync::Arc::new(QName::QName(x)));
        assert_eq!(
            q.range().to_interval(),
            Some(Interval::new(
                Position::new(1, 1, 1),
                Position::new(4, 1, 4)
            ))
        );
    }

    #[test]
    fn kill_range_keeps_everything_else() {
        let n = Name::Name {
            range: some_range(),
            in_scope: NameInScope::NotInScope,
            parts: string_name_parts("_+_"),
        };
        let k = n.clone().kill_range();
        assert!(k.range().is_none());
        assert_eq!(k, n);
        assert_eq!(k.is_in_scope(), NameInScope::NotInScope);
        let q = QName::Qual(
            simple_name("A").set_range(some_range()),
            std::sync::Arc::new(QName::QName(simple_name("x").set_range(some_range()))),
        );
        assert!(q.kill_range().range().is_none());
    }
}
