//! Mirrors `Agda.Syntax.Notation`.
//!
//! As a concrete name, a notation is a non-empty list of alternating identifier
//! parts and holes.  In contrast to concrete names, holes can be binders.
//!
//! Example:
//!
//! ```text
//!    syntax fmap (λ x → e) xs = for x ∈ xs return e
//! ```
//!
//! The declared notation for `fmap` is `for_∈_return_` where the first hole is
//! a binder.
//!
//! # Deviation from the Haskell original
//!
//! * The types [`Notation`], [`NotationPart`] and [`BoundVariablePosition`] are
//!   defined here rather than in `Agda.Syntax.Common`.  Upstream they sit in
//!   `Common` only because `Fixity'` needs `Notation` and a Haskell import
//!   cycle would otherwise result; Rust has no such restriction.  See the
//!   module docs of [`crate::fixity`].
//! * `NotationPart` was called `GenPart` before Agda 2.6.2 (and the accessor
//!   `stringParts` still reflects the old vocabulary).  Only the current name
//!   exists here.
//! * [`NewNotation`] and [`NotationSection`] take the type of the abstract
//!   names they group as a parameter, defaulting to
//!   [`crate::abstract_syntax::name::Name`], which is what upstream fixes it to.
//!   The default means downstream code and this module's own signatures read as
//!   upstream does, while the grouping and merging logic — which never looks
//!   inside a name — can be tested without building abstract names.
//! * Where upstream stores a `Set1 A.Name`, this stores a sorted,
//!   duplicate-free [`List1`]: `agda_utils` has no non-empty set type, and the
//!   elements are few (the names sharing one notation).
//! * `Int` hole and variable positions become `usize`: they are positions in a
//!   list, counting from zero, and are used to index one.
//!
//! # Invariants
//!
//! [`mk_notation`] is the only way to build a [`Notation`] from a `syntax`
//! declaration, and it rejects every malformed one:
//!
//! * the notation is not empty;
//! * argument names are used at most once (wildcards excepted);
//! * every hole of the name is filled exactly once, and no others;
//! * every bound variable of every lambda hole is used exactly once;
//! * no two holes are adjacent;
//! * the notation is not a single hole (Agda issue #3285: this crashes the
//!   operator parser).

use crate::common::{default_named_arg, named_arg, set_named_arg, NamedArg, Ranged};
use crate::concrete::name::{simple_name, Name, NamePart, QName};
use crate::fixity::{Associativity, Fixity, FixityLevel, LensFixity};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::{intern, List1, Symbol};
use std::cmp::Ordering;
use std::collections::BTreeSet;

/// `RString`: a raw name with the range it was written at.
///
/// Upstream this alias lives in `Agda.Syntax.Common`; identifiers are interned
/// [`Symbol`]s here rather than `String`s.
pub type RString = Ranged<Symbol>;

/* -------------------------------------------------------------------------- */
/* Notation parts                                                             */
/* -------------------------------------------------------------------------- */

/// Positions of variables in syntax declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundVariablePosition {
    /// The position (in the left-hand side of the syntax declaration) of the
    /// hole in which the variable is bound, counting from zero (and excluding
    /// parts that are not holes).
    ///
    /// For instance, for `syntax Σ A (λ x → B) = B , A , x` the number for `x`
    /// is `1`, corresponding to `B` (`0` would correspond to `A`).
    pub hole_number: usize,
    /// The position in the list of variables for this particular variable,
    /// counting from zero, and including wildcards.
    ///
    /// For instance, for `syntax F (λ x _ y → A) = y ! A ! x` the number for
    /// `x` is `0`, the number for `_` is `1`, and the number for `y` is `2`.
    pub var_number: usize,
}

impl BoundVariablePosition {
    pub const fn new(hole_number: usize, var_number: usize) -> BoundVariablePosition {
        BoundVariablePosition {
            hole_number,
            var_number,
        }
    }
}

/// Notation parts.
#[derive(Clone, Debug)]
pub enum NotationPart {
    /// An identifier part.  For instance, for `_+_` the only identifier part is
    /// `+`.
    IdPart(RString),
    /// A hole: a place where argument expressions can be written.
    ///
    /// For instance, for `_+_` the two underscores are holes, and for
    /// `syntax Σ A (λ x → B) = B , A , x` the variables `A` and `B` are holes.
    /// The number is the position of the hole, counting from zero: the number
    /// for `A` is `0`, and the number for `B` is `1`.
    HolePart {
        range: Range,
        hole: NamedArg<Ranged<usize>>,
    },
    /// A bound variable.
    VarPart {
        /// The range of the variable in the right-hand side of the syntax
        /// declaration.  (The range in the left-hand side is the one inside
        /// `position`.)
        range: Range,
        position: Ranged<BoundVariablePosition>,
    },
    /// A wildcard (an underscore in binding position).
    WildPart(Ranged<BoundVariablePosition>),
}

impl NotationPart {
    /// The tag `Ord` sorts on.
    ///
    /// The Haskell `Ord` instance is written out by hand in the order
    /// `VarPart < HolePart < WildPart < IdPart`, which is *not* the order the
    /// constructors are declared in; the declaration order is kept above so
    /// that the two trees can be diffed, and the sort order is reproduced here.
    fn ord_tag(&self) -> u8 {
        match self {
            NotationPart::VarPart { .. } => 0,
            NotationPart::HolePart { .. } => 1,
            NotationPart::WildPart(_) => 2,
            NotationPart::IdPart(_) => 3,
        }
    }

    /// Target argument position of a part, `None` if it is not a hole.
    ///
    /// `holeTarget`.  Note that this is defined for binders too: it is the hole
    /// whose lambda binds the variable.
    pub fn hole_target(&self) -> Option<usize> {
        match self {
            NotationPart::VarPart { position, .. } => Some(position.thing.hole_number),
            NotationPart::WildPart(position) => Some(position.thing.hole_number),
            NotationPart::HolePart { hole, .. } => Some(named_arg(hole).thing),
            NotationPart::IdPart(_) => None,
        }
    }

    /// Is the part a hole (in the narrow sense: a place for an argument, not a
    /// binder)?  `isAHole`.
    pub fn is_a_hole(&self) -> bool {
        matches!(self, NotationPart::HolePart { .. })
    }

    /// Is the part a binder?  `isBinder`.
    pub fn is_binder(&self) -> bool {
        matches!(
            self,
            NotationPart::VarPart { .. } | NotationPart::WildPart(_)
        )
    }
}

/// Ranges are ignored, as upstream: two notations declared in different places
/// are the same notation.  (`Ranged`'s own equality ignores its range too, so
/// the positions inside `VarPart`/`WildPart` compare by number alone.)
impl PartialEq for NotationPart {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (NotationPart::IdPart(x), NotationPart::IdPart(y)) => x == y,
            (NotationPart::HolePart { hole: x, .. }, NotationPart::HolePart { hole: y, .. }) => {
                x == y
            }
            (
                NotationPart::VarPart { position: x, .. },
                NotationPart::VarPart { position: y, .. },
            ) => x == y,
            (NotationPart::WildPart(x), NotationPart::WildPart(y)) => x == y,
            _ => false,
        }
    }
}
impl Eq for NotationPart {}

impl PartialOrd for NotationPart {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NotationPart {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (NotationPart::IdPart(x), NotationPart::IdPart(y)) => x.cmp(y),
            (NotationPart::HolePart { hole: x, .. }, NotationPart::HolePart { hole: y, .. }) => {
                x.cmp(y)
            }
            (
                NotationPart::VarPart { position: x, .. },
                NotationPart::VarPart { position: y, .. },
            ) => x.cmp(y),
            (NotationPart::WildPart(x), NotationPart::WildPart(y)) => x.cmp(y),
            _ => self.ord_tag().cmp(&other.ord_tag()),
        }
    }
}

impl HasRange for NotationPart {
    fn range(&self) -> Range {
        match self {
            NotationPart::IdPart(x) => x.range.clone(),
            NotationPart::VarPart { range, .. } => range.clone(),
            NotationPart::WildPart(position) => position.range.clone(),
            NotationPart::HolePart { range, .. } => range.clone(),
        }
    }
}

/// Note that this is a *partial* setter, exactly as upstream: an `IdPart` keeps
/// the range of its identifier and a `WildPart` the range of its position,
/// because neither has a range of its own to set.
impl SetRange for NotationPart {
    fn set_range(self, r: Range) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x),
            NotationPart::VarPart { position, .. } => NotationPart::VarPart { range: r, position },
            NotationPart::WildPart(position) => NotationPart::WildPart(position),
            NotationPart::HolePart { hole, .. } => NotationPart::HolePart { range: r, hole },
        }
    }
}

impl KillRange for NotationPart {
    fn kill_range(self) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x.kill_range()),
            NotationPart::VarPart { position, .. } => NotationPart::VarPart {
                range: Range::None,
                position: position.kill_range(),
            },
            NotationPart::WildPart(position) => NotationPart::WildPart(position.kill_range()),
            NotationPart::HolePart { hole, .. } => NotationPart::HolePart {
                range: Range::None,
                hole: hole.kill_range(),
            },
        }
    }
}

/// Every part but an identifier prints as an underscore; `prettyList` for parts
/// is `hcat`, i.e. the parts of a notation are printed run together.
impl std::fmt::Display for NotationPart {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotationPart::IdPart(x) => f.write_str(x.thing.as_str()),
            _ => f.write_str("_"),
        }
    }
}

/// Notation as provided by the `syntax` declaration.
pub type Notation = Vec<NotationPart>;

/// `noNotation`: the notation of a name that has none.
pub const fn no_notation() -> Notation {
    Vec::new()
}

/// Get a flat list of identifier parts of a notation.  `stringParts`.
pub fn string_parts(gs: &Notation) -> Vec<Symbol> {
    gs.iter()
        .filter_map(|g| match g {
            NotationPart::IdPart(x) => Some(x.thing),
            _ => None,
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Classification                                                             */
/* -------------------------------------------------------------------------- */

/// Classification of notations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NotationKind {
    /// Ex: `_bla_blub_`.
    InfixNotation,
    /// Ex: `_bla_blub`.
    PrefixNotation,
    /// Ex: `bla_blub_`.
    PostfixNotation,
    /// Ex: `bla_blub`.
    NonfixNotation,
    NoNotation,
}

/// `instance Pretty NotationKind` is `pshow`.
impl std::fmt::Display for NotationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Classify a notation by presence of leading and/or trailing *normal* holes.
pub fn notation_kind(n: &Notation) -> NotationKind {
    match (n.first(), n.last()) {
        (None, _) | (_, None) => NotationKind::NoNotation,
        (Some(first), Some(last)) => match (first.is_a_hole(), last.is_a_hole()) {
            (true, true) => NotationKind::InfixNotation,
            (true, false) => NotationKind::PostfixNotation,
            (false, true) => NotationKind::PrefixNotation,
            (false, false) => NotationKind::NonfixNotation,
        },
    }
}

/* -------------------------------------------------------------------------- */
/* Building a notation                                                        */
/* -------------------------------------------------------------------------- */

/// A hole as written on the left-hand side of a `syntax` declaration.
///
/// Constructed in the parser and converted to [`NotationPart`]s by
/// [`mk_notation`] before it leaves the parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HoleName {
    /// `λ x₁ … xₙ → y`: a hole that binds variables.
    LambdaHole {
        /// The bound names.
        bind_hole_names: List1<RString>,
        name: RString,
    },
    /// Simple named hole with hiding.
    ExprHole { name: RString },
}

impl HoleName {
    /// `holeName`: the name of the hole itself — for a lambda hole, the name of
    /// its *body*, not of the variables it binds.
    pub fn hole_name(&self) -> &RString {
        match self {
            HoleName::LambdaHole { name, .. } | HoleName::ExprHole { name } => name,
        }
    }

    /// Is the hole a binder?  `isLambdaHole`.
    pub fn is_lambda_hole(&self) -> bool {
        matches!(self, HoleName::LambdaHole { .. })
    }

    /// The variables bound by this hole, in order; empty for an [`HoleName::ExprHole`].
    pub fn bound_names(&self) -> &[RString] {
        match self {
            HoleName::LambdaHole {
                bind_hole_names, ..
            } => bind_hole_names.as_slice(),
            HoleName::ExprHole { .. } => &[],
        }
    }
}

/// From a notation with names to a notation with indices.
///
/// An example (with some parts of the code omitted).  The lists
/// `["for", "x", "∈", "xs", "return", "e"]` and
/// `[LambdaHole ("x" :| []) "e", ExprHole "xs"]` are mapped to the notation
///
/// ```text
///    [ IdPart "for"    , VarPart (BoundVariablePosition 0 0)
///    , IdPart "∈"      , HolePart 1
///    , IdPart "return" , HolePart 0
///    ]
/// ```
///
/// `holes` are the holes of the declared name (left-hand side), `ids` the parts
/// of the notation (right-hand side).  The `Err` cases are the user-facing
/// messages for a malformed `syntax` declaration; see the module docs.
pub fn mk_notation(holes: &[NamedArg<HoleName>], ids: &[RString]) -> Result<Notation, String> {
    if ids.is_empty() {
        return Err("empty notation is disallowed".to_string());
    }
    let underscore = intern("_");

    // A map (association list) from hole names to notation parts.  A lambda
    // hole contributes one or more entries, one `HolePart` and zero or more
    // `VarPart`s or `WildPart`s, all mapped to the same number.
    //
    // Upstream keys this by `RString`, whose equality ignores the range; we key
    // it by the symbol directly, which is the same thing.
    let mut hole_map: Vec<(Symbol, NotationPart)> = Vec::with_capacity(holes.len());
    for (i, h) in holes.iter().enumerate() {
        let hole = named_arg(h);
        let y = hole.hole_name();
        hole_map.push((
            y.thing,
            NotationPart::HolePart {
                // This range is filled in below, when the part is looked
                // up for an identifier of the right-hand side (`mkPart`).
                range: Range::None,
                // `h` is borrowed from `holes`, and `set_named_arg` consumes
                // its argument to rebuild the `NamedArg` around a new payload,
                // so the wrapper (not the hole itself) has to be cloned here.
                hole: set_named_arg(h.clone(), Ranged::new(y.range.clone(), i)),
            },
        ));
        for (n, x) in hole.bound_names().iter().enumerate() {
            let position = Ranged::new(x.range.clone(), BoundVariablePosition::new(i, n));
            hole_map.push((
                x.thing,
                if x.thing == underscore {
                    NotationPart::WildPart(position)
                } else {
                    // Range filled in below, as for the hole part above.
                    NotationPart::VarPart {
                        range: Range::None,
                        position,
                    }
                },
            ));
        }
    }

    // Check whether all hole names are distinct.  The hole names are the keys
    // of the hole map, wildcards excepted: those may repeat.
    let mut seen = rustc_hash::FxHashSet::default();
    for (name, _) in &hole_map {
        if *name != underscore && !seen.insert(*name) {
            return Err("syntax must use unique argument names".to_string());
        }
    }

    // The parts of the right-hand side, resolved against the hole map.  Note
    // that the *first* matching entry wins, as `lookup` does.
    let xs: Notation = ids
        .iter()
        .map(
            |ident| match hole_map.iter().find(|(name, _)| *name == ident.thing) {
                None => NotationPart::IdPart(ident.clone()),
                Some((_, part)) => part.clone().set_range(ident.range.clone()),
            },
        )
        .collect();

    // Every hole of the name is filled exactly once, and no others.
    let mut targets: Vec<usize> = xs
        .iter()
        .filter(|x| x.is_a_hole())
        .filter_map(NotationPart::hole_target)
        .collect();
    targets.sort_unstable();
    if !targets.iter().copied().eq(0..holes.len()) {
        return Err("syntax must use holes exactly once".to_string());
    }

    // Every bound variable of every lambda hole is used exactly once.
    let mut vars: Vec<BoundVariablePosition> = xs
        .iter()
        .filter_map(|x| match x {
            NotationPart::VarPart { position, .. } => Some(position.thing),
            _ => None,
        })
        .collect();
    vars.sort_unstable();
    let expected: Vec<BoundVariablePosition> = holes
        .iter()
        .enumerate()
        .flat_map(|(i, h)| {
            named_arg(h)
                .bound_names()
                .iter()
                .enumerate()
                .filter(|(_, x)| x.thing != underscore)
                .map(move |(v, _)| BoundVariablePosition::new(i, v))
                .collect::<Vec<_>>()
        })
        .collect();
    if vars != expected {
        return Err("syntax must use binding holes exactly once".to_string());
    }

    // No two holes are adjacent.  Binders do not count: they are not written
    // between the identifier parts of the notation as far as the operator
    // parser is concerned.
    let visible: Vec<&NotationPart> = xs
        .iter()
        .filter(|x| matches!(x, NotationPart::HolePart { .. } | NotationPart::IdPart(_)))
        .collect();
    // Cannot be empty: the hole check above already found a `HolePart` for
    // every hole, and a notation with no holes at all has an `IdPart`.
    debug_assert!(!visible.is_empty());
    if !visible
        .windows(2)
        .all(|w| !(w[0].is_a_hole() && w[1].is_a_hole()))
    {
        let pretty_holes: Vec<&str> = holes
            .iter()
            .map(|h| named_arg(h).hole_name().thing.as_str())
            .collect();
        return Err(format!(
            "syntax must not contain adjacent holes ({})",
            pretty_holes.join(" ")
        ));
    }

    // Andreas, 2018-10-18, issue #3285: syntax that is just a single hole is
    // ill-formed and crashes the operator parser.
    if xs.len() == 1 && !matches!(xs[0], NotationPart::IdPart(_)) {
        return Err("syntax cannot be a single hole".to_string());
    }

    let wilds: Vec<Ranged<BoundVariablePosition>> = hole_map
        .into_iter()
        .filter_map(|(_, part)| match part {
            NotationPart::WildPart(position) => Some(position),
            _ => None,
        })
        .collect();
    Ok(insert_wild_parts(xs, wilds))
}

/// The wildcards do not correspond to anything in the right-hand side, so we
/// add them next to their corresponding body.
///
/// Slightly subtle: due to the way the operator parsing works they can't be
/// added first or last, so a wildcard whose hole is the very first part goes
/// *after* that hole and every other one goes *before* its hole.
fn insert_wild_parts(xs: Notation, wilds: Vec<Ranged<BoundVariablePosition>>) -> Notation {
    // `foldr ins xs wilds`.
    wilds.into_iter().rev().fold(xs, |acc, w| ins(w, acc))
}

fn ins(w: Ranged<BoundVariablePosition>, mut hs: Notation) -> Notation {
    fn is_hole(part: &NotationPart, number: usize) -> bool {
        match part {
            NotationPart::HolePart { hole, .. } => named_arg(hole).thing == number,
            _ => false,
        }
    }
    let target = w.thing.hole_number;
    // The notation is never empty here (`mk_notation` rejects that), so
    // `__IMPOSSIBLE__` in the Haskell corresponds to the empty cases below
    // being unreachable.
    if hs.first().is_some_and(|part| is_hole(part, target)) {
        hs.insert(1, NotationPart::WildPart(w));
        return hs;
    }
    // `insBefore`: keep the head, then insert before the matching hole.  The
    // hole must occur: `mk_notation` has checked that every hole number of the
    // name occurs in the notation, and index 0 was just ruled out.
    match hs.iter().skip(1).position(|part| is_hole(part, target)) {
        Some(i) => {
            hs.insert(i + 1, NotationPart::WildPart(w));
            hs
        }
        None => unreachable!("wildcard without a corresponding hole in the notation"),
    }
}

/* -------------------------------------------------------------------------- */
/* Notations attached to names                                                */
/* -------------------------------------------------------------------------- */

/// All the notation information related to a name.
///
/// `N` is the type of the abstract names being grouped; see the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewNotation<N = crate::abstract_syntax::name::Name> {
    pub name: QName,
    /// The names the syntax and/or fixity belong to.
    ///
    /// Invariant: every name in the list matches `name`.  Kept sorted and
    /// duplicate-free, standing in for upstream's `Set1`.
    pub names: List1<N>,
    /// Associativity and precedence (fixity) of the names.
    pub fixity: Fixity,
    /// Syntax associated with the names.
    pub notation: Notation,
    /// True if the notation comes from an operator (rather than a `syntax`
    /// declaration).
    pub is_operator: bool,
}

impl<N> LensFixity for NewNotation<N> {
    fn fixity(&self) -> &Fixity {
        &self.fixity
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        &mut self.fixity
    }
}

impl<N> NewNotation<N> {
    /// Replace `noFixity` by `defaultFixity`.  `useDefaultFixity`.
    pub fn use_default_fixity(mut self) -> Self {
        if self.fixity == Fixity::NONE {
            self.fixity = Fixity::DEFAULT;
        }
        self
    }

    /// Check if a notation contains any lambdas, in which case it cannot be
    /// used in a pattern.  `isLambdaNotation`.
    pub fn is_lambda_notation(&self) -> bool {
        self.notation.iter().any(NotationPart::is_binder)
    }

    /// Return the `IdPart`s of a notation, the first part qualified, the other
    /// parts unqualified.
    ///
    /// This allows for qualified use of operators, e.g. `M.for x ∈ xs return e`,
    /// or `x ℕ.+ y`.
    pub fn notation_names(&self) -> Vec<QName> {
        let parts = self.name.qname_parts();
        // The qualification of the name, i.e. everything but its last part.
        let modules = parts.init();
        let re_qualify = |x: Name| {
            modules
                .iter()
                .rev()
                .fold(QName::QName(x), |q, m| QName::Qual(m.clone(), Box::new(q)))
        };
        self.notation
            .iter()
            .filter_map(|part| match part {
                NotationPart::IdPart(x) => Some(simple_name(x.thing.as_str())),
                _ => None,
            })
            .enumerate()
            .map(|(i, n)| {
                if i == 0 {
                    re_qualify(n)
                } else {
                    QName::QName(n)
                }
            })
            .collect()
    }
}

/// If an operator has no specific notation, then it is computed from its name.
///
/// `namesToNotation`.
pub fn names_to_notation(q: QName, n: crate::abstract_syntax::name::Name) -> NewNotation {
    let fixity = n.fixity.clone();
    let syn = fixity.notation.clone();
    let is_operator = syn.is_empty();
    let notation = if is_operator {
        syntax_of(&q.unqualify())
    } else {
        syn
    };
    NewNotation {
        name: q,
        names: List1::singleton(n),
        fixity: fixity.fixity.clone(),
        notation,
        is_operator,
    }
}

/// Create a notation (without binders) from a concrete name.
///
/// Does the obvious thing: holes become `HolePart`s, identifier parts become
/// `IdPart`s.  If the name has no holes, this returns `noNotation`.
pub fn syntax_of(y: &Name) -> Notation {
    if !y.is_operator() {
        return no_notation();
    }
    // Turn a concrete name into a notation, numbering the holes from left to
    // right.  The result has no binding holes.
    let mut n = 0;
    y.name_parts()
        .iter()
        .map(|part| match part {
            NamePart::Hole => {
                let hole = NotationPart::HolePart {
                    range: Range::None,
                    hole: default_named_arg(Ranged::new(Range::None, n)),
                };
                n += 1;
                hole
            }
            NamePart::Id(x) => NotationPart::IdPart(Ranged::new(Range::None, *x)),
        })
        .collect()
}

/// Merges notations that have the same precedence level and notation, with two
/// exceptions:
///
/// * Operators and notations coming from syntax declarations are kept separate.
/// * If *all* instances of a given notation have the same precedence level or
///   are "unrelated", then they are merged.  They get the given precedence
///   level, if any, and otherwise they become unrelated (but related to each
///   other).
///
/// If notations that are merged have distinct associativities, then they get
/// `NonAssoc` as their associativity.
///
/// Precondition: no name may occur in more than one list element, and every
/// notation must have the same `name`.
///
/// Postcondition: no name occurs in more than one list element.
pub fn merge_notations<N: Ord + Clone>(ns: List1<NewNotation<N>>) -> List1<NewNotation<N>> {
    if ns.len() == 1 {
        return ns;
    }
    // `groupOn1 (notation &&& notaIsOperator)`: sort by the key, then group
    // adjacent equal keys.  The sort is stable, so the representative of each
    // group (whose non-name fields survive the merge) is the first one in the
    // input order.
    let mut sorted = ns.into_vec();
    sorted.sort_by(|a, b| {
        a.notation
            .cmp(&b.notation)
            .then_with(|| a.is_operator.cmp(&b.is_operator))
    });

    let mut out: Vec<NewNotation<N>> = Vec::new();
    let mut start = 0;
    while start < sorted.len() {
        let mut end = start + 1;
        while end < sorted.len()
            && sorted[end].notation == sorted[start].notation
            && sorted[end].is_operator == sorted[start].is_operator
        {
            end += 1;
        }
        for subgroup in group_if_levels_match(&mut sorted[start..end]) {
            out.push(merge(subgroup));
        }
        start = end;
    }
    List1::from_vec(out).expect("merging a non-empty list yields a non-empty list")
}

/// `groupIfLevelsMatch`: either the whole group becomes one, with a common
/// level and associativity, or every element stays on its own.
fn group_if_levels_match<N>(group: &mut [NewNotation<N>]) -> Vec<&mut [NewNotation<N>]> {
    // Fixities of operators whose precedence level is not `Unrelated`.
    let related: Vec<Fixity> = group
        .iter()
        .map(|n| n.fixity.clone())
        .filter(|f| !matches!(f.level, FixityLevel::Unrelated))
        .collect();

    let all_levels_equal = related.windows(2).all(|w| w[0].level == w[1].level);
    if !all_levels_equal {
        return group.iter_mut().map(std::slice::from_mut).collect();
    }

    // Give all unrelated operators the level of the related ones (they all
    // share one, by the check above), or leave everything unrelated.
    let level = related.first().map_or(FixityLevel::Unrelated, |f| f.level);
    // If all related operators have the same associativity, then the unrelated
    // operators get that associativity, and otherwise all operators get
    // `NonAssoc`.
    let assoc = match related.first() {
        Some(f) if related.windows(2).all(|w| w[0].assoc == w[1].assoc) => f.assoc,
        _ => Associativity::NonAssoc,
    };
    for n in group.iter_mut() {
        n.fixity.level = level;
        n.fixity.assoc = assoc;
    }
    vec![group]
}

/// Take the first element of a group and give it the union of the group's
/// names.
fn merge<N: Ord + Clone>(group: &[NewNotation<N>]) -> NewNotation<N> {
    // `Set1.unions`: a `BTreeSet` sorts and deduplicates, which is what the
    // sorted, duplicate-free [`List1`] standing in for `Set1` needs.
    let names: BTreeSet<N> = group.iter().flat_map(|n| n.names.iter().cloned()).collect();
    NewNotation {
        names: List1::from_iter_checked(names)
            .expect("the union of non-empty name sets is non-empty"),
        ..group[0].clone()
    }
}

/// `hsepWith "=" ...`: `infixl 20 _+_`, or `syntax _+_ = _ + _`.
impl<N> std::fmt::Display for NewNotation<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let fixity = self.fixity.to_string();
        let mut lhs: Vec<String> = Vec::new();
        if !self.is_operator {
            lhs.push("syntax".to_string());
        }
        if !fixity.is_empty() {
            lhs.push(fixity);
        }
        lhs.push(self.name.to_string());
        f.write_str(&lhs.join(" "))?;
        if !self.is_operator {
            f.write_str(" = ")?;
            for part in &self.notation {
                write!(f, "{part}")?;
            }
        }
        Ok(())
    }
}

/* -------------------------------------------------------------------------- */
/* Sections                                                                   */
/* -------------------------------------------------------------------------- */

/// Sections, as well as non-sectioned operators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotationSection<N> {
    pub notation: NewNotation<N>,
    /// For non-sectioned operators this should match the notation's
    /// [`notation_kind`].
    pub kind: NotationKind,
    /// Effective precedence level.  `None` for closed notations.
    pub level: Option<FixityLevel>,
    /// `false` for non-sectioned operators.
    pub is_section: bool,
}

impl<N> NotationSection<N> {
    /// Converts a notation to a (non-)section.  `noSection`.
    pub fn no_section(n: NewNotation<N>) -> NotationSection<N> {
        NotationSection {
            kind: notation_kind(&n.notation),
            level: Some(n.fixity.level),
            is_section: false,
            notation: n,
        }
    }
}

impl<N> std::fmt::Display for NotationSection<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_section {
            write!(f, "section {}", self.kind)?;
            if let Some(level) = self.level {
                let level = level.to_string();
                if !level.is_empty() {
                    write!(f, " {level}")?;
                }
            }
            write!(f, " {}", self.notation)
        } else {
            write!(f, "{}", self.notation)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(s: &str) -> RString {
        Ranged::new(Range::None, intern(s))
    }

    /// `x` as a plain hole.
    fn expr_hole(name: &str) -> NamedArg<HoleName> {
        default_named_arg(HoleName::ExprHole { name: r(name) })
    }

    /// `λ x₁ … xₙ → body` as a binding hole.
    fn lambda_hole(vars: &[&str], body: &str) -> NamedArg<HoleName> {
        default_named_arg(HoleName::LambdaHole {
            bind_hole_names: List1::from_vec(vars.iter().map(|v| r(v)).collect())
                .expect("non-empty"),
            name: r(body),
        })
    }

    fn ids(parts: &[&str]) -> Vec<RString> {
        parts.iter().map(|p| r(p)).collect()
    }

    /// A readable rendering of a notation: identifiers as themselves, holes as
    /// `#n`, bound variables as `xn.m` and wildcards as `_n.m`.
    fn show(n: &Notation) -> String {
        n.iter()
            .map(|part| match part {
                NotationPart::IdPart(x) => x.thing.as_str().to_string(),
                NotationPart::HolePart { hole, .. } => format!("#{}", named_arg(hole).thing),
                NotationPart::VarPart { position, .. } => {
                    format!(
                        "x{}.{}",
                        position.thing.hole_number, position.thing.var_number
                    )
                }
                NotationPart::WildPart(position) => {
                    format!(
                        "_{}.{}",
                        position.thing.hole_number, position.thing.var_number
                    )
                }
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn plain_infix_notation() {
        // syntax _+_ x y = x ⊕ y
        let n = mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["x", "⊕", "y"]))
            .expect("well-formed");
        assert_eq!(show(&n), "#0 ⊕ #1");
        assert_eq!(notation_kind(&n), NotationKind::InfixNotation);
        assert_eq!(string_parts(&n), vec![intern("⊕")]);
    }

    #[test]
    fn holes_may_be_permuted() {
        let n = mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["y", "⊕", "x"]))
            .expect("well-formed");
        assert_eq!(show(&n), "#1 ⊕ #0");
    }

    #[test]
    fn the_documented_example() {
        // syntax fmap (λ x → e) xs = for x ∈ xs return e
        let n = mk_notation(
            &[lambda_hole(&["x"], "e"), expr_hole("xs")],
            &ids(&["for", "x", "∈", "xs", "return", "e"]),
        )
        .expect("well-formed");
        assert_eq!(show(&n), "for x0.0 ∈ #1 return #0");
        // It ends in a hole and starts with an identifier part.
        assert_eq!(notation_kind(&n), NotationKind::PrefixNotation);
        assert!(n.iter().any(NotationPart::is_binder));
    }

    #[test]
    fn notation_kinds() {
        let infix = mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["x", "⊕", "y"])).unwrap();
        let prefix = mk_notation(&[expr_hole("x")], &ids(&["⊕", "x"])).unwrap();
        let postfix = mk_notation(&[expr_hole("x")], &ids(&["x", "!"])).unwrap();
        let nonfix = mk_notation(&[expr_hole("x")], &ids(&["[", "x", "]"])).unwrap();
        assert_eq!(notation_kind(&infix), NotationKind::InfixNotation);
        assert_eq!(notation_kind(&prefix), NotationKind::PrefixNotation);
        assert_eq!(notation_kind(&postfix), NotationKind::PostfixNotation);
        assert_eq!(notation_kind(&nonfix), NotationKind::NonfixNotation);
        assert_eq!(notation_kind(&no_notation()), NotationKind::NoNotation);
    }

    #[test]
    fn wildcards_are_inserted_next_to_their_hole() {
        // syntax F (λ x _ y → A) = y ! A ! x
        //
        // The wildcard has nothing to correspond to on the right-hand side, so
        // it is inserted next to the body of its lambda, which is hole 0.
        let n = mk_notation(
            &[lambda_hole(&["x", "_", "y"], "A")],
            &ids(&["y", "!", "A", "!", "x"]),
        )
        .expect("well-formed");
        assert_eq!(show(&n), "x0.2 ! _0.1 #0 ! x0.0");
    }

    #[test]
    fn a_leading_hole_takes_its_wildcard_on_the_right() {
        // The wildcard may be neither first nor last, so when the hole itself
        // comes first the wildcard goes just after it.
        let n = mk_notation(&[lambda_hole(&["_", "x"], "A")], &ids(&["A", "!", "x"]))
            .expect("well-formed");
        assert_eq!(show(&n), "#0 _0.0 ! x0.1");
    }

    #[test]
    fn empty_notation_is_rejected() {
        assert_eq!(
            mk_notation(&[expr_hole("x")], &[]),
            Err("empty notation is disallowed".to_string())
        );
    }

    #[test]
    fn repeated_argument_names_are_rejected() {
        assert_eq!(
            mk_notation(&[expr_hole("x"), expr_hole("x")], &ids(&["x", "⊕", "x"])),
            Err("syntax must use unique argument names".to_string())
        );
        // ... but repeated wildcards are fine.
        assert!(mk_notation(&[lambda_hole(&["_", "_"], "A")], &ids(&["!", "A", "!"])).is_ok());
    }

    #[test]
    fn every_hole_must_be_used_exactly_once() {
        // Hole `y` never used.
        assert_eq!(
            mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["⊕", "x"])),
            Err("syntax must use holes exactly once".to_string())
        );
        // Hole `x` used twice.
        assert_eq!(
            mk_notation(&[expr_hole("x")], &ids(&["x", "⊕", "x"])),
            Err("syntax must use holes exactly once".to_string())
        );
    }

    #[test]
    fn every_bound_variable_must_be_used_exactly_once() {
        // `x` bound but not used.
        assert_eq!(
            mk_notation(&[lambda_hole(&["x"], "A")], &ids(&["!", "A"])),
            Err("syntax must use binding holes exactly once".to_string())
        );
    }

    #[test]
    fn adjacent_holes_are_rejected() {
        assert_eq!(
            mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["⊕", "x", "y"])),
            Err("syntax must not contain adjacent holes (x y)".to_string())
        );
        // Binders between two holes do not separate them either.
        assert_eq!(
            mk_notation(
                &[lambda_hole(&["v"], "x"), expr_hole("y")],
                &ids(&["⊕", "x", "v", "y"])
            ),
            Err("syntax must not contain adjacent holes (x y)".to_string())
        );
    }

    #[test]
    fn a_single_hole_is_rejected() {
        // Agda issue #3285: this crashes the operator parser.
        assert_eq!(
            mk_notation(&[expr_hole("x")], &ids(&["x"])),
            Err("syntax cannot be a single hole".to_string())
        );
        // A single identifier part is fine.
        assert!(mk_notation(&[], &ids(&["nil"])).is_ok());
    }

    #[test]
    fn notation_parts_compare_ignoring_ranges() {
        let a = NotationPart::IdPart(Ranged::new(Range::None, intern("+")));
        let b = NotationPart::IdPart(Ranged::new(
            Range::beginning_of_file(crate::position::SrcFile::NONE),
            intern("+"),
        ));
        assert_eq!(a, b);
        // The hand-written order: VarPart < HolePart < WildPart < IdPart.
        let var = NotationPart::VarPart {
            range: Range::None,
            position: Ranged::new(Range::None, BoundVariablePosition::new(0, 0)),
        };
        let wild =
            NotationPart::WildPart(Ranged::new(Range::None, BoundVariablePosition::new(0, 0)));
        let hole = NotationPart::HolePart {
            range: Range::None,
            hole: default_named_arg(Ranged::new(Range::None, 0)),
        };
        let mut parts = vec![a.clone(), wild.clone(), hole.clone(), var.clone()];
        parts.sort();
        assert_eq!(parts, vec![var, hole, wild, a]);
    }

    #[test]
    fn kill_range_removes_every_range() {
        let file = crate::position::SrcFile::NONE;
        let n = mk_notation(
            &[lambda_hole(&["x"], "e"), expr_hole("xs")],
            &[
                Ranged::new(Range::beginning_of_file(file), intern("for")),
                Ranged::new(Range::beginning_of_file(file), intern("x")),
                Ranged::new(Range::beginning_of_file(file), intern("∈")),
                Ranged::new(Range::beginning_of_file(file), intern("xs")),
                Ranged::new(Range::beginning_of_file(file), intern("return")),
                Ranged::new(Range::beginning_of_file(file), intern("e")),
            ],
        )
        .expect("well-formed");
        assert!(n.iter().any(|p| !p.range().is_none()));
        let n = n.kill_range();
        assert!(n.iter().all(|p| p.range().is_none()));
    }

    #[test]
    fn parts_print_as_underscores() {
        let n = mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["x", "⊕", "y"])).unwrap();
        let s: String = n.iter().map(|p| p.to_string()).collect();
        assert_eq!(s, "_⊕_");
    }

    /* --- merging ------------------------------------------------------- */

    fn nota(
        fixity: Fixity,
        notation: Notation,
        names: &[u32],
        is_operator: bool,
    ) -> NewNotation<u32> {
        NewNotation {
            name: QName::QName(simple_name("_⊕_")),
            names: List1::from_vec(names.to_vec()).expect("non-empty"),
            fixity,
            notation,
            is_operator,
        }
    }

    fn plus() -> Notation {
        mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["x", "⊕", "y"])).unwrap()
    }

    fn times() -> Notation {
        mk_notation(&[expr_hole("x"), expr_hole("y")], &ids(&["x", "⊗", "y"])).unwrap()
    }

    fn fx(level: f64, assoc: Associativity) -> Fixity {
        Fixity::new(Range::None, FixityLevel::related(level), assoc)
    }

    #[test]
    fn a_singleton_is_returned_unchanged() {
        let n = List1::singleton(nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true));
        assert_eq!(merge_notations(n.clone()), n);
    }

    #[test]
    fn equal_notations_at_the_same_level_are_merged() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[2], true),
        ])
        .unwrap();
        let merged = merge_notations(ns);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].names.as_slice(), &[1, 2]);
        assert_eq!(merged[0].fixity.assoc, Associativity::LeftAssoc);
    }

    #[test]
    fn differing_associativities_become_non_associative() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(fx(20.0, Associativity::RightAssoc), plus(), &[2], true),
        ])
        .unwrap();
        let merged = merge_notations(ns);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].fixity.assoc, Associativity::NonAssoc);
    }

    #[test]
    fn unrelated_notations_take_the_common_level() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(Fixity::NONE, plus(), &[2], true),
        ])
        .unwrap();
        let merged = merge_notations(ns);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].fixity.level, FixityLevel::related(20.0));
        assert_eq!(merged[0].fixity.assoc, Associativity::LeftAssoc);
    }

    #[test]
    fn all_unrelated_notations_stay_unrelated_but_merge() {
        let ns = List1::from_vec(vec![
            nota(Fixity::NONE, plus(), &[1], true),
            nota(Fixity::NONE, plus(), &[2], true),
        ])
        .unwrap();
        let merged = merge_notations(ns);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].fixity.level, FixityLevel::Unrelated);
    }

    #[test]
    fn differing_levels_are_kept_apart() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(fx(30.0, Associativity::LeftAssoc), plus(), &[2], true),
        ])
        .unwrap();
        assert_eq!(merge_notations(ns).len(), 2);
    }

    #[test]
    fn operators_and_syntax_declarations_are_kept_apart() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[2], false),
        ])
        .unwrap();
        assert_eq!(merge_notations(ns).len(), 2);
    }

    #[test]
    fn different_notations_are_kept_apart() {
        let ns = List1::from_vec(vec![
            nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true),
            nota(fx(20.0, Associativity::LeftAssoc), times(), &[2], true),
        ])
        .unwrap();
        let merged = merge_notations(ns);
        assert_eq!(merged.len(), 2);
        // Merging never loses a name.
        let mut names: Vec<u32> = merged
            .iter()
            .flat_map(|n| n.names.iter().copied())
            .collect();
        names.sort_unstable();
        assert_eq!(names, vec![1, 2]);
    }

    #[test]
    fn use_default_fixity_only_replaces_no_fixity() {
        let n = nota(Fixity::NONE, plus(), &[1], true).use_default_fixity();
        assert_eq!(n.fixity, Fixity::DEFAULT);
        let n = nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true).use_default_fixity();
        assert_eq!(n.fixity.assoc, Associativity::LeftAssoc);
    }

    #[test]
    fn sections_of_a_notation() {
        let n = nota(fx(20.0, Associativity::LeftAssoc), plus(), &[1], true);
        let s = NotationSection::no_section(n);
        assert_eq!(s.kind, NotationKind::InfixNotation);
        assert_eq!(s.level, Some(FixityLevel::related(20.0)));
        assert!(!s.is_section);
    }

    #[test]
    fn notation_names_qualify_only_the_first_part() {
        // `M.for x ∈ xs return e` for a notation declared in module `M`.
        let m = simple_name("M");
        let q = QName::Qual(m, Box::new(QName::QName(simple_name("fmap"))));
        let n = NewNotation {
            name: q,
            names: List1::singleton(0u32),
            fixity: Fixity::NONE,
            notation: mk_notation(
                &[lambda_hole(&["x"], "e"), expr_hole("xs")],
                &ids(&["for", "x", "∈", "xs", "return", "e"]),
            )
            .unwrap(),
            is_operator: false,
        };
        let names: Vec<String> = n.notation_names().iter().map(|q| q.to_string()).collect();
        assert_eq!(names, vec!["M.for", "∈", "return"]);
    }

    #[test]
    fn syntax_of_a_non_operator_is_empty() {
        assert!(syntax_of(&simple_name("foo")).is_empty());
    }
}
