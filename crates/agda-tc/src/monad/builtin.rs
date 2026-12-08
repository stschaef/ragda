//! `Agda.TypeChecking.Monad.Builtin`: the table that answers "which `QName` is
//! `suc`?".
//!
//! A `{-# BUILTIN NATURAL Nat #-}` pragma or a `primitive primIMax : …` block
//! binds a *string* — `"NATURAL"`, `"primIMax"` — to a term or to a primitive
//! function.  [`agda_syntax::builtin`] already ports the string table
//! (`Agda.Syntax.Builtin`); this module ports the other half: the `TCState` map
//! those pragmas fill, and the accessors the rest of the type checker reads it
//! through.
//!
//! # Why this module is load-bearing out of proportion to its size
//!
//! Four landed passes were written, tested, and then left **inert**, because
//! each needs a name that only a pragma can supply:
//!
//! | pass | what was inert | what wakes it |
//! |---|---|---|
//! | [`crate::reduce`] | the literal/constructor duality — `Lit 3` matching a `suc` branch | `BUILTIN ZERO` + `BUILTIN SUC` |
//! | [`crate::conversion::atom`] | `constructorForm` inside `compareAtom` | the same two |
//! | [`crate::conversion::cubical`] | the whole interval lattice: `decomposeInterval`, `leqInterval`, `compareInterval` | `BUILTIN IZERO`/`IONE`/`INTERVAL` plus `primIMin`/`primIMax`/`primINeg` |
//! | [`crate::conversion::levels`] | `levelType'` — the real `Agda.Primitive.Level` rather than a `Set₀` stand-in | `BUILTIN LEVEL` |
//!
//! The first two read
//! [`crate::monad::state::TCState::set_nat_constructors`]; the third reads
//! [`crate::monad::state::CubicalNames`].  Those registries existed and had no
//! writer other than a test.  [`bind_builtin_name`] and [`bind_primitive`] are
//! that writer: every binding re-derives them through
//! [`refresh_derived_registries`], so registering the pragmas is all a caller
//! has to do.
//!
//! `i0` and `i1` are why a registry is needed at all rather than a scan of the
//! signature: they are *constructors*, so no amount of inspecting
//! [`crate::monad::state::Defn::Primitive`] finds them.
//!
//! # Map to the Haskell
//!
//! | upstream | here |
//! |---|---|
//! | `class HasBuiltins m` | [`HasBuiltins`], implemented for `TCState` and `Tc` |
//! | `BuiltinAccess` / `runBuiltinAccess` | the `TCState` impl *is* the pure one |
//! | the 12 `instance HasBuiltins (t m)` lifts | nothing; there are no transformers |
//! | `Builtin pf`, `BuiltinThings` | [`Builtin`], [`BuiltinThings`] |
//! | `PrimFun` (from `Monad/Base.hs`) | [`PrimFun`] |
//! | `getBuiltin'`, `getPrimitive'`, … | the free functions below; a `_` suffix marks the erroring variant |
//! | the ~200 `primFoo :: m Term` aliases | dropped; see the deviation note |
//! | `SortKit`, `CoinductionKit` | [`SortKit`], [`CoinductionKit`] |
//! | `LevelKit` (from `TypeChecking/Level.hs`) | [`LevelKit`] — see the deviation note |
//! | `PathView`, `EqualityView` (from `Syntax/Internal.hs`) | [`PathView`], [`EqualityView`] — likewise |
//! | `IntervalView`, `intervalView'`, `intervalUnview'` | **not duplicated**: re-exported from [`crate::conversion::cubical`] |
//!
//! # Deviation from the Haskell original
//!
//! * **The ~200 `primNat`/`primSuc`/`primAgdaTCMBind` aliases are dropped.**
//!   Each is `getBuiltin builtinFoo` or `getPrimitiveTerm builtinFoo` at a
//!   fixed argument, and in Rust `BuiltinId::BuiltinNat` is already a value:
//!   `get_builtin_(st, BuiltinId::BuiltinNat)` is the whole of `primNat`.  The
//!   wrappers bought Haskell a point-free call site and would cost Rust 400
//!   lines of `pub fn`.  Nothing is lost — the table they index is in
//!   [`agda_syntax::builtin`], exhaustively.
//! * **`PrimFun` carries no implementation.**  Upstream's
//!   `primFunImplementation :: [Arg Term] -> Int -> ReduceM (Reduced …)` is a
//!   closure supplied by `TypeChecking/Primitive.hs`, which is unported.  The
//!   fields the *table* needs — name, arity, argument occurrences — are here,
//!   and are what every consumer in this crate reads.  When `primitive.rs`
//!   lands it adds the field; [`get_primitive`]'s signature does not change.
//! * **`SortKit` is six names, not two closures**, and [`LevelKit`] is four
//!   names rather than two terms and two closures.  Upstream stores function
//!   values (`nameOfUniv :: UnivSize -> Univ -> QName`); a `Copy` struct of
//!   `QNameId`s with methods is the same information, is comparable, and does
//!   not allocate.
//! * **Module placement.**  [`LevelKit`] belongs to
//!   `Agda.TypeChecking.Level`, and [`PathView`]/[`EqualityView`] to
//!   `Agda.Syntax.Internal`.  Neither has a home here yet
//!   (`conversion/levels.rs` holds only the *comparison* half of `Level.hs`;
//!   `syntax_internal.rs` has no path machinery), and all three are pure
//!   [`HasBuiltins`] readers, so they are parked here.  Move them when their
//!   modules land; the signatures are upstream's.
//! * **Errors.**  Upstream raises `NoBindingForBuiltin`,
//!   `DuplicateBuiltinBinding`, `NoSuchPrimitiveFunction` and
//!   `DuplicatePrimitiveBinding`, four of its ~290 `TypeError` constructors.
//!   This port's [`crate::monad::base::TypeError`] has ten, and widening a
//!   shared enum is not this module's to do, so [`BuiltinError`] carries the
//!   structured error and renders through `TypeError::GenericError` with the
//!   upstream constructor name in the text, which is what the
//!   `ErrorName`-keyed message catalogue keys on.  Replace the `From`
//!   impl, not the call sites, when the variants land.
//! * **`getPrimName` is a loop.**  Upstream's `lamV` recurses under `Lam`/`Pi`,
//!   so its depth follows the term.  It is written here as a `while`, which is
//!   the same function with a bounded Rust stack.
//! * **The table is not journaled.**  It sits with `cubical` and `policy` in
//!   `TCState`'s "configuration: built once, then read only" section.  Upstream
//!   `stLocalBuiltins` lives in the backtrackable `PreScopeState`, but a
//!   builtin is bound by a pragma at the top level of a module, never inside a
//!   [`crate::monad::base::try_speculative`]; making it journaled would cost an
//!   [`crate::monad::state::Undo`] variant for a write that never needs undoing.
//!   If a pass ever binds a builtin speculatively, that is the moment to
//!   journal it.
//!
//! # Dialect
//!
//! Nothing here is policy-specific and there is deliberately no `#[cfg]`.
//! Which strings a pragma may name is a property of the table in
//! `agda-syntax`, not of the map here.  An unbound builtin is `None`.

use crate::monad::base::{RangeId, Tc, TCErr, TypeError, TypeErrorData, TCM};
use crate::monad::context::{CheckpointId, ContextId};
use crate::monad::state::{CubicalNames, TCState};
use crate::positivity::occurrence::Occurrence;
use crate::syntax_internal::{
    Abs, ArgInfoId, Elim, NodeTag, Persistent, QNameId, SortId, Term, TermId, Terms, Tier, Type,
    Univ, UnivSize,
};
use agda_syntax::builtin::{BuiltinId, IsBuiltin, PrimitiveId, SomeBuiltin};
use agda_syntax::literal::Literal;
use num_bigint::BigInt;
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

/// `module Agda.Syntax.Builtin -- The names are defined here.`, which upstream
/// re-exports from this module so that one import serves both halves.
pub use agda_syntax::builtin as names;

/// `IntervalView` and its two views are `conversion::cubical`'s and are **not**
/// duplicated here: a type from another module is `use`d at the path the
/// naming convention dictates, never duplicated locally.  Upstream they live
/// in `Monad/Builtin.hs`, so they are re-exported at that path.
pub use crate::conversion::cubical::{interval_unview, interval_view, IntervalView};

/* -------------------------------------------------------------------------- */
/* PrimFun                                                                    */
/* -------------------------------------------------------------------------- */

/// `PrimFun`, minus its implementation; see the module's deviation note.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PrimFun {
    /// `primFunName`.
    pub name: QNameId,
    /// `primFunArity`.
    pub arity: u32,
    /// `primFunArgOccurrences`.  See `defArgOccurrences`.
    pub arg_occurrences: Vec<Occurrence>,
}

impl PrimFun {
    /// `primFun q ar imp`, without the `imp`.
    #[must_use]
    pub fn new(name: QNameId, arity: u32) -> PrimFun {
        PrimFun {
            name,
            arity,
            arg_occurrences: Vec::new(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The table                                                                  */
/* -------------------------------------------------------------------------- */

/// `Builtin pf`: what a [`SomeBuiltin`] may be bound to.
///
/// The term is [`Persistent`]: the table outlives every scratch reset, so a
/// scratch handle stored here would silently alias an unrelated node, the
/// scratch-leak hazard exactly.  The wrapper makes that a type error.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Builtin {
    /// `Builtin Term`: a `{-# BUILTIN #-}` binding.
    Builtin(Persistent<TermId>),
    /// `Prim pf`: a `primitive` block.
    Prim(PrimFun),
    /// `BuiltinRewriteRelations`: `{-# BUILTIN REWRITE #-}`, of which there may
    /// be several.
    BuiltinRewriteRelations(BTreeSet<QNameId>),
}

/// `unionBuiltin`.  Left-biased, except that rewrite relations accumulate.
#[must_use]
pub fn union_builtin(x: Builtin, y: Builtin) -> Builtin {
    match (x, y) {
        (Builtin::BuiltinRewriteRelations(mut xs), Builtin::BuiltinRewriteRelations(ys)) => {
            xs.extend(ys);
            Builtin::BuiltinRewriteRelations(xs)
        }
        (x, _) => x,
    }
}

/// `BuiltinThings = Map SomeBuiltin (Builtin PrimFun)`, split into the two
/// halves upstream keeps in separate `TCState` lenses.
///
/// `stBuiltinThings` is `Map.unionWith unionBuiltin local imported`.  The split
/// matters because `Interaction/Imports.hs` merges a module's `local` map into
/// the importer's `imported` map, and serialisation writes only `local`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BuiltinThings {
    /// `stLocalBuiltins`: bound by the module being checked.
    local: FxHashMap<SomeBuiltin, Builtin>,
    /// `stImportedBuiltins`: bound by something this module imports.
    imported: FxHashMap<SomeBuiltin, Builtin>,
}

impl BuiltinThings {
    #[must_use]
    pub fn new() -> BuiltinThings {
        BuiltinThings::default()
    }

    /// How many bindings each half holds (`RAGDA_STATE_DIGEST`).
    #[must_use]
    pub fn sizes(&self) -> (usize, usize) {
        (self.local.len(), self.imported.len())
    }

    /// `stBuiltinThings`, pointwise: the local binding wins, except that
    /// rewrite relations from both halves accumulate.
    #[must_use]
    pub fn get(&self, b: SomeBuiltin) -> Option<Builtin> {
        match (self.local.get(&b), self.imported.get(&b)) {
            (None, None) => None,
            (Some(x), None) | (None, Some(x)) => Some(x.clone()),
            (Some(x), Some(y)) => Some(union_builtin(x.clone(), y.clone())),
        }
    }

    /// Every binding, local and imported, in no particular order.
    pub fn all_bindings(&self) -> impl Iterator<Item = &Builtin> + '_ {
        self.local.values().chain(self.imported.values())
    }

    /// `Map.lookup b <$> useTC stLocalBuiltins`.
    #[must_use]
    pub fn get_local(&self, b: SomeBuiltin) -> Option<&Builtin> {
        self.local.get(&b)
    }

    /// ``stLocalBuiltins `modifyTCLens` Map.insert``.
    pub fn insert_local(&mut self, b: SomeBuiltin, v: Builtin) {
        self.local.insert(b, v);
    }

    /// ``Map.insertWith unionBuiltin``.  Note the argument order: upstream's
    /// `insertWith f k new` calls `f new old`.
    pub fn insert_local_with_union(&mut self, b: SomeBuiltin, v: Builtin) {
        match self.local.remove(&b) {
            Some(old) => {
                self.local.insert(b, union_builtin(v, old));
            }
            None => {
                self.local.insert(b, v);
            }
        }
    }

    /// ``stLocalBuiltins `setTCLens```, i.e. the guts of `setBuiltinThings`.
    pub fn set_local(&mut self, m: FxHashMap<SomeBuiltin, Builtin>) {
        self.local = m;
    }

    /// `Map.toList <$> useTC stLocalBuiltins`: the half `iBuiltin` records.
    ///
    /// Read by [`crate::serialise::builtins`], which writes the local half and
    /// nothing else, for the reason [`BuiltinThings`]'s own doc gives: upstream
    /// serialises `local` and merges it into the importer's `imported`.
    ///
    /// The order is an `FxHashMap`'s, i.e. arbitrary; the one caller sorts.
    pub fn local_bindings(&self) -> impl Iterator<Item = (SomeBuiltin, &Builtin)> {
        self.local.iter().map(|(k, v)| (*k, v))
    }

    /// ``stImportedBuiltins `modifyTCLens` Map.unionWith unionBuiltin``: the
    /// `Interaction/Imports.hs` merge of an imported interface's builtins.
    pub fn merge_imported(&mut self, other: &BuiltinThings) {
        for (k, v) in &other.local {
            match self.imported.remove(k) {
                Some(old) => {
                    self.imported.insert(*k, union_builtin(old, v.clone()));
                }
                None => {
                    self.imported.insert(*k, v.clone());
                }
            }
        }
    }

    /// How many bindings there are, local and imported.
    #[must_use]
    pub fn len(&self) -> usize {
        self.local.len() + self.imported.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.local.is_empty() && self.imported.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* HasBuiltins                                                                */
/* -------------------------------------------------------------------------- */

/// `class HasBuiltins m`.
///
/// Upstream the class exists so that `ReduceM`, `TCM`, `BuiltinAccess` and a
/// dozen transformer stacks can all reach the table.  Here there are two
/// implementors and no transformers: [`TCState`], which is upstream's
/// `BuiltinAccess` — a pure reader over a constant state, so `runBuiltinAccess`
/// is just calling the method — and [`Tc`], which is `TCM`.
///
/// A trait rather than a free function because a lookup needs the arena to
/// decode the stored term, and `&TCState` and `&Tc` reach it by different
/// paths.
pub trait HasBuiltins {
    /// `getBuiltinThing`.
    fn get_builtin_thing(&self, b: SomeBuiltin) -> Option<Builtin>;

    /// The arena, for decoding the term a binding holds.
    fn builtin_terms(&self) -> &Terms;
}

impl HasBuiltins for TCState {
    fn get_builtin_thing(&self, b: SomeBuiltin) -> Option<Builtin> {
        self.builtins().get(b)
    }
    fn builtin_terms(&self) -> &Terms {
        &self.terms
    }
}

impl HasBuiltins for Tc<'_> {
    fn get_builtin_thing(&self, b: SomeBuiltin) -> Option<Builtin> {
        self.st.get_builtin_thing(b)
    }
    fn builtin_terms(&self) -> &Terms {
        &self.st.terms
    }
}

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// The four `TypeError` constructors this module raises, until they are
/// variants of [`TypeError`] proper; see the module's deviation note.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BuiltinError {
    /// `NoBindingForBuiltin`.
    NoBindingForBuiltin(BuiltinId),
    /// `NoSuchPrimitiveFunction`.
    NoSuchPrimitiveFunction(PrimitiveId),
    /// `DuplicateBuiltinBinding`.
    DuplicateBuiltinBinding(BuiltinId),
    /// `DuplicatePrimitiveBinding`.
    DuplicatePrimitiveBinding(PrimitiveId),
}

impl BuiltinError {
    /// The upstream constructor name, which the `ErrorName`-keyed message
    /// catalogue keys on.
    #[must_use]
    pub fn error_name(&self) -> &'static str {
        match self {
            BuiltinError::NoBindingForBuiltin(_) => "NoBindingForBuiltin",
            BuiltinError::NoSuchPrimitiveFunction(_) => "NoSuchPrimitiveFunction",
            BuiltinError::DuplicateBuiltinBinding(_) => "DuplicateBuiltinBinding",
            BuiltinError::DuplicatePrimitiveBinding(_) => "DuplicatePrimitiveBinding",
        }
    }
}

impl std::fmt::Display for BuiltinError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BuiltinError::NoBindingForBuiltin(b) => {
                write!(f, "No binding for builtin thing {}", b.get_builtin_id())
            }
            BuiltinError::NoSuchPrimitiveFunction(p) => {
                write!(
                    f,
                    "There is no primitive function called {}",
                    p.get_builtin_id()
                )
            }
            BuiltinError::DuplicateBuiltinBinding(b) => {
                write!(
                    f,
                    "Duplicate binding for built-in thing {}",
                    b.get_builtin_id()
                )
            }
            BuiltinError::DuplicatePrimitiveBinding(p) => {
                write!(
                    f,
                    "Duplicate binding for primitive thing {}",
                    p.get_builtin_id()
                )
            }
        }
    }
}

impl From<BuiltinError> for TCErr {
    fn from(e: BuiltinError) -> TCErr {
        TCErr::TypeError(Box::new(TypeErrorData {
            call: None,
            range: RangeId::NONE,
            context: ContextId::EMPTY,
            checkpoint: CheckpointId::ROOT,
            site: 0,
            kind: TypeError::GenericError(format!("{}: {e}", e.error_name()).into_boxed_str()),
        }))
    }
}

fn err<T>(e: BuiltinError) -> TCM<T> {
    Err(TCErr::from(e))
}

/* -------------------------------------------------------------------------- */
/* Lookup                                                                     */
/* -------------------------------------------------------------------------- */

/// `getBuiltin'`: `None` if the builtin is unbound, or is bound to a `Prim`.
///
/// Upstream `killRange`s the term on the way out.  Terms here carry no ranges
/// (`syntax_internal` dropped them from the internal syntax), so there is
/// nothing to kill.
#[must_use]
pub fn get_builtin(m: &impl HasBuiltins, x: BuiltinId) -> Option<TermId> {
    match m.get_builtin_thing(SomeBuiltin::BuiltinName(x))? {
        Builtin::Builtin(t) => Some(t.get()),
        Builtin::Prim(_) | Builtin::BuiltinRewriteRelations(_) => None,
    }
}

/// `getBuiltin`: the erroring variant.
pub fn get_builtin_(m: &impl HasBuiltins, x: BuiltinId) -> TCM<TermId> {
    match get_builtin(m, x) {
        Some(t) => Ok(t),
        None => err(BuiltinError::NoBindingForBuiltin(x)),
    }
}

/// `getPrimitive'`: `None` if the primitive is unbound, or is bound to a
/// `Builtin`.
#[must_use]
pub fn get_primitive(m: &impl HasBuiltins, x: PrimitiveId) -> Option<PrimFun> {
    match m.get_builtin_thing(SomeBuiltin::PrimitiveName(x))? {
        Builtin::Prim(pf) => Some(pf),
        Builtin::Builtin(_) | Builtin::BuiltinRewriteRelations(_) => None,
    }
}

/// `getPrimitive`: the erroring variant.
pub fn get_primitive_(m: &impl HasBuiltins, x: PrimitiveId) -> TCM<PrimFun> {
    match get_primitive(m, x) {
        Some(pf) => Ok(pf),
        None => err(BuiltinError::NoSuchPrimitiveFunction(x)),
    }
}

/// `getPrimitiveName'`.
#[must_use]
pub fn get_primitive_name(m: &impl HasBuiltins, x: PrimitiveId) -> Option<QNameId> {
    get_primitive(m, x).map(|pf| pf.name)
}

/// `getBuiltinName'`.
///
/// The binding is a *term*, typically `Def f []` or `Con c []` but possibly
/// wrapped in the implicit lambdas that make the builtin universe-polymorphic;
/// [`get_prim_name`] peels those off.
#[must_use]
pub fn get_builtin_name(m: &impl HasBuiltins, x: BuiltinId) -> Option<QNameId> {
    let t = get_builtin(m, x)?;
    get_prim_name(m.builtin_terms(), t)
}

/// `getBuiltinName_`: the erroring variant.
pub fn get_builtin_name_(m: &impl HasBuiltins, x: BuiltinId) -> TCM<QNameId> {
    match get_builtin_name(m, x) {
        Some(q) => Ok(q),
        None => err(BuiltinError::NoBindingForBuiltin(x)),
    }
}

/// `getPrimName`: the name a builtin's binding term names.
///
/// > Don't know why up to 2 hidden lambdas need to be stripped, but I left the
/// > code in place.
///
/// Upstream's `lamV` recurses; this is the same function as a loop, because its
/// depth follows the term rather than the source.  Upstream `__IMPOSSIBLE__`s
/// on anything else; returning `None` lets the caller choose, and
/// `get_builtin_name_` turns it into the error upstream would raise anyway.
#[must_use]
pub fn get_prim_name(terms: &Terms, t: TermId) -> Option<QNameId> {
    let mut t = t;
    loop {
        match terms.term(t) {
            Term::Lam(_, b) => t = b.body,
            Term::Pi(_, b) => t = b.body.term,
            Term::Def(q, _) => return Some(q),
            Term::Con(c, _, _) => return Some(terms.con_head(c).name),
            // `(_, Var 0 [Proj _ l]) -> l`: a builtin bound to a record field.
            Term::Var(0, _) => {
                return match terms.spine(t) {
                    [Elim::Proj(_, l)] => Some(*l),
                    _ => None,
                }
            }
            _ => return None,
        }
    }
}

/// `getPrimitiveTerm'`.
pub fn get_primitive_term(tc: &mut Tc<'_>, x: PrimitiveId) -> Option<TermId> {
    let q = get_primitive_name(tc.st, x)?;
    Some(tc.st.terms.def(Tier::Persistent, q, &[]))
}

/// `getPrimitiveTerm`: the erroring variant.
pub fn get_primitive_term_(tc: &mut Tc<'_>, x: PrimitiveId) -> TCM<TermId> {
    let pf = get_primitive_(tc.st, x)?;
    Ok(tc.st.terms.def(Tier::Persistent, pf.name, &[]))
}

/// `getTerm'`: works for either flavour of builtin.
pub fn get_term(tc: &mut Tc<'_>, x: impl IsBuiltin) -> Option<TermId> {
    match x.some_builtin() {
        SomeBuiltin::BuiltinName(b) => get_builtin(tc.st, b),
        SomeBuiltin::PrimitiveName(p) => get_primitive_term(tc, p),
    }
}

/// `getTerm use name`: the erroring variant.  `use` describes how the name is
/// used, for the sake of the message.  Upstream throws
/// `ImpMissingDefinitions`, i.e. an `__IMPOSSIBLE__` with an explanation.
pub fn get_term_(tc: &mut Tc<'_>, use_: &str, x: impl IsBuiltin) -> TCM<TermId> {
    let id = x.get_builtin_id();
    match get_term(tc, x) {
        Some(t) => Ok(t),
        None => Err(TCErr::TypeError(Box::new(TypeErrorData {
            call: tc.env.call.clone(),
            range: tc.error_cold_range(),
            context: ContextId::EMPTY,
            checkpoint: tc.env.current_checkpoint,
            site: 0,
            kind: TypeError::GenericError(
                format!("The {use_} requires {id} to be defined").into_boxed_str(),
            ),
        }))),
    }
}

/// `getName'`: works for either flavour of builtin.
#[must_use]
pub fn get_name(m: &impl HasBuiltins, x: impl IsBuiltin) -> Option<QNameId> {
    match x.some_builtin() {
        SomeBuiltin::BuiltinName(b) => get_builtin_name(m, b),
        SomeBuiltin::PrimitiveName(p) => get_primitive_name(m, p),
    }
}

/// `isPrimitive`.
#[must_use]
pub fn is_primitive(m: &impl HasBuiltins, n: PrimitiveId, q: QNameId) -> bool {
    get_primitive_name(m, n) == Some(q)
}

/// `getBuiltinRewriteRelations'`: the registered rewrite relation symbols, if
/// any.
#[must_use]
pub fn get_builtin_rewrite_relations(m: &impl HasBuiltins) -> Option<BTreeSet<QNameId>> {
    match m.get_builtin_thing(SomeBuiltin::BuiltinName(BuiltinId::BuiltinRewrite))? {
        Builtin::BuiltinRewriteRelations(xs) => Some(xs),
        // Upstream `__IMPOSSIBLE__`s: a `REWRITE` key is only ever written by
        // `bind_builtin_rewrite_relation`, which only ever writes that variant.
        Builtin::Builtin(_) | Builtin::Prim(_) => None,
    }
}

/// `getBuiltinRewriteRelations`: the erroring variant.
pub fn get_builtin_rewrite_relations_(m: &impl HasBuiltins) -> TCM<BTreeSet<QNameId>> {
    match get_builtin_rewrite_relations(m) {
        Some(xs) => Ok(xs),
        None => err(BuiltinError::NoBindingForBuiltin(BuiltinId::BuiltinRewrite)),
    }
}

/// `constrainedPrims`: the primitives whose type checking generates
/// constraints.
pub const CONSTRAINED_PRIMS: &[PrimitiveId] = &[
    PrimitiveId::PrimPOr,
    PrimitiveId::PrimComp,
    PrimitiveId::PrimHComp,
    PrimitiveId::PrimTrans,
    PrimitiveId::Prim_glue,
    PrimitiveId::Prim_glueU,
];

/// `getNameOfConstrained`.
pub fn get_name_of_constrained(m: &impl HasBuiltins, s: PrimitiveId) -> TCM<Option<QNameId>> {
    if !CONSTRAINED_PRIMS.contains(&s) {
        return crate::monad::base::impossible();
    }
    Ok(get_primitive_name(m, s))
}

/* -------------------------------------------------------------------------- */
/* Binding, and the registries it wakes                                       */
/* -------------------------------------------------------------------------- */

/// `bindBuiltinName`: what a `{-# BUILTIN b x #-}` pragma does.
///
/// Re-derives the nat and cubical registries afterwards, which is what makes
/// [`crate::reduce`]'s and [`crate::conversion::cubical`]'s dormant rules fire;
/// see the module header.
pub fn bind_builtin_name(tc: &mut Tc<'_>, b: BuiltinId, x: TermId) -> TCM<()> {
    let key = SomeBuiltin::BuiltinName(b);
    match tc.st.get_builtin_thing(key) {
        Some(Builtin::Builtin(_)) => return err(BuiltinError::DuplicateBuiltinBinding(b)),
        // `Just Prim{} -> __IMPOSSIBLE__`: the string table partitions the two
        // namespaces, so a `BuiltinName` key can never hold a `Prim`.
        Some(Builtin::Prim(_) | Builtin::BuiltinRewriteRelations(_)) => {
            return crate::monad::base::impossible()
        }
        None => {}
    }
    // A pragma's right-hand side arrives from the scope checker, which works in
    // the scratch tier; storing that handle would leak a scratch id.
    let x = tc.st.terms.promote(x);
    tc.st.builtins_mut().insert_local(key, Builtin::Builtin(x));
    refresh_derived_registries(tc.st);
    Ok(())
}

/// `bindPrimitive`: what a `primitive` block does.
pub fn bind_primitive(tc: &mut Tc<'_>, b: PrimitiveId, pf: PrimFun) -> TCM<()> {
    let key = SomeBuiltin::PrimitiveName(b);
    match tc.st.get_builtin_thing(key) {
        Some(Builtin::Builtin(_)) => return err(BuiltinError::NoSuchPrimitiveFunction(b)),
        Some(Builtin::Prim(_)) => return err(BuiltinError::DuplicatePrimitiveBinding(b)),
        Some(Builtin::BuiltinRewriteRelations(_)) => return crate::monad::base::impossible(),
        None => {}
    }
    tc.st.builtins_mut().insert_local(key, Builtin::Prim(pf));
    refresh_derived_registries(tc.st);
    Ok(())
}

/// `bindBuiltinRewriteRelation`: add one (more) relation symbol.
pub fn bind_builtin_rewrite_relation(tc: &mut Tc<'_>, x: QNameId) {
    let mut s = BTreeSet::new();
    s.insert(x);
    tc.st.builtins_mut().insert_local_with_union(
        SomeBuiltin::BuiltinName(BuiltinId::BuiltinRewrite),
        Builtin::BuiltinRewriteRelations(s),
    );
}

/// `setBuiltinThings`.
pub fn set_builtin_things(tc: &mut Tc<'_>, m: FxHashMap<SomeBuiltin, Builtin>) {
    tc.st.builtins_mut().set_local(m);
    refresh_derived_registries(tc.st);
}

/// Merge an imported interface's builtins, `Interaction/Imports.hs` style.
pub fn merge_imported_builtins(tc: &mut Tc<'_>, other: &BuiltinThings) {
    tc.st.builtins_mut().merge_imported(other);
    refresh_derived_registries(tc.st);
}

/// Re-derive the caches that other passes read instead of consulting this table
/// on every step.
///
/// **This function is the point of the module.**  Both registries predate it
/// and had no writer outside a test:
///
/// * [`TCState::set_nat_constructors`] switches on the literal/constructor
///   duality in [`crate::reduce`] and `constructorForm` in
///   [`crate::conversion::atom`].
/// * [`TCState::set_cubical_names`] switches on the whole interval lattice in
///   [`crate::conversion::cubical`].
///
/// They are caches rather than the table itself for two reasons: the
/// evaluator's inner loop must not do a hash lookup per constructor match, and
/// `i0`/`i1` are constructors whose `QName` a `Defn::Primitive` scan would never
/// find.
///
/// Any change bumps the reduce generation, so that a term which was *stuck*
/// under the old table is re-reduced under the new one rather than served from
/// the whnf memo.  (`set_nat_constructors` bumps on its own; the cubical half
/// does not, hence the explicit bump.)
pub fn refresh_derived_registries(st: &mut TCState) {
    // `zero` and `suc` are only useful together: a `suc` branch with no `zero`
    // branch cannot decide a literal, and `set_nat_constructors` takes both.
    if let (Some(z), Some(s)) = (
        get_builtin_name(st, BuiltinId::BuiltinZero),
        get_builtin_name(st, BuiltinId::BuiltinSuc),
    ) {
        if st.reduce_cache_mut().nat_constructors() != Some((z, s)) {
            st.set_nat_constructors(z, s);
        }
    }

    let cubical = CubicalNames {
        izero: get_builtin_name(st, BuiltinId::BuiltinIZero),
        ione: get_builtin_name(st, BuiltinId::BuiltinIOne),
        imin: get_primitive_name(st, PrimitiveId::PrimIMin),
        imax: get_primitive_name(st, PrimitiveId::PrimIMax),
        ineg: get_primitive_name(st, PrimitiveId::PrimINeg),
        interval: get_builtin_name(st, BuiltinId::BuiltinInterval),
        is_one: get_builtin_name(st, BuiltinId::BuiltinIsOne),
    };
    if cubical != st.cubical_names() {
        st.set_cubical_names(cubical);
        st.bump_reduce_generation();
    }
}

/* -------------------------------------------------------------------------- */
/* constructorForm                                                            */
/* -------------------------------------------------------------------------- */

/// `constructorForm'`: rewrite a natural-number literal to `zero`/`suc _`.
///
/// Returns the term unchanged when it is not a `LitNat`, when the literal is
/// negative, or when the builtins are unbound — all three are upstream's
/// behaviour (the last is upstream's `__IMPOSSIBLE__`, which
/// [`constructor_form`] never reaches because it only calls this on a `Lit`).
pub fn constructor_form_with(
    tc: &mut Tc<'_>,
    zero: Option<TermId>,
    suc: Option<TermId>,
    v: TermId,
) -> TermId {
    let Term::Lit(l) = tc.st.terms.view(v) else {
        return v;
    };
    let Literal::LitNat(n) = tc.st.terms.literal(l).into_owned() else {
        return v;
    };
    let zero_big = BigInt::from(0u32);
    if n == zero_big {
        return zero.unwrap_or(v);
    }
    if n < zero_big {
        return v;
    }
    let Some(suc) = suc else { return v };
    let lid = tc
        .st
        .terms
        .intern_literal(Literal::LitNat(n - BigInt::from(1u32)));
    let arg = tc.st.terms.lit(Tier::Scratch, lid);
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        suc,
        &[Elim::Apply(info, arg)],
    )
}

/// `constructorForm`.
pub fn constructor_form(tc: &mut Tc<'_>, v: TermId) -> TermId {
    // Upstream passes the builtins lazily so that they are not looked up when
    // `v` is not a `LitNat`.  Two hash lookups are not worth a closure, but the
    // early return is free and is the same saving.
    if !matches!(tc.st.terms.view(v), Term::Lit(_)) {
        return v;
    }
    let zero = get_builtin(tc.st, BuiltinId::BuiltinZero);
    let suc = get_builtin(tc.st, BuiltinId::BuiltinSuc);
    constructor_form_with(tc, zero, suc, v)
}

/* -------------------------------------------------------------------------- */
/* litType                                                                    */
/* -------------------------------------------------------------------------- */

/// `litType`: the type of a literal.
///
/// > If Agda is changed so that the type of a literal can belong to an
/// > inductive family (with at least one index), then the implementation of
/// > `split'` in `Agda.TypeChecking.Coverage` should be changed.
pub fn lit_type(tc: &mut Tc<'_>, l: &Literal) -> TCM<Type> {
    let b = match l {
        Literal::LitNat(n) => {
            // Forcing these is the point of the case: a `LitNat` needs `zero`,
            // and a positive one needs `suc`, to have a normal form at all.
            get_builtin_(tc.st, BuiltinId::BuiltinZero)?;
            if *n > BigInt::from(0u32) {
                get_builtin_(tc.st, BuiltinId::BuiltinSuc)?;
            }
            BuiltinId::BuiltinNat
        }
        Literal::LitWord64(_) => BuiltinId::BuiltinWord64,
        Literal::LitFloat(_) => BuiltinId::BuiltinFloat,
        Literal::LitChar(_) => BuiltinId::BuiltinChar,
        Literal::LitString(_) => BuiltinId::BuiltinString,
        Literal::LitQName(_) => BuiltinId::BuiltinQName,
        Literal::LitMeta(_) => BuiltinId::BuiltinAgdaMeta,
    };
    let t = get_builtin_(tc.st, b)?;
    // `el t = El (mkType 0) t`.
    let sort = set0(tc);
    Ok(Type { sort, term: t })
}

fn set0(tc: &mut Tc<'_>) -> SortId {
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0)
}

/* -------------------------------------------------------------------------- */
/* Kits                                                                       */
/* -------------------------------------------------------------------------- */

/// `CoinductionKit`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CoinductionKit {
    /// `nameOfInf`.
    pub inf: QNameId,
    /// `nameOfSharp`.
    pub sharp: QNameId,
    /// `nameOfFlat`.
    pub flat: QNameId,
}

/// `coinductionKit'`: the erroring variant.
pub fn coinduction_kit_(m: &impl HasBuiltins) -> TCM<CoinductionKit> {
    Ok(CoinductionKit {
        inf: get_builtin_name_(m, BuiltinId::BuiltinInf)?,
        sharp: get_builtin_name_(m, BuiltinId::BuiltinSharp)?,
        flat: get_builtin_name_(m, BuiltinId::BuiltinFlat)?,
    })
}

/// `coinductionKit`.
#[must_use]
pub fn coinduction_kit(m: &impl HasBuiltins) -> Option<CoinductionKit> {
    coinduction_kit_(m).ok()
}

/// `SortKit`: the names of the six universe constants.
///
/// Six names rather than upstream's two closures; see the module's deviation
/// note.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SortKit {
    pub prop: QNameId,
    pub set: QNameId,
    pub sset: QNameId,
    pub propomega: QNameId,
    pub setomega: QNameId,
    pub ssetomega: QNameId,
}

impl SortKit {
    /// `mkSortKit`.
    #[must_use]
    pub fn new(
        prop: QNameId,
        set: QNameId,
        sset: QNameId,
        propomega: QNameId,
        setomega: QNameId,
        ssetomega: QNameId,
    ) -> SortKit {
        SortKit {
            prop,
            set,
            sset,
            propomega,
            setomega,
            ssetomega,
        }
    }

    /// `nameOfUniv`.  Total, as upstream's `curry $ \case` is.
    #[must_use]
    pub fn name_of_univ(self, size: UnivSize, u: Univ) -> QNameId {
        match (size, u) {
            (UnivSize::USmall, Univ::UProp) => self.prop,
            (UnivSize::USmall, Univ::UType) => self.set,
            (UnivSize::USmall, Univ::USSet) => self.sset,
            (UnivSize::ULarge, Univ::UProp) => self.propomega,
            (UnivSize::ULarge, Univ::UType) => self.setomega,
            (UnivSize::ULarge, Univ::USSet) => self.ssetomega,
        }
    }

    /// `isNameOfUniv`.  The guard order is upstream's, and it matters: if two of
    /// the six happen to be bound to the same name, the first wins.
    #[must_use]
    pub fn is_name_of_univ(self, x: QNameId) -> Option<(UnivSize, Univ)> {
        if x == self.prop {
            Some((UnivSize::USmall, Univ::UProp))
        } else if x == self.set {
            Some((UnivSize::USmall, Univ::UType))
        } else if x == self.sset {
            Some((UnivSize::USmall, Univ::USSet))
        } else if x == self.propomega {
            Some((UnivSize::ULarge, Univ::UProp))
        } else if x == self.setomega {
            Some((UnivSize::ULarge, Univ::UType))
        } else if x == self.ssetomega {
            Some((UnivSize::ULarge, Univ::USSet))
        } else {
            None
        }
    }
}

/// `sortKit`: raises rather than exploding, for the `--no-load-primitives`
/// case.
pub fn sort_kit(m: &impl HasBuiltins) -> TCM<SortKit> {
    Ok(SortKit::new(
        get_builtin_name_(m, BuiltinId::BuiltinProp)?,
        get_builtin_name_(m, BuiltinId::BuiltinSet)?,
        get_builtin_name_(m, BuiltinId::BuiltinStrictSet)?,
        get_builtin_name_(m, BuiltinId::BuiltinPropOmega)?,
        get_builtin_name_(m, BuiltinId::BuiltinSetOmega)?,
        get_builtin_name_(m, BuiltinId::BuiltinSSetOmega)?,
    ))
}

/// `infallibleSortKit`: for contexts that cannot fail, i.e. after type checking,
/// when the primitive sorts are known to be bound.
///
/// Upstream `__IMPOSSIBLE__`s on an unbound sort.  This returns `None`, which a
/// caller may turn into `impossible()` at its own call site — where
/// `#[track_caller]` gives a location worth printing.
#[must_use]
pub fn infallible_sort_kit(m: &impl HasBuiltins) -> Option<SortKit> {
    sort_kit(m).ok()
}

/// `LevelKit` (from `Agda.TypeChecking.Level`; see the module's deviation note).
///
/// Upstream also stores `lvlType`/`lvlZero` as `Term`s and `lvlSuc`/`lvlMax` as
/// closures.  All four are `Def name []` applied to the arguments, so the four
/// names determine them; the methods rebuild them on demand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LevelKit {
    /// `typeName`: `Agda.Primitive.Level`.
    pub type_name: QNameId,
    /// `sucName`.
    pub suc_name: QNameId,
    /// `maxName`.
    pub max_name: QNameId,
    /// `zeroName`.
    pub zero_name: QNameId,
}

impl LevelKit {
    /// `lvlType`.
    pub fn level_term(self, terms: &mut Terms) -> TermId {
        terms.def(Tier::Persistent, self.type_name, &[])
    }
    /// `lvlZero`.
    pub fn zero(self, terms: &mut Terms) -> TermId {
        terms.def(Tier::Persistent, self.zero_name, &[])
    }
    /// `lvlSuc`.
    pub fn suc(self, terms: &mut Terms, a: TermId) -> TermId {
        let info = terms.intern_arg_info(agda_syntax::common::default_arg_info());
        terms.def(Tier::Scratch, self.suc_name, &[Elim::Apply(info, a)])
    }
    /// `lvlMax`.
    pub fn max(self, terms: &mut Terms, a: TermId, b: TermId) -> TermId {
        let info = terms.intern_arg_info(agda_syntax::common::default_arg_info());
        terms.def(
            Tier::Scratch,
            self.max_name,
            &[Elim::Apply(info, a), Elim::Apply(info, b)],
        )
    }
}

/// `builtinLevelKit`: `None` if any of the four names is unbound.
#[must_use]
pub fn builtin_level_kit(m: &impl HasBuiltins) -> Option<LevelKit> {
    Some(LevelKit {
        type_name: get_builtin_name(m, BuiltinId::BuiltinLevel)?,
        zero_name: get_builtin_name(m, BuiltinId::BuiltinLevelZero)?,
        suc_name: get_builtin_name(m, BuiltinId::BuiltinLevelSuc)?,
        max_name: get_builtin_name(m, BuiltinId::BuiltinLevelMax)?,
    })
}

/// `requireLevels`: the erroring variant.
///
/// > It seems superfluous to require all level builtins here, but since we are
/// > in `MonadTCError` here, this is our chance to make sure that all level
/// > builtins are defined.  Otherwise, we might run into an `__IMPOSSIBLE__`
/// > later.
pub fn require_levels(m: &impl HasBuiltins) -> TCM<LevelKit> {
    Ok(LevelKit {
        type_name: get_builtin_name_(m, BuiltinId::BuiltinLevel)?,
        zero_name: get_builtin_name_(m, BuiltinId::BuiltinLevelZero)?,
        suc_name: get_builtin_name_(m, BuiltinId::BuiltinLevelSuc)?,
        max_name: get_builtin_name_(m, BuiltinId::BuiltinLevelMax)?,
    })
}

/// `haveLevels`: is the level kit fully available?
#[must_use]
pub fn have_levels(m: &impl HasBuiltins) -> bool {
    const LEVEL_BUILTINS: &[BuiltinId] = &[
        BuiltinId::BuiltinLevelUniv,
        BuiltinId::BuiltinLevel,
        BuiltinId::BuiltinLevelZero,
        BuiltinId::BuiltinLevelSuc,
        BuiltinId::BuiltinLevelMax,
    ];
    LEVEL_BUILTINS.iter().all(|b| get_builtin(m, *b).is_some())
}

/// `levelType'`: `El LevelUniv <$> getBuiltin' builtinLevel`, i.e. the real
/// `Agda.Primitive.Level`.
///
/// [`crate::conversion::levels`] carries a `Set₀` stand-in with a note saying it
/// is waiting for exactly this ("upstream asks the builtin table (`levelType'`)
/// and gets the real `Agda.Primitive.Level`").  Once a caller binds
/// `BUILTIN LEVEL` this answers, and the stand-in can be replaced by a call
/// here with a fall-back for the unbound case.
pub fn level_type_(tc: &mut Tc<'_>) -> Option<Type> {
    let term = get_builtin(tc.st, BuiltinId::BuiltinLevel)?;
    let sort = tc
        .st
        .terms
        .nullary_sort(Tier::Persistent, NodeTag::LevelUniv);
    Some(Type { sort, term })
}

/// `levelType`: aborts if *any* of the level builtins is undefined.
pub fn level_type(tc: &mut Tc<'_>) -> TCM<Type> {
    let kit = require_levels(tc.st)?;
    let term = kit.level_term(&mut tc.st.terms);
    let sort = tc
        .st
        .terms
        .nullary_sort(Tier::Persistent, NodeTag::LevelUniv);
    Ok(Type { sort, term })
}

/// `isLevelType`: is the type `Level`?  Reduces its argument, as upstream does.
pub fn is_level_type(tc: &mut Tc<'_>, a: Type) -> TCM<bool> {
    let b = crate::reduce::whnf(tc, a.term)?;
    let v = *b.value();
    match tc.st.terms.view(v) {
        Term::Def(f, es) if es.is_empty() => {
            Ok(get_builtin_name(tc.st, BuiltinId::BuiltinLevel) == Some(f))
        }
        _ => Ok(false),
    }
}

/* -------------------------------------------------------------------------- */
/* Path and equality views                                                    */
/* -------------------------------------------------------------------------- */

/// One `Arg Term` of a view, as the arena spells it.
///
/// Upstream's `Arg Term` is an `ArgInfo` plus a `Term`.  A spine slot is an
/// *interned* [`ArgInfoId`] plus a [`TermId`], and re-inflating the `ArgInfo`
/// only to store it again would throw the interning away.
pub type ArgTerm = (ArgInfoId, TermId);

/// `PathView` (from `Agda.Syntax.Internal`; see the module's deviation note).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathView {
    PathType {
        /// `pathSort`.
        sort: SortId,
        /// `pathName`: builtin `PATH`.
        name: QNameId,
        /// `pathLevel`, hidden.
        level: ArgTerm,
        /// `pathType`, hidden.
        ty: ArgTerm,
        /// `pathLhs`.
        lhs: ArgTerm,
        /// `pathRhs`.
        rhs: ArgTerm,
    },
    /// Reduced, and not a path.
    OType(Type),
}

impl PathView {
    /// `isPathType`.
    #[must_use]
    pub fn is_path_type(&self) -> bool {
        matches!(self, PathView::PathType { .. })
    }
}

/// `pathView'`.  **Precondition: the type is reduced.**
///
/// A non-dependent `Path` is presented as the `PathP` it abbreviates, by
/// wrapping its type argument in a constant lambda — which is why the view needs
/// `PATHP` to be bound even to recognise a `PATH`.  That is upstream's
/// `Just path <- mpathp` guard, and it is easy to misread as a typo.
pub fn path_view(tc: &mut Tc<'_>, t0: Type) -> PathView {
    let mpath = get_builtin_name(tc.st, BuiltinId::BuiltinPath);
    let mpathp = get_builtin_name(tc.st, BuiltinId::BuiltinPathP);
    let Term::Def(q, _) = tc.st.terms.view(t0.term) else {
        return PathView::OType(t0);
    };
    if Some(q) != mpath && Some(q) != mpathp {
        return PathView::OType(t0);
    }
    let Some(pathp) = mpathp else {
        return PathView::OType(t0);
    };
    let es: Vec<Elim> = tc.st.terms.spine(t0.term).to_vec();
    let [Elim::Apply(li, level), Elim::Apply(ti, typ), Elim::Apply(hi, lhs), Elim::Apply(ri, rhs)] =
        es[..]
    else {
        return PathView::OType(t0);
    };
    // `Path` takes a type where `PathP` takes a line, so lift it:
    // `lam_i = Lam defaultArgInfo . NoAbs "_"`.
    let typ = if Some(q) == mpath {
        let info = tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        tc.st.terms.lam(
            Tier::Scratch,
            info,
            Abs::no_abs(agda_utils::intern("_"), typ),
        )
    } else {
        typ
    };
    PathView::PathType {
        sort: t0.sort,
        name: pathp,
        level: (li, level),
        ty: (ti, typ),
        lhs: (hi, lhs),
        rhs: (ri, rhs),
    }
}

/// `boldPathView`: take any four-argument `Def` for a path.  For call sites
/// where the head is already known to be one.
#[must_use]
pub fn bold_path_view(terms: &Terms, t0: Type) -> PathView {
    let Term::Def(q, _) = terms.term(t0.term) else {
        return PathView::OType(t0);
    };
    match terms.spine(t0.term) {
        [Elim::Apply(li, level), Elim::Apply(ti, typ), Elim::Apply(hi, lhs), Elim::Apply(ri, rhs)] => {
            PathView::PathType {
                sort: t0.sort,
                name: q,
                level: (*li, *level),
                ty: (*ti, *typ),
                lhs: (*hi, *lhs),
                rhs: (*ri, *rhs),
            }
        }
        _ => PathView::OType(t0),
    }
}

/// `pathUnview`.  **Postcondition: the type is reduced.**
pub fn path_unview(tc: &mut Tc<'_>, v: PathView) -> Type {
    match v {
        PathView::OType(t) => t,
        PathView::PathType {
            sort,
            name,
            level,
            ty,
            lhs,
            rhs,
        } => {
            let term = tc.st.terms.def(
                Tier::Scratch,
                name,
                &[
                    Elim::Apply(level.0, level.1),
                    Elim::Apply(ty.0, ty.1),
                    Elim::Apply(lhs.0, lhs.1),
                    Elim::Apply(rhs.0, rhs.1),
                ],
            );
            Type { sort, term }
        }
    }
}

/// `EqualityView` (from `Agda.Syntax.Internal`; see the module's deviation
/// note).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EqualityView {
    /// `EqualityViewType`: a type `u ≡ v`, decomposed.
    EqualityType(Box<EqualityTypeData>),
    /// A reduced type, used as the type of a `with` expression.
    OtherType(Type),
    /// A reduced type, used as the type of the `with`-inspect idiom.
    IdiomType(Type),
}

/// `EqualityTypeData`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EqualityTypeData {
    /// `_eqtRange`: the range of the `rewrite` expression, if any.
    pub range: RangeId,
    /// `_eqtSort`.
    pub sort: SortId,
    /// `_eqtName`: builtin `EQUALITY`.
    pub name: QNameId,
    /// `_eqtParams`: hidden; empty or `Level`.
    pub params: Vec<ArgTerm>,
    /// `_eqtType`: hidden.
    pub ty: ArgTerm,
    /// `_eqtLhs`.
    pub lhs: ArgTerm,
    /// `_eqtRhs`.
    pub rhs: ArgTerm,
}

impl EqualityView {
    /// `isEqualityType`.
    #[must_use]
    pub fn is_equality_type(&self) -> bool {
        matches!(self, EqualityView::EqualityType(_))
    }
}

/// `primEqualityName`: the name of the equality type.
///
/// > Don't know why up to 2 hidden lambdas need to be stripped, but I left the
/// > code in place.  Maybe it was intended that equality could be declared in
/// > three different ways: 1. universe and type polymorphic, 2. type polymorphic
/// > only, 3. monomorphic.
///
/// That stripping is [`get_prim_name`], which [`get_builtin_name_`] already
/// does, so this is one call.
pub fn prim_equality_name(tc: &mut Tc<'_>) -> TCM<QNameId> {
    get_builtin_name_(tc.st, BuiltinId::BuiltinEquality)
}

/// `equalityView`.  **Precondition: the type is reduced.**
pub fn equality_view(tc: &mut Tc<'_>, r: RangeId, t0: Type) -> TCM<EqualityView> {
    let equality = prim_equality_name(tc)?;
    let Term::Def(q, _) = tc.st.terms.view(t0.term) else {
        return Ok(EqualityView::OtherType(t0));
    };
    if q != equality {
        return Ok(EqualityView::OtherType(t0));
    }
    let es: Vec<Elim> = tc.st.terms.spine(t0.term).to_vec();
    // `allApplyElims`: anything else is `__IMPOSSIBLE__` upstream.
    let mut vs: Vec<ArgTerm> = Vec::with_capacity(es.len());
    for e in es {
        match e {
            Elim::Apply(i, t) => vs.push((i, t)),
            Elim::Proj(..) | Elim::IApply(..) => return crate::monad::base::impossible(),
        }
    }
    // `unless (n >= 3) __IMPOSSIBLE__`, then `splitAt (n-3)`.
    if vs.len() < 3 {
        return crate::monad::base::impossible();
    }
    let rhs = vs.pop().expect("checked len >= 3");
    let lhs = vs.pop().expect("checked len >= 3");
    let ty = vs.pop().expect("checked len >= 3");
    Ok(EqualityView::EqualityType(Box::new(EqualityTypeData {
        range: r,
        sort: t0.sort,
        name: equality,
        params: vs,
        ty,
        lhs,
        rhs,
    })))
}

/// `equalityUnview`.  **Postcondition: the type is reduced.**
pub fn equality_unview(tc: &mut Tc<'_>, v: &EqualityView) -> Type {
    match v {
        EqualityView::OtherType(t) | EqualityView::IdiomType(t) => *t,
        EqualityView::EqualityType(d) => {
            let mut es: Vec<Elim> = d.params.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
            es.push(Elim::Apply(d.ty.0, d.ty.1));
            es.push(Elim::Apply(d.lhs.0, d.lhs.1));
            es.push(Elim::Apply(d.rhs.0, d.rhs.1));
            let term = tc.st.terms.def(Tier::Scratch, d.name, &es);
            Type {
                sort: d.sort,
                term,
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The interval                                                               */
/* -------------------------------------------------------------------------- */

/// `intervalSort`: the sort of `I`.
pub fn interval_sort(terms: &mut Terms) -> SortId {
    terms.nullary_sort(Tier::Persistent, NodeTag::IntervalUniv)
}

/// `isIOne`.
#[must_use]
pub fn is_ione(v: IntervalView) -> bool {
    matches!(v, IntervalView::IOne)
}

#[cfg(test)]
mod tests;
