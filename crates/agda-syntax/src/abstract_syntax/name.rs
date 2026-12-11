//! Mirrors `Agda.Syntax.Abstract.Name`.
//!
//! An abstract [`Name`] is what the scope checker turns a concrete name into:
//! a globally unique [`NameId`], the concrete name it was written as, the
//! concrete name it was *defined* as (they differ under renaming `open`s), the
//! range of its defining occurrence, and its fixity.  A [`ModuleName`] is a
//! list of `Name`s, a [`QName`] is a `ModuleName` plus a `Name`, and an
//! [`AmbiguousQName`] is a non-empty collection of `QName`s that share a
//! concrete name.
//!
//! # The identity of a name
//!
//! Two equations drive the whole front end and are reproduced here exactly:
//!
//! * `Name` is compared **by [`NameId`] alone**.  The concrete name, the
//!   binding site and the fixity are all "just for show": renaming a name on
//!   import, or re-parsing a file so that ranges shift, must not change which
//!   entry of the signature it denotes.
//! * `QName` is compared **by its last component alone** — the module prefix
//!   is not looked at, since the last component's `NameId` already determines
//!   the module.  (`ModuleName`, by contrast, has no id of its own and *is*
//!   compared component-wise.)
//!
//! Everything keyed by a name — the signature, the scope, instance tables,
//! `Map QName Definition` — inherits those equations, so changing them would
//! silently change what the type checker looks up.
//!
//! # Deviation from the Haskell original
//!
//! * [`NameId`] is re-exported from [`crate::common`], where upstream's
//!   `Agda.Syntax.Common` defines it; this module keeps the name in scope so
//!   that `abstract_syntax::name::NameId` still resolves.
//! * The van Laarhoven lens classes (`LensQNameName`, `LensAnameName`,
//!   `LensAmodName`, `LensFixity'`, `LensFixity`, `LensInScope`) become
//!   ordinary accessors and `with_`-style setters.  Every upstream use of them
//!   is a plain get or set.
//! * `Null` becomes `Default` (for `empty`) plus an `is_null` method; `Sized`
//!   becomes `len`.
//! * The `Map1` (non-empty `Data.Map`) inside [`AmbiguousQName`] is a sorted
//!   [`List1`]; see that type's docs.
//! * `freshName` and friends live in `Agda.TypeChecking.Monad.Base` upstream,
//!   where they draw from a `MonadFresh NameId`.  They are here as methods of
//!   an explicit [`NameIdSupply`], because the counter is the only part of the
//!   type-checking monad they need and pulling them forward lets this module
//!   be tested on its own.
//! * `Suggest` lives in `Agda.Syntax.Internal` upstream.  The trait is
//!   declared here, next to the `Name` instance, so that `Internal` can add
//!   its `Abs`/`Term` instances later without an orphan-impl problem.
//! * The `IsProjP` instances for `Arg`/`Named`/`Void`, and `namedArgName`,
//!   are *not* here: they need `Arg`, `Named` and `bareNameOf` from
//!   `Agda.Syntax.Common`, and Rust's coherence rules let that module add them
//!   for its own types.  The [`IsProjP`] trait itself is here, as upstream.

use crate::common::{IsInstance, IsInstanceDef, KwRange, ProjOrigin};
use crate::concrete::name::{
    next_name as c_next_name, simple_name, string_name_parts, FreshNameMode, IsNoName,
    LensInScope, Name as CName, NameInScope, NumHoles, QName as CQName,
};
use crate::fixity::{Fixity, Fixity_, LensFixity, LensFixity_};
use crate::position::{fuse_ranges, HasRange, KillRange, Range, SetRange};
use crate::top_level_module_name::boot::ModuleNameHash;
use agda_utils::List1;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

/* -------------------------------------------------------------------------- */
/* NameId                                                                     */
/* -------------------------------------------------------------------------- */

/// The unique identifier of a name; see [`crate::common::NameId`].
///
/// Upstream defines it in `Agda.Syntax.Common`, and so does this port; it is
/// re-exported here because this module is its principal consumer.
pub use crate::common::NameId;

/// A source of fresh [`NameId`]s for one top-level module.
///
/// # Deviation from the Haskell original
///
/// Upstream this is the `stFreshNameId` field of `TCState`, reached through
/// `MonadFresh NameId`.  The state is a single counter, so it is spelled out
/// here and the `fresh*` name constructors of `Agda.TypeChecking.Monad.Base`
/// become its methods; the type checker will own one of these.
#[derive(Clone, Debug)]
pub struct NameIdSupply {
    next: u64,
    module: ModuleNameHash,
}

thread_local! {
    /// For each module a [`NameIdSupply`] was made for in this process (its
    /// scope check from source), the counter from which its numbers may no
    /// longer be upstream's ([`NameIdSupply::mark_unsure`]); `None`: none
    /// known to differ.  See [`name_number_is_upstreams`].
    static NAME_NUMBERS: std::cell::RefCell<std::collections::HashMap<ModuleNameHash, Option<u64>>> =
        Default::default();
}

/// Is `id`'s number the one upstream gives the same name?  A generated name
/// (`with-N`, `-rewriteN`, `-invertN`, `withFunctionName`) is spelled with
/// it, so printing one is only faithful when it is.
///
/// The scope checker's numbers were measured to be upstream's (2026-12,
/// `agda` 2.9.0: the with-function names of every `test/Fail` and
/// `test/Succeed` case with a `with` or `rewrite`), except after what a
/// supply records as [`NameIdSupply::mark_unsure`].  `false` for a module
/// this process did not scope check (one read from an interface), and for
/// the type checker's (odd) numbers.
#[must_use]
pub fn name_number_is_upstreams(id: NameId) -> bool {
    id.0 % 2 == 0
        && NAME_NUMBERS.with(|m| match m.borrow().get(&id.1) {
            Some(None) => true,
            Some(Some(from)) => id.0 < *from,
            None => false,
        })
}

impl NameIdSupply {
    /// A supply minting names for `module_hash`, starting from counter 0.
    pub fn new(module: ModuleNameHash) -> NameIdSupply {
        NAME_NUMBERS.with(|m| m.borrow_mut().insert(module, None));
        NameIdSupply {
            next: 0,
            module,
        }
    }

    /// From the next identifier on, this supply's numbers may differ from
    /// upstream's: something consumed a different number of them than
    /// upstream's `fresh` does (see [`name_number_is_upstreams`]).
    pub fn mark_unsure(&self) {
        NAME_NUMBERS.with(|m| {
            let mut m = m.borrow_mut();
            let e = m.entry(self.module).or_insert(None);
            if e.is_none() {
                *e = Some(self.next);
            }
        });
    }

    /// The top-level module this supply mints for.
    #[must_use]
    pub fn module_hash(&self) -> ModuleNameHash {
        self.module
    }

    /// `fresh`: hand out the next identifier.
    ///
    /// The step is 2, as upstream's (`Monad/Base.hs:1256`):
    ///
    /// ```haskell
    /// instance HasFresh NameId where
    ///   freshLens = stFreshNameId
    ///   -- nextFresh increments the current fresh name by 2 so @NameId@s used
    ///   -- before caching starts do not overlap with the ones used after.
    ///   nextFresh' = succ . succ
    /// ```
    ///
    /// `setTopLevelModule` starts the scope checker at `NameId 0 hash`, and
    /// `cachingStarts` (`Monad/Caching.hs:58`, run unconditionally by
    /// `createInterface` between scope and type checking) restarts it at
    /// `NameId 1 hash`.  So the names this supply mints, the scope checker's,
    /// are exactly upstream's even counters 0, 2, 4, …, which is observable
    /// through `primQNameToWord64s`.  The type checker's names are the odd
    /// ones (`agda_tc::monad::state::TCState::fresh_name_like`).
    pub fn fresh(&mut self) -> NameId {
        let id = NameId::new(self.next, self.module);
        self.next += 2;
        id
    }

    /// `freshName`: a fresh name suggested by `s`, defined at `r`.
    pub fn fresh_name(&mut self, r: Range, s: &str) -> Name {
        let i = self.fresh();
        s.mk_name(r, i)
    }

    /// `freshNoName`: a fresh `_`, defined at `r`.
    pub fn fresh_no_name(&mut self, r: Range) -> Name {
        let i = self.fresh();
        Name::make(
            i,
            CName::NoName {
                range: Range::None,
                id: i,
            },
            r,
            Fixity_::NONE,
            false,
        )
    }

    /// `freshNoName_`.
    pub fn fresh_no_name_(&mut self) -> Name {
        self.fresh_no_name(Range::None)
    }

    /// `freshRecordName`: the invisible record variable `self`, spelled `r`.
    ///
    /// It is flagged with `is_record_name` so that it is never printed or
    /// shown in a context (issue #3584), and it is not in scope, so that the
    /// user cannot refer to it.
    pub fn fresh_record_name(&mut self) -> Name {
        let i = self.fresh();
        Name::make(
            i,
            simple_name("r").set_not_in_scope(),
            Range::None,
            Fixity_::NONE,
            true,
        )
    }
}

/* -------------------------------------------------------------------------- */
/* Name                                                                       */
/* -------------------------------------------------------------------------- */

/// A unique identifier plus a suggestion for a concrete name.
///
/// See the module docs for why `Eq`, `Ord` and `Hash` look only at [`Name::id`].
///
/// # Deviation from the Haskell original
///
/// A shared handle on its [`NameData`], as a Haskell value is: cloning a
/// `Name` copies a pointer, not two concrete names and a range (names are
/// cloned into every scope entry, abstract name and signature key).  Fields
/// read through `Deref`; a write goes through `DerefMut`, which copies the
/// data first if it is shared (`Arc::make_mut`), so no other holder ever sees
/// it.  `Debug` prints the fields exactly as the derived `Debug` of the
/// struct did.
#[derive(Clone)]
pub struct Name(std::sync::Arc<NameData>);

impl std::ops::Deref for Name {
    type Target = NameData;
    #[inline]
    fn deref(&self) -> &NameData {
        &self.0
    }
}

impl std::ops::DerefMut for Name {
    #[inline]
    fn deref_mut(&mut self) -> &mut NameData {
        std::sync::Arc::make_mut(&mut self.0)
    }
}

impl From<NameData> for Name {
    fn from(d: NameData) -> Name {
        Name(std::sync::Arc::new(d))
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Name")
            .field("id", &self.id)
            .field("concrete", &self.concrete)
            .field("canonical", &self.canonical)
            .field("binding_site", &self.binding_site)
            .field("fixity", &self.fixity)
            .field("is_record_name", &self.is_record_name)
            .finish()
    }
}

/// What a [`Name`] holds.
#[derive(Clone, Debug)]
pub struct NameData {
    /// `_nameId`.  The identity of this name; see the module documentation.
    pub id: NameId,
    /// `nameConcrete`: the concrete name used for *this* occurrence.  An
    /// `open ... renaming` can make this differ from [`Name::canonical`].
    pub concrete: CName,
    /// `nameCanonical`: the concrete name in the original definition.
    ///
    /// Needed by `primShowQName`, which must report the name as defined rather
    /// than as locally renamed (issue #4735).
    pub canonical: CName,
    /// `_nameBindingSite`: range of the name in its *defining* occurrence.
    pub binding_site: Range,
    /// `nameFixity`.
    pub fixity: Fixity_,
    /// Is this the name of the invisible record variable `self`?
    ///
    /// Such a name should not be printed or displayed in the context; see
    /// issue #3584.
    pub is_record_name: bool,
}

impl Name {
    /// `makeName`: build a name whose concrete and canonical spellings agree.
    pub fn make(
        id: NameId,
        concrete: CName,
        binding_site: Range,
        fixity: Fixity_,
        is_record_name: bool,
    ) -> Name {
        Name::from(NameData {
            id,
            concrete: concrete.clone(),
            canonical: concrete,
            binding_site,
            fixity,
            is_record_name,
        })
    }

    /// Replace the concrete name by `f` of it (`nameConcrete` over a lens).
    pub fn map_concrete(&mut self, f: impl FnOnce(CName) -> CName) {
        let c = std::mem::replace(&mut self.concrete, CName::empty());
        self.concrete = f(c);
    }

    /// `nameToArgName`: the name as an argument name, for display.
    pub fn to_arg_name(&self) -> String {
        self.concrete.to_raw_name()
    }

    /// `sameRoot`: do the two names agree once numeric suffixes are ignored?
    ///
    /// `x` and `x₃` have the same root; `x` and `y` do not.
    pub fn same_root(&self, other: &Name) -> bool {
        self.concrete.same_root(&other.concrete)
    }

    /// `nextName`: the next version of the concrete name, e.g. `x` to `x₁`.
    ///
    /// The identifier is *not* changed: this is a suggestion for how to print
    /// a name, not a new name.  Panics if the name is a `_`, as upstream's
    /// `__IMPOSSIBLE__` does.
    pub fn next_name(mut self, mode: FreshNameMode) -> Name {
        let c = std::mem::replace(&mut self.concrete, CName::empty());
        self.concrete = c_next_name(mode, c);
        self
    }

    /// `numHoles`: the arity of the name read as a mixfix operator.
    pub fn num_holes(&self) -> usize {
        self.concrete.num_holes()
    }

    /// `null` of the `Null` instance: the name is `_`.
    pub fn is_null(&self) -> bool {
        self.is_no_name()
    }

    /// `qualify_`: promote to a `QName` with no module prefix.
    pub fn qualify_(self) -> QName {
        QName::new(ModuleName::none(), self)
    }

    /// `uglyShowName`: identifier and concrete name, for debugging scoping
    /// problems.
    pub fn ugly_show(&self) -> String {
        format!("({:?}, {:?})", self.id, self.concrete)
    }
}

/// `empty` of the `Null` instance.
impl Default for Name {
    fn default() -> Name {
        Name::from(NameData {
            id: NameId::EMPTY,
            concrete: CName::empty(),
            canonical: CName::empty(),
            binding_site: Range::None,
            fixity: Fixity_::NONE,
            is_record_name: false,
        })
    }
}

/// Only the [`NameId`] matters for the identity of a name; see the module
/// documentation.
impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for Name {}
impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        self.id.cmp(&other.id)
    }
}
impl Hash for Name {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// `Pretty Name`.  Upstream additionally annotates the document with the
/// binding site for jump-to-definition; that is a highlighting annotation and
/// does not change the rendered text.
impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.concrete)
    }
}

impl HasRange for Name {
    fn range(&self) -> Range {
        self.concrete.range()
    }
}

impl SetRange for Name {
    fn set_range(mut self, r: Range) -> Name {
        let c = std::mem::replace(&mut self.concrete, CName::empty());
        self.concrete = c.set_range(r);
        self
    }
}

impl KillRange for Name {
    /// Every range is killed *except* the binding site, which is kept so that
    /// error messages can still point at the definition (issue #2649).
    fn kill_range(self) -> Name {
        let d = std::sync::Arc::unwrap_or_clone(self.0);
        Name::from(NameData {
            id: d.id,
            concrete: d.concrete.kill_range(),
            canonical: d.canonical.kill_range(),
            binding_site: d.binding_site,
            fixity: d.fixity.kill_range(),
            is_record_name: d.is_record_name,
        })
    }
}

/// An abstract name is empty if its concrete name is.
impl IsNoName for Name {
    fn is_no_name(&self) -> bool {
        self.concrete.is_no_name()
    }
}

/// `LensInScope Name`: delegates to the concrete name.
impl LensInScope for Name {
    fn is_in_scope(&self) -> NameInScope {
        self.concrete.is_in_scope()
    }

    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(mut self, f: F) -> Self {
        let c = std::mem::replace(&mut self.concrete, CName::empty());
        self.concrete = c.map_in_scope(f);
        self
    }
}

/// `LensFixity' Name`.
impl LensFixity_ for Name {
    fn fixity_with_notation(&self) -> &Fixity_ {
        &self.fixity
    }

    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_ {
        &mut self.fixity
    }
}

/// `LensFixity Name`, i.e. `lensFixity' . lensFixity`.
impl LensFixity for Name {
    fn fixity(&self) -> &Fixity {
        &self.fixity.fixity
    }

    fn fixity_mut(&mut self) -> &mut Fixity {
        &mut self.fixity.fixity
    }
}

/* -------------------------------------------------------------------------- */
/* Suffix                                                                     */
/* -------------------------------------------------------------------------- */

/// A name suffix.
///
/// # Deviation from the Haskell original
///
/// The payload is an `i64` rather than an arbitrary-precision `Integer`.
/// Suffixes are de Bruijn-ish disambiguation counters produced by
/// [`Name::next_name`]; a run that produced more than `2^63` of them would
/// have exhausted memory long before.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Suffix {
    /// `empty` of the `Null` instance.
    #[default]
    NoSuffix,
    Suffix(i64),
}

impl std::fmt::Display for Suffix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Suffix::NoSuffix => Ok(()),
            Suffix::Suffix(i) => write!(f, "{i}"),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* ModuleName                                                                 */
/* -------------------------------------------------------------------------- */

/// A module name is just a qualified name: a list of [`Name`]s.
///
/// Unlike [`QName`], a `ModuleName` is compared component-wise — it has no
/// identifier of its own.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ModuleName(std::sync::Arc<[Name]>);

impl ModuleName {
    /// `mnameFromList`.
    pub fn from_list(names: Vec<Name>) -> ModuleName {
        ModuleName(names.into())
    }

    /// `mnameFromList1`.
    pub fn from_list1(names: List1<Name>) -> ModuleName {
        ModuleName(names.into_vec().into())
    }

    /// `noModuleName`: the empty module name.
    pub fn none() -> ModuleName {
        ModuleName(std::sync::Arc::from(Vec::new()))
    }

    /// `mnameToList`.
    pub fn to_list(&self) -> &[Name] {
        &self.0
    }

    /// `mnameToList`, consuming the module name.
    pub fn into_list(self) -> Vec<Name> {
        self.0.to_vec()
    }

    /// `mnameToList1`.  Panics on the empty module name, as upstream's
    /// `__IMPOSSIBLE__` does.
    pub fn to_list1(&self) -> List1<Name> {
        List1::from_vec(self.0.to_vec()).expect("mnameToList1: empty module name")
    }

    /// `null` of the `Null` instance.
    pub fn is_null(&self) -> bool {
        self.0.is_empty()
    }

    /// `size`/`natSize` of the `Sized` instance.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Always the negation of [`ModuleName::len`] being zero; present so that
    /// clippy does not ask for it.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// `isAnonymousModuleName`: does the qualification path end in `_`?
    pub fn is_anonymous(&self) -> bool {
        self.0.last().is_some_and(IsNoName::is_no_name)
    }

    /// `mnameToQName`.  Panics on the empty module name.
    pub fn to_qname(&self) -> QName {
        QName::from_list(self.to_list1())
    }

    /// `qualifyM`: append `other` under `self`.
    pub fn qualify_m(self, other: ModuleName) -> ModuleName {
        let mut v = self.0.to_vec();
        v.extend(other.0.iter().cloned());
        ModuleName(v.into())
    }

    /// `commonParentModule`: the longest common prefix of two module names.
    pub fn common_parent(&self, other: &ModuleName) -> ModuleName {
        let n = self
            .0
            .iter()
            .zip(other.0.iter())
            .take_while(|(a, b)| a == b)
            .count();
        ModuleName(self.0[..n].into())
    }

    /// `isLeParentModuleOf`: is `self` a weak parent of `other`?
    pub fn is_le_parent_module_of(&self, other: &ModuleName) -> bool {
        other.0.starts_with(&self.0)
    }

    /// `isLtParentModuleOf`: is `self` a "proper" parent of `other`?
    ///
    /// # A note on the original
    ///
    /// Upstream defines this as `isJust (stripPrefixBy (==) x y)`, and
    /// `stripPrefixBy` returns `Just []` when the lists are equal — so this is
    /// extensionally the same predicate as
    /// [`ModuleName::is_le_parent_module_of`], despite the name.  The two are
    /// kept separate so that call sites can be diffed against the Haskell; do
    /// not "fix" it here without fixing it upstream.
    pub fn is_lt_parent_module_of(&self, other: &ModuleName) -> bool {
        other.0.starts_with(&self.0)
    }

    /// `isLeChildModuleOf`.
    pub fn is_le_child_module_of(&self, other: &ModuleName) -> bool {
        other.is_le_parent_module_of(self)
    }

    /// `isLtChildModuleOf`.
    pub fn is_lt_child_module_of(&self, other: &ModuleName) -> bool {
        other.is_lt_parent_module_of(self)
    }

    /// `mnameToConcrete`.  Panics on the empty module name.
    pub fn to_concrete(&self) -> CQName {
        let cs: Vec<CName> = self.0.iter().map(|n| n.concrete.clone()).collect();
        qualified_from_parts(&cs).expect("mnameToConcrete: empty module name")
    }

    /// `withRangesOf`: set the ranges of the individual names to match those
    /// of the corresponding concrete names.
    ///
    /// `C.D.E.with_ranges_of([A, B])` returns `C.D.E` with `C` at `noRange`,
    /// `D` at the range of `A` and `E` at the range of `B`: the concrete names
    /// line up with the *end* of the module name.
    ///
    /// Panics if there are more concrete names than module name parts, as
    /// upstream's `__IMPOSSIBLE__` does.
    pub fn with_ranges_of(self, ns: &List1<CName>) -> ModuleName {
        let m = self.0.len();
        let n = ns.len();
        assert!(m >= n, "withRangesOf: {n} concrete names for {m} parts");
        let pad = m - n;
        ModuleName(
            self.0
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, name)| {
                    let r = if i < pad {
                        Range::None
                    } else {
                        ns[i - pad].range()
                    };
                    name.set_range(r)
                })
                .collect(),
        )
    }

    /// `withRangesOfQ`: like [`ModuleName::with_ranges_of`], using the parts
    /// (qualifier plus name) of a concrete qualified name.
    pub fn with_ranges_of_q(self, q: &CQName) -> ModuleName {
        let parts = q.qname_parts();
        self.with_ranges_of(&parts)
    }
}

/// `Pretty ModuleName`: components joined by dots.
impl std::fmt::Display for ModuleName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, n) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            write!(f, "{n}")?;
        }
        Ok(())
    }
}

impl HasRange for ModuleName {
    fn range(&self) -> Range {
        fuse_ranges(self.0.iter().map(HasRange::range))
    }
}

impl SetRange for ModuleName {
    /// The range goes on the *last* component only.  Putting it on every part
    /// would produce overlapping jump-to-definition links (issue #2666).
    fn set_range(self, r: Range) -> ModuleName {
        let last = self.0.len().saturating_sub(1);
        ModuleName(
            self.0
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, n)| n.set_range(if i == last { r.clone() } else { Range::None }))
                .collect(),
        )
    }
}

impl KillRange for ModuleName {
    fn kill_range(self) -> ModuleName {
        ModuleName(self.0.to_vec().kill_range().into())
    }
}

/// A module name is empty if all of its components are.
impl IsNoName for ModuleName {
    fn is_no_name(&self) -> bool {
        self.0.iter().all(IsNoName::is_no_name)
    }
}

/// Build a concrete qualified name from its parts, right-nested.
fn qualified_from_parts(cs: &[CName]) -> Option<CQName> {
    let (last, init) = cs.split_last()?;
    let mut q = CQName::QName(last.clone());
    for c in init.iter().rev() {
        q = CQName::Qual(c.clone(), std::sync::Arc::new(q));
    }
    Some(q)
}

/* -------------------------------------------------------------------------- */
/* QName                                                                      */
/* -------------------------------------------------------------------------- */

/// A qualified name: a module name and a name in it.
///
/// Equality and ordering look **only at [`QName::name`]** — the module part is
/// just for show, since the name's [`NameId`] already determines which module
/// it came from.  See the module documentation.
#[derive(Clone, Debug, Default)]
pub struct QName {
    /// `qnameModule`.  Spelled `module_name` because `module` is a Rust
    /// keyword.
    pub module_name: ModuleName,
    /// `qnameName`.
    pub name: Name,
}

/// Names cross threads: the type checker's process-wide tables
/// (`agda_tc::syntax_internal`'s global ids) hold them, so that every `-j`
/// worker reads one decoded copy, as upstream's workers share decoded
/// interfaces (`workerModules`, `Interaction/Imports.hs:498`).  Their
/// shared parts are therefore `Arc`, not `Rc`.
const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<QName>();
    send_sync::<ModuleName>();
    send_sync::<crate::literal::Literal>();
};

impl QName {
    /// `qualify`: the raw constructor.
    pub fn new(module_name: ModuleName, name: Name) -> QName {
        QName { module_name, name }
    }

    /// `qnameToList`: the module components followed by the name.
    pub fn to_list(&self) -> List1<Name> {
        let mut v = self.module_name.0.to_vec();
        v.push(self.name.clone());
        List1::from_vec(v).expect("a QName always has at least its own name")
    }

    /// `qnameToList0`.
    pub fn to_list0(&self) -> Vec<Name> {
        self.to_list().into_vec()
    }

    /// `qnameFromList`: the last component is the name, the rest the module.
    pub fn from_list(xs: List1<Name>) -> QName {
        let mut v = xs.into_vec();
        let name = v.pop().expect("List1 is non-empty");
        QName {
            module_name: ModuleName(v.into()),
            name,
        }
    }

    /// `qnameToMName`: read a qualified name as a module name.
    pub fn to_mname(&self) -> ModuleName {
        ModuleName::from_list1(self.to_list())
    }

    /// `qualifyQ`: prefix this qualified name with a module.
    pub fn qualify_q(&self, m: &ModuleName) -> QName {
        let mut v = m.0.to_vec();
        v.extend(self.to_list());
        QName::from_list(List1::from_vec(v).expect("non-empty"))
    }

    /// `isInModule`: is `m` a prefix of this name's full path?
    pub fn is_in_module(&self, m: &ModuleName) -> bool {
        self.to_list0().starts_with(m.to_list())
    }

    /// `isOperator`: is the name a mixfix operator?
    pub fn is_operator(&self) -> bool {
        self.name.concrete.is_operator()
    }

    /// `numHoles`.
    pub fn num_holes(&self) -> usize {
        self.name.num_holes()
    }

    /// `nextName`, applied to the last component.
    pub fn next_name(mut self, mode: FreshNameMode) -> QName {
        self.name = self.name.next_name(mode);
        self
    }

    /// `null` of the `Null` instance: both halves are empty.
    pub fn is_null(&self) -> bool {
        self.module_name.is_null() && self.name.is_null()
    }

    /// `size`/`natSize` of the `Sized` instance: one more than the number of
    /// module components.
    pub fn len(&self) -> usize {
        self.module_name.len() + 1
    }

    /// Always `false`; a qualified name always has at least its own name.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// `qnameToConcrete`: a fallback for when looking the right concrete name
    /// up in the scope has failed.
    ///
    /// The *canonical* concrete name is used for the final component (issue
    /// #5048), so that a name renamed on import is still reported under the
    /// spelling it was defined with.
    pub fn to_concrete(&self) -> CQName {
        let mut cs: Vec<CName> = self
            .module_name
            .0
            .iter()
            .map(|n| n.concrete.clone())
            .collect();
        cs.push(self.name.canonical.clone());
        qualified_from_parts(&cs).expect("a QName always has at least its own name")
    }

    /// `showQNameId`: the identifiers along the path, for debugging.
    pub fn show_qname_id(&self) -> String {
        let names = self.to_list();
        let counters: Vec<u64> = names.iter().map(|n| n.id.id()).collect();
        format!("{:?}@{:?}", counters, names.head().id.module())
    }
}

/// Only the last component matters; see the module documentation.
impl PartialEq for QName {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for QName {}
impl PartialOrd for QName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for QName {
    fn cmp(&self, other: &Self) -> Ordering {
        self.name.cmp(&other.name)
    }
}
impl Hash for QName {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

/// `Pretty QName`: components joined by dots, with the last one printed under
/// its canonical spelling (issue #4735, `primShowQName`).
impl std::fmt::Display for QName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for n in self.module_name.0.iter() {
            write!(f, "{n}.")?;
        }
        write!(f, "{}", self.name.canonical)
    }
}

impl HasRange for QName {
    fn range(&self) -> Range {
        self.module_name.range().fuse(&self.name.range())
    }
}

impl SetRange for QName {
    /// Sets *all* the individual ranges, the module prefix included.
    fn set_range(self, r: Range) -> QName {
        QName {
            module_name: self.module_name.set_range(r.clone()),
            name: self.name.set_range(r),
        }
    }
}

impl KillRange for QName {
    fn kill_range(self) -> QName {
        QName {
            module_name: self.module_name.kill_range(),
            name: self.name.kill_range(),
        }
    }
}

impl IsNoName for QName {
    fn is_no_name(&self) -> bool {
        self.name.is_no_name()
    }
}

/// `LensInScope QName`: delegates to the last component.
impl LensInScope for QName {
    fn is_in_scope(&self) -> NameInScope {
        self.name.is_in_scope()
    }

    fn map_in_scope<F: FnOnce(NameInScope) -> NameInScope>(mut self, f: F) -> Self {
        self.name = self.name.map_in_scope(f);
        self
    }
}

/// `LensFixity' QName`, i.e. `lensQNameName . lensFixity'`.
impl LensFixity_ for QName {
    fn fixity_with_notation(&self) -> &Fixity_ {
        self.name.fixity_with_notation()
    }

    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_ {
        self.name.fixity_with_notation_mut()
    }
}

/// `LensFixity QName`.
impl LensFixity for QName {
    fn fixity(&self) -> &Fixity {
        LensFixity::fixity(&self.name)
    }

    fn fixity_mut(&mut self) -> &mut Fixity {
        self.name.fixity_mut()
    }
}

/// Something preceded by a qualified name.  `QNamed a`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct QNamed<A> {
    pub qname: QName,
    pub qnamed: A,
}

impl<A> QNamed<A> {
    /// `fmap` of the `Functor` instance.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> QNamed<B> {
        QNamed {
            qname: self.qname,
            qnamed: f(self.qnamed),
        }
    }
}

impl<A: std::fmt::Display> std::fmt::Display for QNamed<A> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.qname, self.qnamed)
    }
}

/* -------------------------------------------------------------------------- */
/* AmbiguousQName                                                             */
/* -------------------------------------------------------------------------- */

/// One alternative in an [`AmbiguousQName`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum AmbQNameEntry {
    /// A `QName` without lineage information.
    AmbQName(QName),
    /// A `QName` with lineage information, for error reporting.
    AmbAbstractName(AbstractName),
}

impl AmbQNameEntry {
    /// `fromAmbQName`.
    pub fn to_qname(&self) -> &QName {
        match self {
            AmbQNameEntry::AmbQName(x) => x,
            AmbQNameEntry::AmbAbstractName(x) => &x.name,
        }
    }

    /// `<>` of the `Semigroup` instance: prefer the entry that carries
    /// lineage information, left-biased otherwise.
    pub fn combine(self, other: AmbQNameEntry) -> AmbQNameEntry {
        match (&self, &other) {
            (AmbQNameEntry::AmbAbstractName(_), _) => self,
            (_, AmbQNameEntry::AmbAbstractName(_)) => other,
            _ => self,
        }
    }
}

impl HasNameId for AmbQNameEntry {
    fn name_id(&self) -> NameId {
        self.to_qname().name_id()
    }
}

impl HasRange for AmbQNameEntry {
    fn range(&self) -> Range {
        self.to_qname().range()
    }
}

impl KillRange for AmbQNameEntry {
    fn kill_range(self) -> Self {
        match self {
            AmbQNameEntry::AmbQName(x) => AmbQNameEntry::AmbQName(x.kill_range()),
            AmbQNameEntry::AmbAbstractName(x) => AmbQNameEntry::AmbAbstractName(x.kill_range()),
        }
    }
}

/// Ambiguous qualified names, used for overloaded constructors and fields.
///
/// # Invariants
///
/// * Non-empty.
/// * All the names have the same concrete, unqualified name — which implies
///   they all have the same [`Range`], which is why [`HasRange`] may take the
///   range of any one of them.
/// * At most one entry per [`NameId`], and the entries are sorted by it.
///
/// # Deviation from the Haskell original
///
/// Upstream this is `Map1 NameId AmbQNameEntry`, a non-empty `Data.Map`.  A
/// sorted [`List1`] has the same iteration order (ascending by key, which is
/// what `Map1.elems` and hence `headAmbQ` rely on) and the same
/// duplicate-key behaviour, but it is one allocation instead of a tree of
/// them.  Ambiguous names essentially always have two or three alternatives,
/// so the `O(n)` insert is faster than the `O(log n)` one.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct AmbiguousQName(List1<AmbQNameEntry>);

impl AmbiguousQName {
    /// `unambiguous`: a singleton "ambiguous" name.
    pub fn unambiguous(x: QName) -> AmbiguousQName {
        AmbiguousQName(List1::singleton(AmbQNameEntry::AmbQName(x)))
    }

    /// `ambiguous`.
    pub fn ambiguous(xs: List1<QName>) -> AmbiguousQName {
        Self::from_entries(xs.map(AmbQNameEntry::AmbQName))
    }

    /// `unambigName`.
    pub fn unambig_name(x: AbstractName) -> AmbiguousQName {
        AmbiguousQName(List1::singleton(AmbQNameEntry::AmbAbstractName(x)))
    }

    /// `ambigName`.
    pub fn ambig_name(xs: List1<AbstractName>) -> AmbiguousQName {
        Self::from_entries(xs.map(AmbQNameEntry::AmbAbstractName))
    }

    /// `Map1.fromList`: sort by key, later entries winning on a duplicate.
    pub fn from_entries(xs: List1<AmbQNameEntry>) -> AmbiguousQName {
        let mut v: Vec<AmbQNameEntry> = Vec::with_capacity(xs.len());
        for e in xs {
            let k = e.name_id();
            match v.binary_search_by(|x| x.name_id().cmp(&k)) {
                // `Data.Map.fromList` keeps the *last* value for a key.
                Ok(i) => v[i] = e,
                Err(i) => v.insert(i, e),
            }
        }
        AmbiguousQName(List1::from_vec(v).expect("built from a non-empty list"))
    }

    /// The invariant that the entries are sorted and their keys distinct.
    pub fn invariant(&self) -> bool {
        self.0.windows(2).all(|w| w[0].name_id() < w[1].name_id())
    }

    /// The alternatives, in key order.  `Map1.elems . unAmbQ`.
    pub fn entries(&self) -> &List1<AmbQNameEntry> {
        &self.0
    }

    /// `getAmbiguous`.
    pub fn get_ambiguous(&self) -> List1<QName> {
        self.0.clone().map(|e| e.to_qname().clone())
    }

    /// `headAmbQ`: the first of the ambiguous names.
    pub fn head_amb_q(&self) -> &QName {
        self.0.head().to_qname()
    }

    /// `isAmbiguous`.
    pub fn is_ambiguous(&self) -> bool {
        self.0.len() > 1
    }

    /// `getUnambiguous`: the name, if there is only one.
    pub fn get_unambiguous(&self) -> Option<&QName> {
        if self.0.len() == 1 {
            Some(self.head_amb_q())
        } else {
            None
        }
    }

    /// `ambAbstractNames`: the alternatives that carry lineage information.
    pub fn amb_abstract_names(&self) -> Vec<&AbstractName> {
        self.0
            .iter()
            .filter_map(|e| match e {
                AmbQNameEntry::AmbQName(_) => None,
                AmbQNameEntry::AmbAbstractName(x) => Some(x),
            })
            .collect()
    }

    /// `mergeAmbQ`: preserve lineage information from both, left-biased.
    pub fn merge(self, other: AmbiguousQName) -> AmbiguousQName {
        let (xs, ys) = (self.0.into_vec(), other.0.into_vec());
        let mut out: Vec<AmbQNameEntry> = Vec::with_capacity(xs.len() + ys.len());
        let (mut xs, mut ys) = (xs.into_iter(), ys.into_iter());
        let (mut x, mut y) = (xs.next(), ys.next());
        loop {
            match (x.take(), y.take()) {
                (None, None) => break,
                (Some(a), None) => {
                    out.push(a);
                    x = xs.next();
                }
                (None, Some(b)) => {
                    out.push(b);
                    y = ys.next();
                }
                (Some(a), Some(b)) => match a.name_id().cmp(&b.name_id()) {
                    Ordering::Less => {
                        out.push(a);
                        x = xs.next();
                        y = Some(b);
                    }
                    Ordering::Greater => {
                        out.push(b);
                        y = ys.next();
                        x = Some(a);
                    }
                    Ordering::Equal => {
                        out.push(a.combine(b));
                        x = xs.next();
                        y = ys.next();
                    }
                },
            }
        }
        AmbiguousQName(List1::from_vec(out).expect("union of two non-empty maps"))
    }

    /// `size` of the `Sized` instance.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Always `false`.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// `numHoles`: well defined because all the alternatives share a concrete
    /// name.
    pub fn num_holes(&self) -> usize {
        self.head_amb_q().num_holes()
    }
}

/// The range of any of the disambiguations; they are the same concrete name.
impl HasRange for AmbiguousQName {
    fn range(&self) -> Range {
        self.head_amb_q().range()
    }
}

impl KillRange for AmbiguousQName {
    fn kill_range(self) -> AmbiguousQName {
        // Killing ranges does not touch any `NameId`, so the sort order and
        // the distinctness of the keys are preserved.
        AmbiguousQName(self.0.map(KillRange::kill_range))
    }
}

/// `Pretty AmbiguousQName`: alternatives separated by ` | `.
impl std::fmt::Display for AmbiguousQName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, e) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(" | ")?;
            }
            write!(f, "{}", e.to_qname())?;
        }
        Ok(())
    }
}

/* -------------------------------------------------------------------------- */
/* AbstractName, AbstractModule                                               */
/* -------------------------------------------------------------------------- */

/// A decoration of [`QName`] with everything the scope checker knows about it.
#[derive(Clone, Debug)]
pub struct AbstractName {
    /// `anameName`: the resolved qualified name.
    pub name: QName,
    /// `anameKind`: definition, constructor, record field, ...
    pub kind: KindOfName,
    /// `anameLineage`: an explanation of where this name came from.
    pub lineage: WhyInScope,
    /// `anameMetadata`: extra information needed during scope checking,
    /// currently generalized data/record parameters.
    pub metadata: NameMetadata,
}

/// As for [`Name`] and [`QName`]: identity is the resolved name, nothing else.
impl PartialEq for AbstractName {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for AbstractName {}
impl PartialOrd for AbstractName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for AbstractName {
    fn cmp(&self, other: &Self) -> Ordering {
        self.name.cmp(&other.name)
    }
}
impl Hash for AbstractName {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

impl HasRange for AbstractName {
    fn range(&self) -> Range {
        self.name.range()
    }
}

impl SetRange for AbstractName {
    fn set_range(mut self, r: Range) -> AbstractName {
        self.name = self.name.set_range(r);
        self
    }
}

impl KillRange for AbstractName {
    fn kill_range(self) -> AbstractName {
        AbstractName {
            name: self.name.kill_range(),
            kind: self.kind.kill_range(),
            lineage: self.lineage.kill_range(),
            metadata: self.metadata.kill_range(),
        }
    }
}

/// `LensFixity AbstractName`, i.e. `lensAnameName . lensFixity`.
impl LensFixity for AbstractName {
    fn fixity(&self) -> &Fixity {
        LensFixity::fixity(&self.name)
    }

    fn fixity_mut(&mut self) -> &mut Fixity {
        self.name.fixity_mut()
    }
}

impl IsInstanceDef for AbstractName {
    fn is_instance_def(&self) -> Option<KwRange> {
        self.metadata.is_instance_def()
    }
}

impl std::fmt::Display for AbstractName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name)
    }
}

/// A decoration of abstract syntax module names.
#[derive(Clone, Debug)]
pub struct AbstractModule {
    /// `amodName`: the resolved module name.
    pub name: ModuleName,
    /// `amodLineage`: an explanation of where this name came from.
    pub lineage: WhyInScope,
}

impl PartialEq for AbstractModule {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for AbstractModule {}
impl PartialOrd for AbstractModule {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for AbstractModule {
    fn cmp(&self, other: &Self) -> Ordering {
        self.name.cmp(&other.name)
    }
}

impl std::fmt::Display for AbstractModule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name)
    }
}

/* -------------------------------------------------------------------------- */
/* KindOfName                                                                 */
/* -------------------------------------------------------------------------- */

/// What sort of thing a name denotes.
///
/// For the sake of parsing left-hand sides, constructor and record field names
/// are distinguished from defined names.
///
/// # The order matters
///
/// `Agda.Syntax.Scope.Base.isDefName` is `(>= DataName)`, so the "def" kinds
/// — [`KindOfName::DataName`] through [`KindOfName::OtherDefName`] — must stay
/// together at the end of the enumeration, in this order.  A test below pins
/// that down.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum KindOfName {
    /// Constructor name (`Inductive` or don't know).
    ConName,
    /// Constructor name (definitely `CoInductive`).
    CoConName,
    /// Record field name.
    FldName,
    /// Name of a pattern synonym.
    PatternSynName,
    /// Name to be generalized.
    GeneralizeName,
    /// Generalizable variable from a `let open`.
    DisallowedGeneralizeName,
    /// Name of a macro.
    MacroName,
    /// A name that can only be quoted.
    QuotableName,
    // Previous category `DefName`, refined in a flat manner because `Enum` and
    // `Bounded` are not hereditary.  Keep these together in sequence!
    /// Name of a `data`.
    DataName,
    /// Name of a `record`.
    RecName,
    /// Name of a defined function.
    FunName,
    /// Name of a `postulate`.
    AxiomName,
    /// Name of a `primitive`.
    PrimName,
    /// A def name, but either of some other kind or of an unknown one.
    OtherDefName,
}

impl KindOfName {
    /// Every kind, in declaration order.  Upstream's `[minBound ..]`.
    pub const ALL: &'static [KindOfName] = &[
        KindOfName::ConName,
        KindOfName::CoConName,
        KindOfName::FldName,
        KindOfName::PatternSynName,
        KindOfName::GeneralizeName,
        KindOfName::DisallowedGeneralizeName,
        KindOfName::MacroName,
        KindOfName::QuotableName,
        KindOfName::DataName,
        KindOfName::RecName,
        KindOfName::FunName,
        KindOfName::AxiomName,
        KindOfName::PrimName,
        KindOfName::OtherDefName,
    ];
}

impl KillRange for KindOfName {
    fn kill_range(self) -> Self {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* WhyInScope, NameMetadata                                                   */
/* -------------------------------------------------------------------------- */

/// Where does a name come from?
///
/// Solely for reporting to the user; see
/// `Agda.Interaction.InteractionTop.whyInScope`.
///
/// The recursive positions are shared (`Rc`), as the chain of `open`s and applications
/// a name came through can be arbitrarily long.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum WhyInScope {
    /// Defined in this module.
    #[default]
    Defined,
    /// Imported from another module.
    Opened(CQName, std::rc::Rc<WhyInScope>),
    /// Imported by a module application.
    Applied(CQName, std::rc::Rc<WhyInScope>),
}

impl KillRange for WhyInScope {
    fn kill_range(self) -> WhyInScope {
        match self {
            WhyInScope::Defined => WhyInScope::Defined,
            WhyInScope::Opened(q, w) => WhyInScope::Opened(q.kill_range(), std::rc::Rc::new(std::rc::Rc::unwrap_or_clone(w).kill_range())),
            WhyInScope::Applied(q, w) => WhyInScope::Applied(q.kill_range(), std::rc::Rc::new(std::rc::Rc::unwrap_or_clone(w).kill_range())),
        }
    }
}

/// Additional information about a name needed during scope checking.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NameMetadata {
    /// `nameDataGeneralizedVars`.
    ///
    /// A `BTreeMap` rather than a hash map: upstream is `Data.Map`, whose
    /// iteration order (ascending by key, i.e. by [`NameId`]) is observable in
    /// generated telescopes and must stay deterministic.
    pub generalized_vars: BTreeMap<QName, Name>,
    /// `nameDataIsInstance`.
    pub is_instance: IsInstance,
}

/// `empty` of the `Null` instance.
impl Default for NameMetadata {
    fn default() -> NameMetadata {
        NameMetadata {
            generalized_vars: BTreeMap::new(),
            is_instance: IsInstance::NotInstanceDef,
        }
    }
}

impl NameMetadata {
    /// `noMetadata`, i.e. `empty`.
    pub fn none() -> NameMetadata {
        NameMetadata::default()
    }

    /// `generalizedVarsMetadata`.
    pub fn generalized_vars(m: BTreeMap<QName, Name>) -> NameMetadata {
        NameMetadata {
            generalized_vars: m,
            is_instance: IsInstance::NotInstanceDef,
        }
    }

    /// `instanceMetadata`.
    pub fn instance(i: IsInstance) -> NameMetadata {
        NameMetadata {
            generalized_vars: BTreeMap::new(),
            is_instance: i,
        }
    }

    /// `null` of the `Null` instance.
    pub fn is_null(&self) -> bool {
        self.generalized_vars.is_empty() && self.is_instance.is_instance_def().is_none()
    }
}

impl IsInstanceDef for NameMetadata {
    fn is_instance_def(&self) -> Option<KwRange> {
        self.is_instance.is_instance_def()
    }
}

impl KillRange for NameMetadata {
    fn kill_range(self) -> NameMetadata {
        NameMetadata {
            generalized_vars: self
                .generalized_vars
                .into_iter()
                .map(|(k, v)| (k.kill_range(), v.kill_range()))
                .collect(),
            is_instance: self.is_instance.kill_range(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Overloaded accessors                                                       */
/* -------------------------------------------------------------------------- */

/// `HasNameId`: things that have a [`NameId`].
pub trait HasNameId {
    fn name_id(&self) -> NameId;
}

impl HasNameId for Name {
    fn name_id(&self) -> NameId {
        self.id
    }
}

impl HasNameId for QName {
    fn name_id(&self) -> NameId {
        self.name.name_id()
    }
}

impl HasNameId for AbstractName {
    fn name_id(&self) -> NameId {
        self.name.name_id()
    }
}

/// `HasNameBindingSite`: things with a defining occurrence.
pub trait HasNameBindingSite {
    fn name_binding_site(&self) -> Range;
}

impl HasNameBindingSite for Name {
    fn name_binding_site(&self) -> Range {
        self.binding_site.clone()
    }
}

impl HasNameBindingSite for QName {
    fn name_binding_site(&self) -> Range {
        self.name.name_binding_site()
    }
}

impl HasNameBindingSite for ModuleName {
    /// Panics on the empty module name, as `mnameToQName` does upstream.
    fn name_binding_site(&self) -> Range {
        self.to_qname().name_binding_site()
    }
}

impl HasNameBindingSite for AbstractName {
    fn name_binding_site(&self) -> Range {
        self.name.name_binding_site()
    }
}

impl HasNameBindingSite for AbstractModule {
    fn name_binding_site(&self) -> Range {
        self.name.name_binding_site()
    }
}

/* -------------------------------------------------------------------------- */
/* IsProjP                                                                    */
/* -------------------------------------------------------------------------- */

/// `IsProjP`: check whether we are a projection pattern.
///
/// The instances for `Arg`, `Named` and `Void` are not here; see the module
/// documentation.
pub trait IsProjP {
    fn is_proj_p(&self) -> Option<(ProjOrigin, AmbiguousQName)>;
}

impl<A: IsProjP> IsProjP for Box<A> {
    fn is_proj_p(&self) -> Option<(ProjOrigin, AmbiguousQName)> {
        (**self).is_proj_p()
    }
}

/* -------------------------------------------------------------------------- */
/* MkName                                                                     */
/* -------------------------------------------------------------------------- */

/// `MkName`: make a [`Name`] from some kind of string.
pub trait MkName {
    /// The [`Range`] sets the *definition site* of the name, not the use site.
    fn mk_name(&self, r: Range, i: NameId) -> Name;

    /// `mkName_`: with no definition site.
    fn mk_name_(&self, i: NameId) -> Name {
        self.mk_name(Range::None, i)
    }
}

impl MkName for str {
    fn mk_name(&self, r: Range, i: NameId) -> Name {
        Name::make(
            i,
            CName::Name {
                range: Range::None,
                in_scope: NameInScope::InScope,
                parts: string_name_parts(self),
            },
            r,
            Fixity_::NONE,
            false,
        )
    }
}

impl MkName for String {
    fn mk_name(&self, r: Range, i: NameId) -> Name {
        self.as_str().mk_name(r, i)
    }
}

/* -------------------------------------------------------------------------- */
/* Suggest                                                                    */
/* -------------------------------------------------------------------------- */

/// `Suggest`: suggest a name, if one is available (i.e. is not `_`).
///
/// Declared here rather than in `Agda.Syntax.Internal` so that the [`Name`]
/// instance is not an orphan; `Internal` adds the `Abs` and `Term` instances.
pub trait Suggest {
    fn suggest_name(&self) -> Option<String>;
}

impl Suggest for str {
    fn suggest_name(&self) -> Option<String> {
        if self == "_" {
            None
        } else {
            Some(self.to_owned())
        }
    }
}

impl Suggest for String {
    fn suggest_name(&self) -> Option<String> {
        self.as_str().suggest_name()
    }
}

impl Suggest for Name {
    fn suggest_name(&self) -> Option<String> {
        self.to_arg_name().suggest_name()
    }
}

/// `suggests`: the first available suggestion, defaulting to `"x"`.
///
/// # Deviation from the Haskell original
///
/// Upstream wraps each element in an existential `Suggestion` box because GHC
/// has no impredicative polymorphism.  Rust's `&dyn Suggest` is exactly that
/// box, so the wrapper type is not needed.
pub fn suggests(xs: &[&dyn Suggest]) -> String {
    xs.iter()
        .find_map(|x| x.suggest_name())
        .unwrap_or_else(|| "x".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::Null;

    fn hash_of<T: Hash>(x: &T) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one(x)
    }

    fn nid(n: u64) -> NameId {
        NameId::new(n, ModuleNameHash(7))
    }

    /// A name whose only meaningful part is its identifier.
    fn name(n: u64, s: &str) -> Name {
        s.mk_name_(nid(n))
    }

    fn mname(ns: &[(u64, &str)]) -> ModuleName {
        ModuleName::from_list(ns.iter().map(|&(n, s)| name(n, s)).collect())
    }

    /* --- NameId ----------------------------------------------------------- */

    #[test]
    fn name_id_is_small_and_copy() {
        assert_eq!(std::mem::size_of::<NameId>(), 16);
        let a = nid(1);
        let b = a; // Copy, not a move.
        assert_eq!(a, b);
    }

    #[test]
    fn name_id_orders_by_counter_then_module() {
        assert!(NameId::new(1, ModuleNameHash(9)) < NameId::new(2, ModuleNameHash(0)));
        assert!(NameId::new(1, ModuleNameHash(0)) < NameId::new(1, ModuleNameHash(9)));
    }

    #[test]
    fn name_id_hash_separates_modules_and_counters() {
        // The folded hash must not collapse the two components, in particular
        // not for the small sequential counters that dominate in practice.
        let mut seen = std::collections::HashSet::new();
        for m in 0..8u64 {
            for i in 0..64u64 {
                seen.insert(hash_of(&NameId::new(i, ModuleNameHash(m.wrapping_mul(
                    0x9E37_79B9_7F4A_7C15,
                )))));
            }
        }
        assert_eq!(seen.len(), 8 * 64);
    }

    #[test]
    fn name_id_succ_and_pred_stay_in_the_module() {
        let a = nid(3);
        assert_eq!(a.succ(), nid(4));
        assert_eq!(a.succ().pred(), a);
        assert!(NameId::EMPTY.null());
        assert!(!nid(0).null()); // module 7 is not the empty module
    }

    #[test]
    fn name_id_supply_hands_out_distinct_ids() {
        let mut s = NameIdSupply::new(ModuleNameHash(3));
        let ids: Vec<NameId> = (0..5).map(|_| s.fresh()).collect();
        let mut sorted = ids.clone();
        sorted.dedup();
        assert_eq!(sorted.len(), 5);
        assert!(ids.windows(2).all(|w| w[0] < w[1]));
    }

    /* --- Name identity ---------------------------------------------------- */

    #[test]
    fn names_are_equal_exactly_when_their_ids_are() {
        // Same id, different concrete name and binding site: still equal.
        let a = name(1, "x");
        let mut b = name(1, "y");
        b.binding_site = Range::None;
        assert_eq!(a, b);
        assert_eq!(hash_of(&a), hash_of(&b));
        // Different id, same concrete name: not equal.
        assert_ne!(name(1, "x"), name(2, "x"));
    }

    #[test]
    fn qnames_ignore_their_module_prefix() {
        let x = name(1, "x");
        let here = QName::new(mname(&[(10, "A")]), x.clone());
        let there = QName::new(mname(&[(11, "B"), (12, "C")]), x);
        assert_eq!(here, there);
        assert_eq!(hash_of(&here), hash_of(&there));
        assert_eq!(here.cmp(&there), Ordering::Equal);
    }

    #[test]
    fn module_names_do_compare_component_wise() {
        // Unlike QName: a ModuleName has no identifier of its own.
        assert_ne!(mname(&[(1, "A")]), mname(&[(2, "A")]));
        assert_ne!(mname(&[(1, "A")]), mname(&[(1, "A"), (2, "B")]));
        assert_eq!(mname(&[(1, "A")]), mname(&[(1, "A")]));
    }

    /* --- QName / ModuleName conversions ----------------------------------- */

    #[test]
    fn qname_to_list_and_back_round_trips() {
        let q = QName::new(mname(&[(1, "A"), (2, "B")]), name(3, "x"));
        let l = q.to_list();
        assert_eq!(l.len(), 3);
        assert_eq!(*l.last(), name(3, "x"));
        let q2 = QName::from_list(l);
        assert_eq!(q2.name, q.name);
        assert_eq!(q2.module_name, q.module_name);
    }

    #[test]
    fn mname_to_qname_and_back_round_trips() {
        let m = mname(&[(1, "A"), (2, "B"), (3, "C")]);
        assert_eq!(m.to_qname().to_mname(), m);
        let q = QName::new(mname(&[(1, "A")]), name(2, "x"));
        assert_eq!(q.to_mname().to_qname().name, q.name);
    }

    #[test]
    fn qualify_prepends_a_module() {
        let q = QName::new(mname(&[(2, "B")]), name(3, "x"));
        let q2 = q.qualify_q(&mname(&[(1, "A")]));
        assert_eq!(q2.module_name, mname(&[(1, "A"), (2, "B")]));
        assert_eq!(q2.name, name(3, "x"));
        // The identity of the name is untouched by qualification.
        assert_eq!(q, q2);
    }

    #[test]
    fn qualify_underscore_gives_an_unqualified_name() {
        let q = name(1, "x").qualify_();
        assert!(q.module_name.is_null());
        assert_eq!(q.len(), 1);
    }

    #[test]
    fn is_in_module_is_a_prefix_test() {
        let q = QName::new(mname(&[(1, "A"), (2, "B")]), name(3, "x"));
        assert!(q.is_in_module(&ModuleName::none()));
        assert!(q.is_in_module(&mname(&[(1, "A")])));
        assert!(q.is_in_module(&mname(&[(1, "A"), (2, "B")])));
        assert!(!q.is_in_module(&mname(&[(2, "B")])));
        // The name itself counts as part of the path.
        assert!(q.is_in_module(&mname(&[(1, "A"), (2, "B"), (3, "x")])));
    }

    #[test]
    fn size_counts_the_whole_path() {
        assert_eq!(QName::new(mname(&[(1, "A"), (2, "B")]), name(3, "x")).len(), 3);
        assert_eq!(mname(&[(1, "A"), (2, "B")]).len(), 2);
    }

    /* --- module relations -------------------------------------------------- */

    #[test]
    fn common_parent_is_the_longest_common_prefix() {
        let a = mname(&[(1, "A"), (2, "B"), (3, "C")]);
        let b = mname(&[(1, "A"), (2, "B"), (4, "D")]);
        assert_eq!(a.common_parent(&b), mname(&[(1, "A"), (2, "B")]));
        assert!(a.common_parent(&mname(&[(9, "Z")])).is_null());
        assert_eq!(a.common_parent(&a), a);
    }

    #[test]
    fn parent_and_child_relations() {
        let a = mname(&[(1, "A")]);
        let ab = mname(&[(1, "A"), (2, "B")]);
        assert!(a.is_le_parent_module_of(&ab));
        assert!(!ab.is_le_parent_module_of(&a));
        assert!(ab.is_le_child_module_of(&a));
        // Note the quirk documented on `is_lt_parent_module_of`: upstream's
        // "proper" parent is the same predicate as the weak one.
        assert!(a.is_lt_parent_module_of(&a));
        assert!(a.is_le_parent_module_of(&a));
    }

    #[test]
    fn qualify_m_concatenates() {
        let a = mname(&[(1, "A")]);
        let b = mname(&[(2, "B")]);
        assert_eq!(a.qualify_m(b), mname(&[(1, "A"), (2, "B")]));
    }

    #[test]
    fn anonymous_modules_end_in_an_underscore() {
        assert!(mname(&[(1, "A"), (2, "_")]).is_anonymous());
        assert!(!mname(&[(1, "_"), (2, "A")]).is_anonymous());
        assert!(!ModuleName::none().is_anonymous());
    }

    /* --- AmbiguousQName ---------------------------------------------------- */

    fn absname(n: u64, s: &str) -> AbstractName {
        AbstractName {
            name: QName::new(ModuleName::none(), name(n, s)),
            kind: KindOfName::ConName,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::none(),
        }
    }

    fn qname(n: u64, s: &str) -> QName {
        QName::new(ModuleName::none(), name(n, s))
    }

    #[test]
    fn a_singleton_ambiguous_name_is_unambiguous() {
        let a = AmbiguousQName::unambiguous(qname(1, "c"));
        assert!(!a.is_ambiguous());
        assert_eq!(a.get_unambiguous(), Some(&qname(1, "c")));
        assert_eq!(a.len(), 1);
        assert!(a.invariant());
    }

    #[test]
    fn alternatives_are_kept_in_name_id_order() {
        let xs = List1::from_vec(vec![qname(3, "c"), qname(1, "c"), qname(2, "c")]).unwrap();
        let a = AmbiguousQName::ambiguous(xs);
        assert!(a.invariant());
        assert_eq!(a.len(), 3);
        // `headAmbQ` is the smallest key, not the first one written.
        assert_eq!(a.head_amb_q().name.id, nid(1));
        assert!(a.is_ambiguous());
        assert_eq!(a.get_unambiguous(), None);
    }

    #[test]
    fn duplicate_alternatives_collapse_keeping_the_last() {
        // `Data.Map.fromList` keeps the last value for a repeated key.
        let xs = List1::from_vec(vec![qname(1, "c"), qname(1, "c")]).unwrap();
        let a = AmbiguousQName::ambiguous(xs);
        assert_eq!(a.len(), 1);
        assert!(!a.is_ambiguous());
    }

    #[test]
    fn merging_prefers_the_entry_with_lineage() {
        let plain = AmbiguousQName::ambiguous(
            List1::from_vec(vec![qname(1, "c"), qname(2, "c")]).unwrap(),
        );
        let rich = AmbiguousQName::unambig_name(absname(2, "c"));
        let m = plain.clone().merge(rich.clone());
        assert!(m.invariant());
        assert_eq!(m.len(), 2);
        // Key 2 now carries lineage; key 1 does not.
        assert_eq!(m.amb_abstract_names().len(), 1);
        assert_eq!(m.amb_abstract_names()[0].name.name.id, nid(2));
        // ... and the other way round too: `AmbAbstractName` still wins.
        let m2 = rich.merge(plain);
        assert_eq!(m2.amb_abstract_names().len(), 1);
    }

    #[test]
    fn merging_is_a_union_on_the_keys() {
        let a = AmbiguousQName::ambiguous(
            List1::from_vec(vec![qname(1, "c"), qname(3, "c")]).unwrap(),
        );
        let b = AmbiguousQName::ambiguous(
            List1::from_vec(vec![qname(2, "c"), qname(3, "c")]).unwrap(),
        );
        let m = a.merge(b);
        assert!(m.invariant());
        assert_eq!(m.len(), 3);
        let ids: Vec<u64> = m.get_ambiguous().iter().map(|q| q.name.id.id()).collect();
        assert_eq!(ids, vec![1, 2, 3]);
    }

    #[test]
    fn kill_range_preserves_the_ambiguous_name_invariant() {
        let a = AmbiguousQName::ambiguous(
            List1::from_vec(vec![qname(1, "c"), qname(2, "c")]).unwrap(),
        );
        let k = a.kill_range();
        assert!(k.invariant());
        assert_eq!(k.len(), 2);
    }

    /* --- ranges ------------------------------------------------------------ */

    #[test]
    fn kill_range_keeps_the_binding_site() {
        // Issue #2649: the binding site survives so that error messages can
        // still point at the definition.
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(5, 1, 5)),
        );
        let mut n = name(1, "x");
        n.binding_site = r.clone();
        let k = n.kill_range();
        assert_eq!(k.binding_site, r);
        assert!(k.range().is_none());
        assert_eq!(k.name_binding_site(), r);
    }

    #[test]
    fn set_range_on_a_module_name_only_marks_the_last_part() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(5, 1, 5)),
        );
        // Issue #2666: otherwise every part gets a jump-to-definition link.
        let m = mname(&[(1, "A"), (2, "B")]).set_range(r.clone());
        assert!(m.to_list()[0].range().is_none());
        assert_eq!(m.to_list()[1].range(), r);
    }

    /* --- kinds -------------------------------------------------------------- */

    #[test]
    fn the_def_kinds_are_contiguous_and_last() {
        // `Scope.Base.isDefName` is `(>= DataName)`, so everything from
        // `DataName` on must be a def kind and nothing before it may be.
        let def_kinds = [
            KindOfName::DataName,
            KindOfName::RecName,
            KindOfName::FunName,
            KindOfName::AxiomName,
            KindOfName::PrimName,
            KindOfName::OtherDefName,
        ];
        for k in KindOfName::ALL {
            assert_eq!(
                *k >= KindOfName::DataName,
                def_kinds.contains(k),
                "{k:?}"
            );
        }
        assert_eq!(*KindOfName::ALL.last().unwrap(), KindOfName::OtherDefName);
        assert_eq!(KindOfName::ALL.len(), 14);
    }

    /* --- misc --------------------------------------------------------------- */

    #[test]
    fn suggests_falls_through_to_x() {
        let underscore = "_".to_owned();
        let y = "y".to_owned();
        let z = "z".to_owned();
        assert_eq!(suggests(&[]), "x");
        assert_eq!(suggests(&[&underscore]), "x");
        assert_eq!(suggests(&[&underscore, &y]), "y");
        assert_eq!(suggests(&[&z, &y]), "z");
    }

    #[test]
    fn suffix_prints_as_nothing_or_a_number() {
        assert_eq!(Suffix::default(), Suffix::NoSuffix);
        assert_eq!(Suffix::NoSuffix.to_string(), "");
        assert_eq!(Suffix::Suffix(12).to_string(), "12");
    }

    #[test]
    fn a_fresh_record_name_is_flagged() {
        let mut s = NameIdSupply::new(ModuleNameHash(1));
        let r = s.fresh_record_name();
        assert!(r.is_record_name);
        let n = s.fresh_name(Range::None, "x");
        assert!(!n.is_record_name);
        assert_ne!(r.id, n.id);
    }

    #[test]
    fn a_fresh_no_name_is_a_no_name() {
        let mut s = NameIdSupply::new(ModuleNameHash(1));
        let n = s.fresh_no_name_();
        assert!(n.is_no_name());
        assert!(n.is_null());
    }

    #[test]
    fn qnamed_maps_its_payload() {
        let q = QNamed {
            qname: qname(1, "f"),
            qnamed: 3u32,
        };
        assert_eq!(q.map(|x| x + 1).qnamed, 4);
    }
}
