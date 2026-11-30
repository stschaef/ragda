//! Mirrors `Agda.Syntax.Scope.Base`: the mapping from concrete names, as the
//! user writes them, to the abstract names the type checker reads.
//!
//! # Deviation from the Haskell original
//!
//! ## The scope maps are persistent (`im::OrdMap` / `im::OrdSet`)
//!
//! This is the memory-critical module of the front end, and the reason is the
//! sharing pattern rather than the raw size of any one map:
//!
//! * [`ScopeInfo`] holds one [`Scope`] *per module* of the whole compilation
//!   unit, and a `Scope` holds three [`NameSpace`]s, each a map from concrete
//!   to abstract names.  A large library is hundreds of thousands of entries.
//! * `open`/`import` merge scopes ([`merge_scope`]).  The merge of a big scope
//!   with a small one shares the big one's structure here; with `std`'s
//!   `BTreeMap` it would copy every node touched, and with a `HashMap` it would
//!   copy the whole table.
//! * A *module application* `module N = M args` copies `M`'s scope wholesale
//!   (see [`ScopeCopyInfo`]), and the scope checker copies the entire
//!   `ScopeInfo` every time it saves and restores the scope (`localScope`).
//!   With persistent maps both are `O(1)` refcount bumps rather than deep
//!   copies; that is the difference between "opening a big module is free" and
//!   "opening a big module allocates a second copy of it".
//! * [`apply_import_directive`] builds a filtered copy of a scope, and
//!   [`restrict_private`] builds one with a name space blanked.  The
//!   unmodified parts stay shared with the original.
//!
//! `im`'s `OrdMap` is a persistent B-tree: `clone` is a refcount bump, an
//! insert copies only the path to the root, and `union_with` shares whole
//! subtrees of the larger operand.  Iteration is in key order, so the
//! observable behaviour of `Data.Map` — including the order in which
//! `mergeNamesMany` resolves duplicates and the order names are printed in —
//! is preserved.  `rpds` was the alternative; it was rejected because it has no
//! structure-sharing bulk union, and `merge_scope` is on the hot path of every
//! `open`.
//!
//! What is *not* persistent: [`ScopeInfo::locals`] and
//! [`ScopeInfo::vars_to_bind`] are short association lists (`AssocList` in the
//! Haskell too), and [`Scope::parents`] is a handful of module names.
//!
//! ## `ScopeNameSpaces` is a fixed-size array
//!
//! Upstream stores `[(NameSpaceId, NameSpace)]` and notes at `emptyScope` that
//! it "cannot have `[]` here because `zipScope` assumes all `NameSpace`s to be
//! present and in the same order", with a `__IMPOSSIBLE__` in `zipScope` if
//! they are not.  Here it is `[NameSpace; 3]` indexed by [`NameSpaceId`], so
//! the invariant is a type error rather than a runtime assertion, and
//! `scopeNameSpace` needs no `fromMaybe __IMPOSSIBLE__`.
//!
//! ## Decorated names live in `abstract_syntax::name`
//!
//! `AbstractName`, `AbstractModule`, `KindOfName`, `WhyInScope` and
//! `NameMetadata` were moved out of `Scope.Base` into `Agda.Syntax.Abstract.Name`
//! upstream (`AmbiguousQName` now carries `AbstractName`s), and are ported
//! there; this module re-exports them for the sake of readers coming from
//! `Scope.Base`.
//!
//! ## Not ported
//!
//! * `mapNameSpaceM` / `mapScopeM` / `mapScopeM_` and
//!   `updateScopeNameSpacesM`: `Applicative`-generic traversals with no caller
//!   inside `Scope.Base`.  The non-monadic versions are here; a caller that
//!   needs a fallible traversal can fold over [`Scope::name_spaces`].
//! * `_scopePolarities` / `C.Polarities`: the payload is
//!   `Agda.TypeChecking.Positivity.Occurrence.PragmaPolarities`, which lives in
//!   `agda-tc`; `agda-syntax` cannot depend on it (Haskell has no crate cycle
//!   to worry about, so `Agda.Syntax.Concrete.Fixity` imports it freely).
//!   Nothing in `Scope.Base` reads the field.  See the port report.
//! * `Benchmarking` (`billToPure`): there is no benchmarking monad yet.

use crate::abstract_syntax::name::{
    AbstractModule, AbstractName, HasNameId, KindOfName, ModuleName, Name, NameId, QName, Suffix,
    WhyInScope,
};
use crate::common::{private_access_inserted, Access, Hiding, ImportedName, Induction};
use crate::concrete::name::{IsNoName, LensInScope, Name as CName, NameInScope, QName as CQName};
use crate::concrete::{
    HidingDirective as CHidingDirective, ImportDirective as CImportDirective,
    ImportedName as CImportedName, Renaming as CRenaming, RenamingDirective as CRenamingDirective,
    Using as CUsing,
};
use crate::fixity::{Fixity, Fixity_, LensFixity, PrecedenceStack};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::{List1, Symbol};
use super::pmap::{PMap as OrdMap, PSet as OrdSet};
use im::HashMap as ImHashMap;
use std::collections::{BTreeMap, BTreeSet};

/* -------------------------------------------------------------------------- */
/* Shared empty maps                                                          */
/* -------------------------------------------------------------------------- */

// **An empty `im` map is not free.**  `OrdMap::new()` (and `OrdSet::new()`)
// allocates its root: one B-tree node with room for 64 entries and 65
// children, about 6 KB for a `NamesInScope`.  Haskell's `Map.empty` is a
// shared nullary constructor and costs nothing, and the scope code is written
// in that idiom: every `emptyNameSpace`, every `restrictPrivate`, every
// `emptyScope` makes several.  Measured on `Cubical.Homotopy.EilenbergMacLane
// .Properties` (239-module cone): `restrictPrivate` alone, applied to each
// module scope an import hands back, held 2.2 GB of empty roots at the peak,
// over half of the run's 4 GB.
//
// So an empty map here is a clone of one per-thread empty map, which bumps a
// reference count.  (The maps are now [`super::pmap::PMap`]s, whose empty map
// allocates nothing and whose small maps are sorted vectors, which is the
// general form of this fix: a non-empty map of a few entries also cost a
// 6 KB root.  The shared empties are kept; they are free.)  Nothing observes the difference: `im` copies a shared
// node before mutating it, and `ptr_eq` (see [`scope_shared_eq`]) only gets
// to say "equal" of two empties, which they are.
thread_local! {
    static EMPTY_NAME_SPACE: NameSpace = NameSpace {
        names: OrdMap::new(),
        name_parts: OrdMap::new(),
        modules: OrdMap::new(),
        in_scope: OrdSet::new(),
    };
    static EMPTY_IMPORTS: OrdMap<CQName, ModuleName> = OrdMap::new();
}

/// A shared empty [`NamePartsInScope`]; see "Shared empty maps".
fn empty_name_parts() -> NamePartsInScope {
    EMPTY_NAME_SPACE.with(|e| e.name_parts.clone())
}

/// A shared empty [`InScopeSet`]; see "Shared empty maps".
fn empty_in_scope_set() -> InScopeSet {
    EMPTY_NAME_SPACE.with(|e| e.in_scope.clone())
}

/// `out ∪= s`, as a set: the larger of the two is kept (shared, not copied)
/// and only the other's elements that are missing are inserted.
///
/// A `ScopeInfo`'s in-scope set is only ever asked for membership
/// (`isNameInScope`) or compared as a whole, and `QName` equality is the
/// name's identity, so which of two equal elements the union keeps is not
/// observable.  Inserting every element of every name space one by one
/// copied the current module's whole private name space (every name its
/// imports opened) into a fresh tree at each `recomputeInverseScope`: 7% of a
/// TypeTopology build.
fn union_in_scope_into(out: &mut InScopeSet, s: &InScopeSet) {
    if s.ptr_eq(out) || s.is_empty() {
        return;
    }
    if s.len() > out.len() {
        let small = std::mem::replace(out, s.clone());
        for q in small.iter() {
            if !out.contains(q) {
                out.insert(q.clone());
            }
        }
    } else {
        for q in s.iter() {
            if !out.contains(q) {
                out.insert(q.clone());
            }
        }
    }
}

/// A shared empty `scopeImports`; see "Shared empty maps".
fn empty_imports() -> OrdMap<CQName, ModuleName> {
    EMPTY_IMPORTS.with(|e| e.clone())
}

/* -------------------------------------------------------------------------- */
/* Scope representation                                                       */
/* -------------------------------------------------------------------------- */

/// A scope is a named collection of names partitioned into public and private
/// names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scope {
    /// `scopeName`.
    pub name: ModuleName,
    /// `scopeParents`.
    pub parents: Vec<ModuleName>,
    /// `scopeNameSpaces`.
    pub name_spaces: ScopeNameSpaces,
    /// `scopeImports`.
    pub imports: OrdMap<CQName, ModuleName>,
    /// `scopeDatatypeModule`.
    pub datatype_module: Option<DataOrRecordModule>,
}

/// `DataOrRecordModule`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DataOrRecordModule {
    IsDataModule,
    IsRecordModule,
}

/// See [`Access`].
///
/// The declaration order is the `Enum`/`Bounded` order upstream, and
/// [`NameSpaceId::ALL`] depends on it: `allNamesInScope` merges the name spaces
/// in this order, and the merge is left-biased.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum NameSpaceId {
    /// Things not exported by this module.
    PrivateNS = 0,
    /// Things defined and exported by this module.
    PublicNS = 1,
    /// Things from `open public`, exported by this module.
    ImportedNS = 2,
}

impl NameSpaceId {
    /// `allNameSpaces`.
    pub const ALL: [NameSpaceId; 3] = [
        NameSpaceId::PrivateNS,
        NameSpaceId::PublicNS,
        NameSpaceId::ImportedNS,
    ];

    /// The index of this name space in a [`ScopeNameSpaces`].
    pub const fn index(self) -> usize {
        self as usize
    }
}

/// `localNameSpace`.
pub fn local_name_space(a: &Access) -> NameSpaceId {
    match a {
        Access::PublicAccess => NameSpaceId::PublicNS,
        Access::PrivateAccess(..) => NameSpaceId::PrivateNS,
    }
}

/// `nameSpaceAccess`.
pub fn name_space_access(ns: NameSpaceId) -> Access {
    match ns {
        NameSpaceId::PrivateNS => private_access_inserted(),
        _ => Access::PublicAccess,
    }
}

/// `ScopeNameSpaces`.  See the module deviation note: an array, not an
/// association list, because every name space is always present.
pub type ScopeNameSpaces = [NameSpace; 3];

impl Scope {
    /// `emptyScope`, also the `Null` instance's `empty`.
    pub fn empty() -> Scope {
        Scope {
            name: ModuleName::none(),
            parents: Vec::new(),
            name_spaces: [NameSpace::empty(), NameSpace::empty(), NameSpace::empty()],
            imports: empty_imports(),
            datatype_module: None,
        }
    }

    /// `scopeNameSpace`.  Total, where upstream has `fromMaybe __IMPOSSIBLE__`.
    pub fn name_space(&self, nsid: NameSpaceId) -> &NameSpace {
        &self.name_spaces[nsid.index()]
    }

    /// Mutable access to a single name space.
    pub fn name_space_mut(&mut self, nsid: NameSpaceId) -> &mut NameSpace {
        &mut self.name_spaces[nsid.index()]
    }

    /// The name spaces paired with their identifiers, in declaration order.
    /// `scopeNameSpaces`.
    pub fn name_spaces_with_id(&self) -> impl Iterator<Item = (NameSpaceId, &NameSpace)> {
        NameSpaceId::ALL
            .into_iter()
            .map(move |nsid| (nsid, &self.name_spaces[nsid.index()]))
    }

    /// `updateScopeNameSpaces`.
    pub fn update_name_spaces(
        mut self,
        mut f: impl FnMut(NameSpaceId, NameSpace) -> NameSpace,
    ) -> Scope {
        for nsid in NameSpaceId::ALL {
            let ns = std::mem::take(&mut self.name_spaces[nsid.index()]);
            self.name_spaces[nsid.index()] = f(nsid, ns);
        }
        self
    }
}

impl Default for Scope {
    fn default() -> Scope {
        Scope::empty()
    }
}

/* -------------------------------------------------------------------------- */
/* ScopeInfo                                                                  */
/* -------------------------------------------------------------------------- */

/// The complete information about the scope at a particular program point:
/// the scope stack, the local variables, and the context precedence.
#[derive(Clone, Debug)]
pub struct ScopeInfo {
    /// `_scopeCurrent`.
    pub current: ModuleName,
    /// `_scopeModules`.
    pub modules: OrdMap<ModuleName, Scope>,
    /// `_scopeVarsToBind`: the variables that will be bound at the end of the
    /// current block of variables (i.e. clause).
    ///
    /// They are collected here instead of bound immediately so that shadowing
    /// between variables of the same block is avoided.
    pub vars_to_bind: LocalVars,
    /// `_scopeLocals`.
    pub locals: LocalVars,
    /// `_scopePrecedence`.
    pub precedence: PrecedenceStack,
    /// `_scopeInverseName` and `_scopeInverseModule`, lazy; read them with
    /// [`ScopeInfo::with_inverse`].
    pub inverse: InverseMaps,
    /// `_scopeInScope`, lazy; see [`LazyInScopeSet`].
    pub in_scope: LazyInScopeSet,
    /// `_scopeFixities`: maps concrete names to fixities.
    pub fixities: Fixities,
    /// Which of the scope checker's `getScope`s an annotation holds
    /// ([`crate::scope::monad::ScopeM::snapshot`] numbers them from 1, per
    /// module); 0 for a scope that is not an annotation.  Not part of the
    /// scope: it is how a slim annotation is matched with the whole scope
    /// of the same point, when something has to be printed there after all.
    pub serial: u32,
}

/// `Agda.Syntax.Concrete.Fixity.Fixities`.
///
/// A plain `BTreeMap`: unlike the scope maps this one is small (the fixity
/// declarations of one module) and is never structurally shared.
pub type Fixities = BTreeMap<CName, Fixity_>;

/// For the sake of highlighting, [`ScopeInfo::inverse_name`] also stores the
/// [`KindOfName`] of an abstract `QName`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameMapEntry {
    /// `qnameKind`: the `anameKind`.
    pub kind: KindOfName,
    /// `qnameConcrete`: possible renderings of the abstract name.
    pub concrete: List1<CQName>,
}

impl NameMapEntry {
    pub fn new(kind: KindOfName, concrete: List1<CQName>) -> NameMapEntry {
        NameMapEntry { kind, concrete }
    }

    /// The `Semigroup` instance.
    ///
    /// Invariant: the `KindOfName` components are equal whenever we have two
    /// concrete renderings of one abstract name, so taking the left one loses
    /// nothing.
    pub fn append(self, other: NameMapEntry) -> NameMapEntry {
        let mut concrete = self.concrete;
        for q in other.concrete {
            concrete.push(q);
        }
        NameMapEntry {
            kind: self.kind,
            concrete,
        }
    }
}

/// `NameMap`.
pub type NameMap = ImHashMap<NameId, NameMapEntry>;
/// `ModuleMap`.
pub type ModuleMap = ImHashMap<ModuleName, Vec<CQName>>;

/// As upstream: the inverse maps, the in-scope set and the fixities are cached,
/// recomputable information and do not take part in equality.
impl PartialEq for ScopeInfo {
    fn eq(&self, other: &Self) -> bool {
        self.current == other.current
            && self.modules == other.modules
            && self.vars_to_bind == other.vars_to_bind
            && self.locals == other.locals
            && self.precedence == other.precedence
    }
}
impl Eq for ScopeInfo {}

impl ScopeInfo {
    /// `null` of the `Null` instance, which upstream leaves at the default
    /// `null = (== empty)` (`Scope/Base.hs:722-724`): equal to
    /// [`ScopeInfo::empty`] on the fields equality reads.  It does not look at
    /// the in-scope set, so it does not force it.
    pub fn is_null(&self) -> bool {
        thread_local! {
            static EMPTY: ScopeInfo = ScopeInfo::empty();
        }
        EMPTY.with(|e| self == e)
    }

    /// `emptyScopeInfo`.
    pub fn empty() -> ScopeInfo {
        ScopeInfo {
            current: ModuleName::none(),
            modules: OrdMap::unit(ModuleName::none(), Scope::empty()),
            vars_to_bind: Vec::new(),
            locals: Vec::new(),
            precedence: PrecedenceStack::default(),
            inverse: InverseMaps::default(),
            in_scope: LazyInScopeSet::default(),
            fixities: BTreeMap::new(),
            serial: 0,
        }
    }

    /// A copy for name lookup and printing (`inverseScopeLookupName`,
    /// `AbstractToConcrete`'s `makeEnv`), without `_scopeFixities`: neither
    /// reads them, and they are the one part whose clone is not cheap (a
    /// `BTreeMap`; the scope maps are persistent).  The type checker keeps one
    /// of these per `setScope`.
    pub fn for_printing(&self) -> ScopeInfo {
        ScopeInfo {
            current: self.current.clone(),
            modules: self.modules.clone(),
            vars_to_bind: self.vars_to_bind.clone(),
            locals: self.locals.clone(),
            precedence: self.precedence.clone(),
            inverse: self.inverse.clone(),
            in_scope: self.in_scope.clone(),
            fixities: BTreeMap::new(),
            serial: self.serial,
        }
    }

    /// The scope of a module known to be in this `ScopeInfo`.
    ///
    /// Panics where upstream's `fromMaybe __IMPOSSIBLE__` would.
    pub fn module_scope(&self, m: &ModuleName) -> &Scope {
        self.modules
            .get(m)
            .unwrap_or_else(|| panic!("module not in scope info: {m}"))
    }

    /// `updateVarsToBind`.
    pub fn update_vars_to_bind(&mut self, f: impl FnOnce(LocalVars) -> LocalVars) {
        self.vars_to_bind = f(std::mem::take(&mut self.vars_to_bind));
    }

    /// `setVarsToBind`.
    pub fn set_vars_to_bind(&mut self, vs: LocalVars) {
        self.vars_to_bind = vs;
    }

    /// `updateScopeLocals`.
    pub fn update_locals(&mut self, f: impl FnOnce(LocalVars) -> LocalVars) {
        self.locals = f(std::mem::take(&mut self.locals));
    }

    /// `setScopeLocals`.
    pub fn set_locals(&mut self, vs: LocalVars) {
        self.locals = vs;
    }
}

impl Default for ScopeInfo {
    fn default() -> ScopeInfo {
        ScopeInfo::empty()
    }
}

/// `instance KillRange ScopeInfo` is the identity upstream.
impl KillRange for ScopeInfo {
    fn kill_range(self) -> ScopeInfo {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Local variables                                                            */
/* -------------------------------------------------------------------------- */

/// `LocalVars`: an `AssocList C.Name LocalVar`.
pub type LocalVars = Vec<(CName, LocalVar)>;

/// For each bound variable, which binder introduced it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindingSource {
    /// `λ` (currently also used for `Π` and module parameters).
    LambdaBound,
    /// `f ... =`.
    ///
    /// The [`Hiding`](crate::common::Hiding) of pattern variables `{x}` and
    /// `{{x}}` is remembered because the pattern-synonym checker needs it; it
    /// is not serialised.
    PatternBound(Hiding),
    /// `let ... in`.
    LetBound,
    /// `| ... in q`.
    WithBound,
    /// Binding added to scope by a context-manipulating reflection primitive.
    MacroBound,
}

impl std::fmt::Display for BindingSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            BindingSource::LambdaBound => "local",
            BindingSource::PatternBound(_) => "pattern",
            BindingSource::LetBound => "let-bound",
            BindingSource::WithBound => "with-bound",
            BindingSource::MacroBound => "macro-bound",
        })
    }
}

/// A local variable, which an import can shadow.
///
/// A reference to a shadowed variable is a scope error, so the names that
/// shadow it are kept for the error message.
#[derive(Clone, Debug)]
pub struct LocalVar {
    /// `localVar`: unique ID of the local variable.
    pub var: Name,
    /// `localBindingSource`: which binder introduced it.
    pub binding_source: BindingSource,
    /// `localShadowedBy`: if non-empty, the variable is shadowed by these
    /// imports.
    pub shadowed_by: Vec<AbstractName>,
}

impl LocalVar {
    pub fn new(var: Name, binding_source: BindingSource) -> LocalVar {
        LocalVar {
            var,
            binding_source,
            shadowed_by: Vec::new(),
        }
    }

    /// `shadowLocal`: shadow a local name by a non-empty list of imports.
    pub fn shadow_local(mut self, ys: List1<AbstractName>) -> LocalVar {
        let mut shadowed = ys.into_vec();
        shadowed.append(&mut self.shadowed_by);
        self.shadowed_by = shadowed;
        self
    }

    /// `patternToModuleBound`: treat a pattern-bound variable as a module
    /// parameter.
    pub fn pattern_to_module_bound(mut self) -> LocalVar {
        if matches!(self.binding_source, BindingSource::PatternBound(_)) {
            self.binding_source = BindingSource::LambdaBound;
        }
        self
    }

    /// `notShadowedLocal`: the name of an unshadowed local variable.
    pub fn not_shadowed_local(&self) -> Option<&Name> {
        self.shadowed_by.is_empty().then_some(&self.var)
    }
}

/// Identity is the variable itself, as upstream's `Eq`/`Ord` `on localVar`.
impl PartialEq for LocalVar {
    fn eq(&self, other: &Self) -> bool {
        self.var == other.var
    }
}
impl Eq for LocalVar {}
impl PartialOrd for LocalVar {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for LocalVar {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.var.cmp(&other.var)
    }
}

/// Shadowed variables print with a leading `.`, as not in scope.
impl std::fmt::Display for LocalVar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.shadowed_by.is_empty() {
            write!(f, "{}", self.var)
        } else {
            write!(f, ".{}", self.var)
        }
    }
}

/// `notShadowedLocals`: all locals that are not shadowed *by imports*.
pub fn not_shadowed_locals(ls: &LocalVars) -> Vec<(CName, Name)> {
    ls.iter()
        .filter_map(|(c, x)| x.not_shadowed_local().map(|y| (c.clone(), y.clone())))
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Name spaces                                                                */
/* -------------------------------------------------------------------------- */

/// A `NameSpace` maps the concrete names the user can write to the abstract
/// fully qualified names the type checker wants to read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameSpace {
    /// `nsNames`: concrete names to abstract names.
    ///
    /// If this is part of a scope produced by an `ImportDirective`, the
    /// concrete names should (where possible) be those *of the directive*.
    /// E.g. if the directive says `using (x)`, the concrete `x` in the map
    /// should be that `x` rather than the `x` of the original scope.  This
    /// matters for the highlighting of the unused-imports warning.
    pub names: NamesInScope,
    /// `nsNameParts`: name parts to the abstract names they occur in.
    pub name_parts: NamePartsInScope,
    /// `nsModules`: concrete module names to abstract module names.
    pub modules: ModulesInScope,
    /// `nsInScope`: all abstract names targeted by a concrete name in scope.
    /// Computed by [`recompute_in_scope_sets`].
    pub in_scope: InScopeSet,
}

/// `ThingsInScope`.
pub type ThingsInScope<A> = OrdMap<CName, List1<A>>;
/// `NamesInScope`.
pub type NamesInScope = ThingsInScope<AbstractName>;
/// `NamePartsInScope`.
///
/// # Deviation from the Haskell original
///
/// Keyed by an interned [`Symbol`] rather than by `RawName = String`, per the
/// project-wide rule for identifiers.  The map is only ever consulted by key
/// (`namePartScopeLookup`) or folded into a `C.Name`-keyed map, so the change
/// of iteration order — symbol-creation order rather than alphabetical — is
/// not observable.
pub type NamePartsInScope = OrdMap<Symbol, NamesInScope>;
/// `ModulesInScope`.
pub type ModulesInScope = ThingsInScope<AbstractModule>;
/// `InScopeSet`.
pub type InScopeSet = OrdSet<std::rc::Rc<QName>>;

impl NameSpace {
    /// `emptyNameSpace`.
    ///
    /// Shares one per-thread empty value; see "Shared empty maps".
    pub fn empty() -> NameSpace {
        EMPTY_NAME_SPACE.with(|e| e.clone())
    }

    /// `mapNameSpace`.  Note that `nsNameParts` is passed through unchanged,
    /// exactly as upstream.
    pub fn map_name_space(
        self,
        fd: impl FnOnce(NamesInScope) -> NamesInScope,
        fm: impl FnOnce(ModulesInScope) -> ModulesInScope,
        fs: impl FnOnce(InScopeSet) -> InScopeSet,
    ) -> NameSpace {
        NameSpace {
            names: fd(self.names),
            name_parts: self.name_parts,
            modules: fm(self.modules),
            in_scope: fs(self.in_scope),
        }
    }

    /// `zipNameSpace`.
    pub fn zip_name_space(
        self,
        other: NameSpace,
        fd: impl FnOnce(NamesInScope, NamesInScope) -> NamesInScope,
        fnps: impl FnOnce(NamePartsInScope, NamePartsInScope) -> NamePartsInScope,
        fm: impl FnOnce(ModulesInScope, ModulesInScope) -> ModulesInScope,
        fs: impl FnOnce(InScopeSet, InScopeSet) -> InScopeSet,
    ) -> NameSpace {
        NameSpace {
            names: fd(self.names, other.names),
            name_parts: fnps(self.name_parts, other.name_parts),
            modules: fm(self.modules, other.modules),
            in_scope: fs(self.in_scope, other.in_scope),
        }
    }

    /// The `Null` instance.
    pub fn is_null(&self) -> bool {
        self.names.is_empty()
            && self.name_parts.is_empty()
            && self.modules.is_empty()
            && self.in_scope.is_empty()
    }
}

impl Default for NameSpace {
    fn default() -> NameSpace {
        NameSpace::empty()
    }
}

/// Which of the two maps of a [`NameSpace`] a type lives in.
///
/// Upstream this is the GADT `InScopeTag`, used for "some dependent-types
/// trickery"; here it is a plain associated constant on [`InScope`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InScopeTag {
    NameTag,
    ModuleTag,
}

/// The class of things a concrete name can resolve to: exactly
/// [`AbstractName`] and [`AbstractModule`].
pub trait InScope: Ord + Clone + Sized {
    /// `inScopeTag`.
    const TAG: InScopeTag;

    /// `inNameSpace`: select the name map or the module map.
    fn in_name_space(ns: &NameSpace) -> &ThingsInScope<Self>;

    /// The mutable counterpart of [`InScope::in_name_space`].
    fn in_name_space_mut(ns: &mut NameSpace) -> &mut ThingsInScope<Self>;

    /// How `scopeLookup'` turns a top-level import into a resolvent: a module
    /// name is one, a defined name is not.
    fn from_imported_module(m: ModuleName) -> Option<Self>;

    /// `setBindingSite` on the resolvent.
    fn set_binding_site_of(self, r: Range) -> Self;
}

impl InScope for AbstractName {
    const TAG: InScopeTag = InScopeTag::NameTag;
    fn in_name_space(ns: &NameSpace) -> &NamesInScope {
        &ns.names
    }
    fn in_name_space_mut(ns: &mut NameSpace) -> &mut NamesInScope {
        &mut ns.names
    }
    fn from_imported_module(_m: ModuleName) -> Option<Self> {
        None
    }
    fn set_binding_site_of(self, r: Range) -> Self {
        SetBindingSite::set_binding_site(self, r)
    }
}

impl InScope for AbstractModule {
    const TAG: InScopeTag = InScopeTag::ModuleTag;
    fn in_name_space(ns: &NameSpace) -> &ModulesInScope {
        &ns.modules
    }
    fn in_name_space_mut(ns: &mut NameSpace) -> &mut ModulesInScope {
        &mut ns.modules
    }
    fn from_imported_module(m: ModuleName) -> Option<Self> {
        Some(AbstractModule {
            name: m,
            lineage: WhyInScope::Defined,
        })
    }
    fn set_binding_site_of(self, r: Range) -> Self {
        SetBindingSite::set_binding_site(self, r)
    }
}

/// Non-dependent tag for name or module.  `NameOrModule`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NameOrModule {
    NameNotModule,
    ModuleNotName,
}

/* -------------------------------------------------------------------------- */
/* Operator parsing                                                           */
/* -------------------------------------------------------------------------- */

/// Names that are relevant to operator parsing.  `OperatorScope`/`OpScope`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorScope {
    /// `osHasOps`: are there any operators or notations in scope?
    pub has_ops: bool,
    /// `osScope`: all relevant names in global scope.
    pub scope: BTreeMap<CQName, List1<AbstractName>>,
    /// `osLocals`: relevant names in local scope.
    pub locals: Vec<(CName, Name)>,
}

impl OperatorScope {
    /// The `Null` instance's `empty`.
    pub fn empty() -> OperatorScope {
        OperatorScope {
            has_ops: false,
            scope: BTreeMap::new(),
            locals: Vec::new(),
        }
    }

    pub fn is_null(&self) -> bool {
        !self.has_ops && self.scope.is_empty() && self.locals.is_empty()
    }
}

impl Default for OperatorScope {
    fn default() -> OperatorScope {
        OperatorScope::empty()
    }
}

/* -------------------------------------------------------------------------- */
/* Live names and copy trimming                                               */
/* -------------------------------------------------------------------------- */

/// A set of module and definition names that were explicitly referred to
/// during scope checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiveNames {
    /// We encountered these names during scope checking, so they should be
    /// preserved.
    SomeLiveNames {
        modules: BTreeSet<ModuleName>,
        names: BTreeSet<QName>,
    },
    /// An interaction point can see this copy, so every name must be
    /// preserved.
    AllLiveNames,
}

impl LiveNames {
    /// `mempty`.
    pub fn empty() -> LiveNames {
        LiveNames::SomeLiveNames {
            modules: BTreeSet::new(),
            names: BTreeSet::new(),
        }
    }

    /// The `Semigroup` instance.
    pub fn append(self, other: LiveNames) -> LiveNames {
        match (self, other) {
            (LiveNames::AllLiveNames, _) => LiveNames::AllLiveNames,
            (_, LiveNames::AllLiveNames) => LiveNames::AllLiveNames,
            (
                LiveNames::SomeLiveNames {
                    modules: a,
                    names: b,
                },
                LiveNames::SomeLiveNames {
                    modules: a2,
                    names: b2,
                },
            ) => LiveNames::SomeLiveNames {
                modules: a.into_iter().chain(a2).collect(),
                names: b.into_iter().chain(b2).collect(),
            },
        }
    }

    /// `isNameAlive`.
    ///
    /// Note: a qualified name can be kept alive by liveness of any of the
    /// modules it belongs to.
    pub fn is_name_alive(&self, qn: &QName) -> bool {
        match self {
            LiveNames::AllLiveNames => true,
            LiveNames::SomeLiveNames { names, .. } => {
                names.contains(qn) || self.is_module_alive(&qn.module_name)
            }
        }
    }

    /// `isModuleAlive`: is the module, or one of its parents, in the set?
    pub fn is_module_alive(&self, m: &ModuleName) -> bool {
        match self {
            LiveNames::AllLiveNames => true,
            LiveNames::SomeLiveNames { modules, .. } => {
                let xs = m.to_list();
                (0..=xs.len()).any(|i| modules.contains(&ModuleName::from_list(xs[..i].to_vec())))
            }
        }
    }
}

impl Default for LiveNames {
    fn default() -> LiveNames {
        LiveNames::empty()
    }
}

impl std::fmt::Display for LiveNames {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LiveNames::AllLiveNames => f.write_str("*"),
            LiveNames::SomeLiveNames { modules, names } => {
                writeln!(f, "{{mods:  {}", show_list(modules))?;
                write!(f, " names: {}}}", show_list(names))
            }
        }
    }
}

fn show_list<T: std::fmt::Display>(xs: impl IntoIterator<Item = T>) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&x.to_string());
    }
    s.push(']');
    s
}

/* -------------------------------------------------------------------------- */
/* Unused imports                                                             */
/* -------------------------------------------------------------------------- */

/// Information gathered during scope checking for the unused-imports warning
/// when a module is opened.
#[derive(Clone, Debug, Default)]
pub struct OpenedModule {
    /// `openedRange`: range of the `open` keyword.
    pub range: crate::common::KwRange,
    /// `openedParent`: parent module into which we merged the opened module.
    pub parent: ModuleName,
    /// `openedModule`: the module we opened.
    pub module: ModuleName,
    /// `openedHasDir`: whether the `open` comes with `using` or `renaming`.
    pub has_dir: bool,
    /// `openedScope`: the scope imported by the `open`.
    ///
    /// The keys should be the concrete names of the opening directive, if one
    /// was given.
    pub scope: NamesInScope,
}

impl OpenedModule {
    /// The `Null` instance: only the imported scope counts.
    pub fn is_null(&self) -> bool {
        self.scope.is_empty()
    }
}

/// Information gathered during scope checking for the unused-imports warning.
///
/// # Deviation from the Haskell original
///
/// The `IntMap`s are keyed by the *character offset* of the concrete name in
/// the file (`rangeToPosPos`), so they are dense-ish integer maps;
/// `BTreeMap<u32, _>` keeps the ordered-traversal behaviour that
/// `IntMap.foldrWithKey` relies on.
#[derive(Clone, Debug, Default)]
pub struct UnusedImportsState {
    /// `unambiguousLookups`: names unambiguously resolved from a concrete name
    /// in the source.
    pub unambiguous_lookups: Vec<AbstractName>,
    /// `ambiguousLookups`: names ambiguously resolved from a concrete name,
    /// stored with their position in the file so that the disambiguation the
    /// type checker later performs can be matched up with them.
    pub ambiguous_lookups: BTreeMap<u32, List2<AbstractName>>,
    /// `openedModules`: log of module `open`s with the names they brought into
    /// scope.
    pub opened_modules: BTreeMap<u32, OpenedModule>,
}

impl UnusedImportsState {
    /// The `Null` instance.
    pub fn is_null(&self) -> bool {
        self.unambiguous_lookups.is_empty()
            && self.ambiguous_lookups.is_empty()
            && self.opened_modules.is_empty()
    }
}

/// `Agda.Utils.List2`: a list with at least two elements.
///
/// `crate::concrete::List2` is the same type, but this module must not depend
/// on the concrete syntax tree, only on concrete *names*.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct List2<T>(Vec<T>);

impl<T> List2<T> {
    /// Fails unless there are at least two elements.
    pub fn from_vec(xs: Vec<T>) -> Option<List2<T>> {
        (xs.len() >= 2).then_some(List2(xs))
    }

    pub fn new(x: T, y: T, mut rest: Vec<T>) -> List2<T> {
        let mut xs = vec![x, y];
        xs.append(&mut rest);
        List2(xs)
    }

    /// `List2.fromList1Maybe`.
    pub fn from_list1(xs: List1<T>) -> Option<List2<T>> {
        List2::from_vec(xs.into_vec())
    }

    pub fn as_slice(&self) -> &[T] {
        &self.0
    }

    pub fn into_vec(self) -> Vec<T> {
        self.0
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.0.iter()
    }
}

/* -------------------------------------------------------------------------- */
/* Decorated names                                                            */
/* -------------------------------------------------------------------------- */
//
// `KindOfName`, `WhyInScope`, `AbstractName`, `AbstractModule` and
// `NameMetadata` are in `crate::abstract_syntax::name`, following upstream's
// `Agda.Syntax.Abstract.Name`.  What follows are the *operations* on them,
// which upstream keeps here.

/// `defNameKinds`: all kinds of regular definitions.
pub const DEF_NAME_KINDS: &[KindOfName] = &[
    KindOfName::DataName,
    KindOfName::RecName,
    KindOfName::FunName,
    KindOfName::AxiomName,
    KindOfName::PrimName,
    KindOfName::OtherDefName,
];

/// `isDefName`, i.e. `(>= DataName)`.
pub fn is_def_name(k: KindOfName) -> bool {
    k >= KindOfName::DataName
}

/// `conLikeNameKinds`: constructors and pattern synonyms.
pub const CON_LIKE_NAME_KINDS: &[KindOfName] = &[
    KindOfName::ConName,
    KindOfName::CoConName,
    KindOfName::PatternSynName,
];

/// `isConName`.
pub fn is_con_name(k: KindOfName) -> Option<Induction> {
    match k {
        KindOfName::ConName => Some(Induction::Inductive),
        KindOfName::CoConName => Some(Induction::CoInductive),
        _ => None,
    }
}

/// `conKindOfName`.
pub fn con_kind_of_name(i: Induction) -> KindOfName {
    match i {
        Induction::Inductive => KindOfName::ConName,
        Induction::CoInductive => KindOfName::CoConName,
    }
}

/// `conKindOfName'`: for an ambiguous constructor we may have both
/// alternatives; default to `ConName`.
pub fn con_kind_of_name_(is: impl IntoIterator<Item = Induction>) -> KindOfName {
    con_kind_of_name(approx_con_induction(is))
}

/// `approxConInduction`: default to `Inductive`.
pub fn approx_con_induction(is: impl IntoIterator<Item = Induction>) -> Induction {
    exact_con_induction(is).unwrap_or(Induction::Inductive)
}

/// `exactConInduction`: `Just` only if unambiguous.
pub fn exact_con_induction(is: impl IntoIterator<Item = Induction>) -> Option<Induction> {
    let v: Vec<Induction> = is.into_iter().collect();
    match v.as_slice() {
        [Induction::CoInductive] => Some(Induction::CoInductive),
        [Induction::Inductive] => Some(Induction::Inductive),
        _ => None,
    }
}

/// `exactConName`: only return a `[Co]ConName` if there is no ambiguity.
pub fn exact_con_name(is: impl IntoIterator<Item = Induction>) -> Option<KindOfName> {
    exact_con_induction(is).map(con_kind_of_name)
}

/// A set of [`KindOfName`], for the sake of [`KindsOfNames::contains`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KindsOfNames {
    AllKindsOfNames,
    /// Only these kinds.
    SomeKindsOfNames(BTreeSet<KindOfName>),
    /// All but these kinds.
    ExceptKindsOfNames(BTreeSet<KindOfName>),
}

impl KindsOfNames {
    /// `allKindsOfNames`.
    pub fn all() -> KindsOfNames {
        KindsOfNames::AllKindsOfNames
    }

    /// `someKindsOfNames`.
    pub fn some(ks: impl IntoIterator<Item = KindOfName>) -> KindsOfNames {
        KindsOfNames::SomeKindsOfNames(ks.into_iter().collect())
    }

    /// `exceptKindsOfNames`.
    pub fn except(ks: impl IntoIterator<Item = KindOfName>) -> KindsOfNames {
        KindsOfNames::ExceptKindsOfNames(ks.into_iter().collect())
    }

    /// `elemKindsOfNames`.
    pub fn contains(&self, k: KindOfName) -> bool {
        match self {
            KindsOfNames::AllKindsOfNames => true,
            KindsOfNames::SomeKindsOfNames(ks) => ks.contains(&k),
            KindsOfNames::ExceptKindsOfNames(ks) => !ks.contains(&k),
        }
    }
}

/// Decorate something with a [`KindOfName`].  `WithKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct WithKind<A> {
    /// `theKind`.
    pub kind: KindOfName,
    /// `kindedThing`.
    pub thing: A,
}

impl<A> WithKind<A> {
    pub fn new(kind: KindOfName, thing: A) -> WithKind<A> {
        WithKind { kind, thing }
    }

    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> WithKind<B> {
        WithKind {
            kind: self.kind,
            thing: f(self.thing),
        }
    }
}

/// What a concrete name resolved to.  `ResolvedName`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedName {
    /// Local variable bound by λ, Π, module telescope, pattern or `let`.
    ///
    /// The name is boxed: it is by far the largest payload of the enum, and
    /// `ResolvedName` is returned by value from every name lookup.
    VarName {
        /// `resolvedVar`.
        var: Box<Name>,
        /// `resolvedBindingSource`: what kind of binder?
        binding_source: BindingSource,
    },
    /// Function, data/record type, postulate.
    ///
    /// The `anameKind` can be a def name, `MacroName` or `QuotableName`.
    DefinedName(Access, Box<AbstractName>, Suffix),
    /// Record field name.  Distinguished so that copatterns parse.
    ///
    /// Invariant: `anameKind == FldName` for all of them.
    FieldName(List1<AbstractName>),
    /// Data or record constructor name.
    ConstructorName(
        /// `Inductive`, `CoInductive`, or both.  Upstream's `Set1 Induction`.
        BTreeSet<Induction>,
        /// Invariant: `isConName . anameKind` holds for all of them.
        List1<AbstractName>,
    ),
    /// Name of a pattern synonym.
    ///
    /// Invariant: `anameKind == PatternSynName` for all of them.
    PatternSynResName(List1<AbstractName>),
    /// Unbound name.
    UnknownName,
}

impl std::fmt::Display for ResolvedName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ResolvedName::VarName {
                var,
                binding_source,
            } => write!(f, "{binding_source} variable {var}"),
            ResolvedName::DefinedName(a, x, s) => write!(f, "{a} {x}{s}"),
            ResolvedName::FieldName(xs) => write!(f, "field {}", show_list(xs.iter())),
            ResolvedName::ConstructorName(_, xs) => {
                write!(f, "constructor {}", show_list(xs.iter()))
            }
            ResolvedName::PatternSynResName(x) => write!(f, "pattern {}", show_list(x.iter())),
            ResolvedName::UnknownName => f.write_str("<unknown name>"),
        }
    }
}

/// Why is a resolved name ambiguous?  What did it resolve to?
///
/// Invariant, statically enforced by the shapes below: at least two resolvents
/// in total.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AmbiguousNameReason {
    /// The name resolves both to a local variable and to some declared names.
    ///
    /// The local variable is boxed to keep the two variants the same size.
    AmbiguousLocalVar(Box<LocalVar>, List1<AbstractName>),
    /// The name resolves to at least two declared names.
    AmbiguousDeclName(List2<AbstractName>),
}

impl AmbiguousNameReason {
    /// `ambiguousNamesInReason`: the flat list of ambiguous names.
    pub fn names(&self) -> List2<QName> {
        match self {
            AmbiguousNameReason::AmbiguousLocalVar(y, xs) => {
                let mut v = vec![y.var.clone().qualify_()];
                v.extend(xs.iter().map(|a| a.name.clone()));
                List2::from_vec(v).expect("a local variable plus at least one name")
            }
            AmbiguousNameReason::AmbiguousDeclName(xs) => {
                List2::from_vec(xs.iter().map(|a| a.name.clone()).collect())
                    .expect("at least two names")
            }
        }
    }
}

/// A failure in name resolution: the reason a name which *is* in scope could
/// not be returned from `tryResolveName`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameResolutionError {
    /// Ambiguous names are not supported in this situation.
    IllegalAmbiguity(AmbiguousNameReason),
    /// The name was `Foo.constructor`, and `Foo` is in scope but is not a
    /// record.
    ConstrOfNonRecord(CQName, ResolvedName),
}

/// Everything `explainWhyInScope` needs to say how a name got into scope.
#[derive(Clone, Debug)]
pub struct WhyInScopeData {
    /// The name `x` this explanation is about.
    pub name: CQName,
    /// The directory in which the current module resides.
    pub dir: String,
    /// The local variable that `x` could denote, if any.
    pub local: Option<LocalVar>,
    /// The defined names that `x` could denote.
    pub names: Vec<AbstractName>,
    /// The modules that `x` could denote.
    pub modules: Vec<AbstractModule>,
}

impl WhyInScopeData {
    /// `whyInScopeDataFromAmbiguousQName`.
    pub fn from_ambiguous_qname(
        q: CQName,
        x: &crate::abstract_syntax::name::AmbiguousQName,
    ) -> Option<WhyInScopeData> {
        let xs: Vec<AbstractName> = x.amb_abstract_names().into_iter().cloned().collect();
        (!xs.is_empty()).then(|| WhyInScopeData {
            name: q,
            dir: String::new(),
            local: None,
            names: xs,
            modules: Vec::new(),
        })
    }

    /// `whyInScopeDataFromAbstractName`.
    pub fn from_abstract_name(q: CQName, x: AbstractName) -> WhyInScopeData {
        WhyInScopeData {
            name: q,
            dir: String::new(),
            local: None,
            names: vec![x],
            modules: Vec::new(),
        }
    }

    /// `whyInScopeDataFromAmbiguousNameReason`.
    pub fn from_ambiguous_name_reason(q: CQName, r: AmbiguousNameReason) -> WhyInScopeData {
        match r {
            AmbiguousNameReason::AmbiguousLocalVar(x, ys) => WhyInScopeData {
                name: q,
                dir: String::new(),
                local: Some(*x),
                names: ys.into_vec(),
                modules: Vec::new(),
            },
            AmbiguousNameReason::AmbiguousDeclName(ys) => WhyInScopeData {
                name: q,
                dir: String::new(),
                local: None,
                names: ys.into_vec(),
                modules: Vec::new(),
            },
        }
    }
}

/// The noun `explainWhyInScope` uses for a kind of name.
///
/// # Deviation from the Haskell original
///
/// This is `pKind`, a local function of `explainWhyInScope` in
/// `Agda.TypeChecking.Errors`, which cannot be ported until `agda-tc` exists.
/// The wording is asserted by golden tests, so it is kept next to the type it
/// describes rather than reinvented later.
pub fn kind_of_name_noun(k: KindOfName) -> &'static str {
    match k {
        KindOfName::ConName => "constructor",
        KindOfName::CoConName => "coinductive constructor",
        KindOfName::FldName => "record field",
        KindOfName::PatternSynName => "pattern synonym",
        KindOfName::GeneralizeName => "generalizable variable",
        KindOfName::DisallowedGeneralizeName => "generalizable variable from let open",
        KindOfName::MacroName => "macro name",
        KindOfName::QuotableName => "quotable name",
        KindOfName::DataName => "data type",
        KindOfName::RecName => "record type",
        KindOfName::AxiomName => "postulate",
        KindOfName::PrimName => "primitive function",
        KindOfName::FunName => "defined name",
        KindOfName::OtherDefName => "defined name",
    }
}

/// The `- its definition at ...` / `- the opening of ... at ...` chain that
/// `explainWhyInScope` prints under a name.
///
/// # Deviation from the Haskell original
///
/// `pWhy` in `Agda.TypeChecking.Errors`.  Only the `$$`-separated lines are
/// produced here — the enclosing `sep`/`nest` layout is width-dependent and
/// belongs with the `Doc` type.  Note that an `Opened` step through an
/// anonymous module is skipped, exactly as upstream.
pub fn why_in_scope_lines(binding_site: &Range, why: &WhyInScope) -> Vec<String> {
    let mut out = Vec::new();
    let mut why = why;
    loop {
        match why {
            WhyInScope::Defined => {
                out.push(format!("- its definition at {binding_site}"));
                return out;
            }
            WhyInScope::Opened(m, w) => {
                // `pWhy r (Opened (C.QName x) w) | isNoName x = pWhy r w`
                let skip = match m {
                    CQName::QName(x) => x.is_no_name(),
                    CQName::Qual(..) => false,
                };
                if !skip {
                    out.push(format!("- the opening of {m} at {}", m.range()));
                }
                why = w;
            }
            WhyInScope::Applied(m, w) => {
                out.push(format!("- the application of {m} at {}", m.range()));
                why = w;
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Operations on name and module maps                                         */
/* -------------------------------------------------------------------------- */

/// `Data.List.union`: the elements of `xs`, then those of `ys` not already
/// there (after removing duplicates from `ys`).
fn list_union<T: PartialEq + Clone>(xs: &[T], ys: &[T]) -> Vec<T> {
    let mut rest: Vec<T> = Vec::new();
    for y in ys {
        if !rest.contains(y) {
            rest.push(y.clone());
        }
    }
    for x in xs {
        if let Some(i) = rest.iter().position(|y| y == x) {
            rest.remove(i);
        }
    }
    let mut out = xs.to_vec();
    out.append(&mut rest);
    out
}

/// `List1.union`: `(a :| as) `union` bs = a :| List.union as (filter (/= a) bs)`.
pub fn list1_union<T: PartialEq + Clone>(xs: List1<T>, ys: List1<T>) -> List1<T> {
    let (head, tail) = xs.into_head_tail();
    let ys: Vec<T> = ys.into_vec().into_iter().filter(|y| *y != head).collect();
    List1::cons(head, list_union(&tail, &ys))
}

/// `mergeNames = Map.unionWith List1.union`.
pub fn merge_names<A: InScope>(xs: ThingsInScope<A>, ys: ThingsInScope<A>) -> ThingsInScope<A> {
    xs.union_with_left(ys, list1_union)
}

/// `mergeNamesMany = Map.unionsWith List1.union`.
pub fn merge_names_many<A: InScope>(
    xss: impl IntoIterator<Item = ThingsInScope<A>>,
) -> ThingsInScope<A> {
    xss.into_iter()
        .fold(A::in_name_space(&NameSpace::empty()).clone(), |a, b| a.union_with(b, list1_union))
}

/* -------------------------------------------------------------------------- */
/* General operations on scopes                                               */
/* -------------------------------------------------------------------------- */

impl Scope {
    /// `mapScope`: map functions over the names and modules in a scope.
    pub fn map_scope(
        self,
        mut fd: impl FnMut(NameSpaceId, NamesInScope) -> NamesInScope,
        mut fm: impl FnMut(NameSpaceId, ModulesInScope) -> ModulesInScope,
        mut fs: impl FnMut(NameSpaceId, InScopeSet) -> InScopeSet,
    ) -> Scope {
        self.update_name_spaces(|nsid, ns| {
            ns.map_name_space(|d| fd(nsid, d), |m| fm(nsid, m), |s| fs(nsid, s))
        })
    }

    /// `mapScope_`: the same function for all name spaces.
    pub fn map_scope_(
        self,
        mut fd: impl FnMut(NamesInScope) -> NamesInScope,
        mut fm: impl FnMut(ModulesInScope) -> ModulesInScope,
        mut fs: impl FnMut(InScopeSet) -> InScopeSet,
    ) -> Scope {
        self.map_scope(|_, d| fd(d), |_, m| fm(m), |_, s| fs(s))
    }

    /// `mapScopeNS`: apply the functions only to the given name space.
    pub fn map_scope_ns(
        self,
        nsid: NameSpaceId,
        fd: impl FnOnce(NamesInScope) -> NamesInScope,
        fm: impl FnOnce(ModulesInScope) -> ModulesInScope,
        fs: impl FnOnce(InScopeSet) -> InScopeSet,
    ) -> Scope {
        self.modify_name_space(nsid, |ns| ns.map_name_space(fd, fm, fs))
    }

    /// `setNameSpace`: replace a particular name space.
    pub fn set_name_space(self, nsid: NameSpaceId, ns: NameSpace) -> Scope {
        self.modify_name_space(nsid, |_| ns)
    }

    /// `modifyNameSpace`.
    pub fn modify_name_space(
        mut self,
        nsid: NameSpaceId,
        f: impl FnOnce(NameSpace) -> NameSpace,
    ) -> Scope {
        let ns = std::mem::take(&mut self.name_spaces[nsid.index()]);
        self.name_spaces[nsid.index()] = f(ns);
        self
    }

    /// `zipScope`: zip two scopes.  The result has the name of the first.
    ///
    /// Upstream checks with `__IMPOSSIBLE__` that the two name-space lists line
    /// up; here they line up by construction.
    pub fn zip_scope(
        self,
        other: Scope,
        mut fd: impl FnMut(NameSpaceId, NamesInScope, NamesInScope) -> NamesInScope,
        mut fnps: impl FnMut(NameSpaceId, NamePartsInScope, NamePartsInScope) -> NamePartsInScope,
        mut fm: impl FnMut(NameSpaceId, ModulesInScope, ModulesInScope) -> ModulesInScope,
        mut fs: impl FnMut(NameSpaceId, InScopeSet, InScopeSet) -> InScopeSet,
    ) -> Scope {
        let Scope {
            name,
            parents,
            name_spaces: nss1,
            imports: imp1,
            datatype_module,
        } = self;
        let Scope {
            name_spaces: nss2,
            imports: imp2,
            ..
        } = other;
        let mut it1 = nss1.into_iter();
        let mut it2 = nss2.into_iter();
        let name_spaces = NameSpaceId::ALL.map(|nsid| {
            let ns1 = it1.next().expect("three name spaces");
            let ns2 = it2.next().expect("three name spaces");
            ns1.zip_name_space(
                ns2,
                |a, b| fd(nsid, a, b),
                |a, b| fnps(nsid, a, b),
                |a, b| fm(nsid, a, b),
                |a, b| fs(nsid, a, b),
            )
        });
        Scope {
            name,
            parents,
            name_spaces,
            // `Map.union` is left-biased.
            imports: map_union_left(imp1, imp2),
            datatype_module,
        }
    }

    /// `zipScope_`: the same functions for all name spaces.
    pub fn zip_scope_(
        self,
        other: Scope,
        mut fd: impl FnMut(NamesInScope, NamesInScope) -> NamesInScope,
        mut fnps: impl FnMut(NamePartsInScope, NamePartsInScope) -> NamePartsInScope,
        mut fm: impl FnMut(ModulesInScope, ModulesInScope) -> ModulesInScope,
        mut fs: impl FnMut(InScopeSet, InScopeSet) -> InScopeSet,
    ) -> Scope {
        self.zip_scope(
            other,
            |_, a, b| fd(a, b),
            |_, a, b| fnps(a, b),
            |_, a, b| fm(a, b),
            |_, a, b| fs(a, b),
        )
    }

    /// `recomputeInScopeSets`: recompute the `inScope` sets from the name maps.
    pub fn recompute_in_scope_sets(self) -> Scope {
        self.update_name_spaces(|_, mut ns| {
            ns.in_scope = ns
                .names
                .values()
                .flat_map(|xs| xs.iter().map(|n| std::rc::Rc::new(n.name.clone())))
                .collect();
            ns
        })
    }

    /// `filterScope`: keep only concrete names matching the predicates, the
    /// first for names and the second for modules.
    pub fn filter_scope(
        self,
        mut pd: impl FnMut(&CName) -> bool,
        mut pm: impl FnMut(&CName) -> bool,
    ) -> Scope {
        // As upstream: there is not enough information in the in-scope set to
        // update it incrementally, so recompute it from the name map.
        self.map_scope_(
            |m| m.into_iter().filter(|(k, _)| pd(k)).collect(),
            |m| m.into_iter().filter(|(k, _)| pm(k)).collect(),
            |s| s,
        )
        .recompute_in_scope_sets()
    }

    /// `mapScopeMaybe`: filter *and rewrite* the concrete names.
    ///
    /// As with `Map.fromList`, a later key wins if two keys are mapped
    /// together.
    pub fn map_scope_maybe(
        self,
        mut pd: impl FnMut(&CName) -> Option<CName>,
        mut pm: impl FnMut(&CName) -> Option<CName>,
    ) -> Scope {
        self.map_scope_(
            |m| {
                m.into_iter()
                    .filter_map(|(k, v)| pd(&k).map(|k| (k, v)))
                    .collect()
            },
            |m| {
                m.into_iter()
                    .filter_map(|(k, v)| pm(&k).map(|k| (k, v)))
                    .collect()
            },
            |s| s,
        )
        .recompute_in_scope_sets()
    }

    /// `allNamesInScope`: all names (or all modules) in a scope.
    pub fn all_names_in_scope<A: InScope>(&self) -> ThingsInScope<A> {
        merge_names_many(
            self.name_spaces
                .iter()
                .map(|ns| A::in_name_space(ns).clone()),
        )
    }

    /// `allNamesInScope'`: as [`Scope::all_names_in_scope`], with the [`Access`]
    /// of the name space each name came from.
    pub fn all_names_in_scope_with_access<A: InScope>(&self) -> ThingsInScope<(A, Access)> {
        self.name_spaces_with_id()
            .map(|(nsid, ns)| {
                let acc = name_space_access(nsid);
                A::in_name_space(ns)
                    .iter()
                    .map(|(k, xs)| (k.clone(), xs.clone().map(|x| (x, acc.clone()))))
                    .collect::<ThingsInScope<(A, Access)>>()
            })
            .fold(OrdMap::new(), |a, b| a.union_with(b, list1_union))
    }

    /// `findNameInScope`: look up a single name in this scope.
    ///
    /// Equivalent to looking the name up in
    /// [`Scope::all_names_in_scope_with_access`], but without building the
    /// merged map.
    pub fn find_name_in_scope<A: InScope>(&self, n: &CName) -> Vec<(A, Access)> {
        let mut out = Vec::new();
        for (nsid, ns) in self.name_spaces_with_id() {
            if let Some(xs) = A::in_name_space(ns).get(n) {
                let acc = name_space_access(nsid);
                out.extend(xs.iter().map(|x| (x.clone(), acc.clone())));
            }
        }
        out
    }

    /// `exportedNamesInScope`: the scope's non-private names.
    pub fn exported_names_in_scope<A: InScope>(&self) -> ThingsInScope<A> {
        self.names_in_scope(&[NameSpaceId::PublicNS, NameSpaceId::ImportedNS])
    }

    /// `namesInScope`: the names in the given name spaces.
    pub fn names_in_scope<A: InScope>(&self, ids: &[NameSpaceId]) -> ThingsInScope<A> {
        merge_names_many(
            ids.iter()
                .map(|&nsid| A::in_name_space(self.name_space(nsid)).clone()),
        )
    }

    /// `allThingsInScope`.
    pub fn all_things_in_scope(&self) -> NameSpace {
        NameSpace {
            names: self.all_names_in_scope(),
            name_parts: empty_name_parts(),
            modules: self.all_names_in_scope(),
            in_scope: self.name_spaces.iter().fold(empty_in_scope_set(), |a, ns| {
                set_union_left(a, ns.in_scope.clone())
            }),
        }
    }

    /// `thingsInScope`.
    pub fn things_in_scope(&self, fs: &[NameSpaceId]) -> NameSpace {
        NameSpace {
            names: self.names_in_scope(fs),
            name_parts: empty_name_parts(),
            modules: self.names_in_scope(fs),
            in_scope: fs.iter().fold(empty_in_scope_set(), |a, &nsid| {
                set_union_left(a, self.name_space(nsid).in_scope.clone())
            }),
        }
    }

    /// `setScopeAccess`: move all names in a scope to the given name space
    /// (except never move from `Imported` to `Public`).
    pub fn set_scope_access(self, a: NameSpaceId) -> Scope {
        let one = self.all_things_in_scope();
        let imp = self.things_in_scope(&[NameSpaceId::ImportedNS]);
        let noimp = self.things_in_scope(&[NameSpaceId::PublicNS, NameSpaceId::PrivateNS]);
        self.update_name_spaces(|b, _| match (a, b) {
            (NameSpaceId::PublicNS, NameSpaceId::PublicNS) => noimp.clone(),
            (NameSpaceId::PublicNS, NameSpaceId::ImportedNS) => imp.clone(),
            _ if a == b => one.clone(),
            _ => NameSpace::empty(),
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Left-biased unions                                                         */
/* -------------------------------------------------------------------------- */
//
// # Deviation from the Haskell original
//
// `Data.Map.union` and `Data.Set.union` are *left*-biased: on a collision the
// value (or the stored element) from the left argument survives.  `im` 15.1.0's
// `OrdMap::union` and `OrdSet::union` are not: both start by swapping so that
// the *larger* operand is the one mutated, and then insert with
// `entry().or_insert()` / `insert()` respectively, which picks the wrong side
// whenever the right operand is the larger one.  (`union_with` does not have
// the bug for the value: it flips its function along with the operands.  It
// does for the *key*, which it takes from the smaller map; two equal concrete
// names can differ in their ranges, so the merges of scopes use
// `PMap::union_with_left`, which keeps the left key as `Data.Map.unionWith`
// does.)
//
// These two helpers do what the Haskell does, keeping the swap so that the
// larger operand is still the one added to.

/// `Data.Map.union`: left-biased.
fn map_union_left<K: Ord + Clone, V: Clone>(a: OrdMap<K, V>, b: OrdMap<K, V>) -> OrdMap<K, V> {
    a.union_with_left(b, |x, _| x)
}

/// `Data.Set.union`: left-biased.
fn set_union_left<A: Ord + Clone>(a: OrdSet<A>, b: OrdSet<A>) -> OrdSet<A> {
    if a.len() >= b.len() {
        let mut out = a;
        for x in b {
            if !out.contains(&x) {
                out.insert(x);
            }
        }
        out
    } else {
        // `insert` replaces, so inserting the left operand's elements into the
        // right one keeps the left operand's copies: still left-biased.
        let mut out = b;
        for x in a {
            out.insert(x);
        }
        out
    }
}

/// Are `a` and `b` the same scope *by sharing*: equal names, parents and
/// kind, and every map the same persistent node?  A cheap sufficient test
/// for `a == b`, under which `mergeScope a b = a` (every combining function
/// of [`merge_scope`] is idempotent: `mergeNames`, left-biased unions).
pub fn scope_shared_eq(a: &Scope, b: &Scope) -> bool {
    a.name == b.name
        && a.parents == b.parents
        && a.datatype_module == b.datatype_module
        && a.imports.ptr_eq(&b.imports)
        && a.name_spaces.iter().zip(b.name_spaces.iter()).all(|(x, y)| {
            x.names.ptr_eq(&y.names)
                && x.name_parts.ptr_eq(&y.name_parts)
                && x.modules.ptr_eq(&y.modules)
        })
}

/// [`scope_shared_eq`], with the `inScope` sets shared too: every field
/// [`merge_scope`] reads.  What `ScopeM::merged_imports` compares by.
pub fn scope_all_shared(a: &Scope, b: &Scope) -> bool {
    scope_shared_eq(a, b)
        && a.name_spaces
            .iter()
            .zip(b.name_spaces.iter())
            .all(|(x, y)| x.in_scope.ptr_eq(&y.in_scope))
}

/// `mergeScope`: merge two scopes.  The result has the name of the first.
pub fn merge_scope(s1: Scope, s2: Scope) -> Scope {
    s1.zip_scope_(
        s2,
        merge_names,
        // The `Semigroup` on `NamesInScope` is `Data.Map`'s, i.e. a
        // left-biased union, not `mergeNames`.
        |m, m2| m.union_with_left(m2, map_union_left),
        merge_names,
        set_union_left,
    )
}

/// `mergeScopes`: merge a non-empty list of scopes.  The result has the name of
/// the first scope in the list.
///
/// Panics on the empty list, where upstream has `__IMPOSSIBLE__`.
pub fn merge_scopes(ss: Vec<Scope>) -> Scope {
    let mut it = ss.into_iter().rev();
    let last = it.next().expect("mergeScopes: empty list");
    it.fold(last, |acc, s| merge_scope(s, acc))
}

/* -------------------------------------------------------------------------- */
/* Specific operations on scopes                                              */
/* -------------------------------------------------------------------------- */

/// `addNameToNameParts`: record `y` under every operator part and notation part
/// of the concrete name `x`.
pub fn add_name_to_name_parts(
    x: &CName,
    y: &AbstractName,
    nps: NamePartsInScope,
) -> NamePartsInScope {
    // Operator parts of the name itself: only if the name has holes.
    let parts = x.name_parts();
    let name_op_parts: Vec<Symbol> = if parts.iter().any(|p| p.is_hole()) {
        parts.iter().filter_map(|p| p.id()).collect()
    } else {
        Vec::new()
    };

    // Name parts of the associated notation, if there is one.
    let notation_parts: Vec<Symbol> = crate::notation::string_parts(&y.name.name.fixity.notation);

    let all_parts = if notation_parts.is_empty() {
        name_op_parts
    } else {
        let mut v = name_op_parts;
        v.extend(notation_parts);
        v
    };

    all_parts.into_iter().fold(nps, |acc, part| {
        acc.alter(
            |old| {
                Some(match old {
                    None => OrdMap::unit(x.clone(), List1::singleton(y.clone())),
                    Some(inner) => inner.alter(
                        |v| {
                            Some(match v {
                                None => List1::singleton(y.clone()),
                                Some(old) => list1_union(old, List1::singleton(y.clone())),
                            })
                        },
                        x.clone(),
                    ),
                })
            },
            part,
        )
    })
}

impl Scope {
    /// `addNamePartsToScope`: add all associated name parts of a name
    /// (operator parts, notation parts) to the scope.
    pub fn add_name_parts_to_scope(self, nsid: NameSpaceId, x: &CName, y: &AbstractName) -> Scope {
        self.modify_name_space(nsid, |mut ns| {
            ns.name_parts = add_name_to_name_parts(x, y, ns.name_parts);
            ns
        })
    }

    /// `recomputeNameParts`.
    pub fn recompute_name_parts(self) -> Scope {
        self.update_name_spaces(|_, mut ns| {
            let mut nps = empty_name_parts();
            for (x, anames) in ns.names.iter() {
                for y in anames.iter() {
                    nps = add_name_to_name_parts(x, y, nps);
                }
            }
            ns.name_parts = nps;
            ns
        })
    }

    /// `addNameToScope`.
    pub fn add_name_to_scope(self, nsid: NameSpaceId, x: CName, y: AbstractName) -> Scope {
        let q = y.name.clone();
        let y2 = y.clone();
        let x2 = x.clone();
        self.map_scope_ns(
            nsid,
            move |m| {
                m.alter(
                    move |old| {
                        Some(match old {
                            None => List1::singleton(y2),
                            // `insertWith (flip List1.union)`: the old entries
                            // come first.
                            Some(old) => list1_union(old, List1::singleton(y2)),
                        })
                    },
                    x2,
                )
            },
            |m| m,
            |s| s.update(std::rc::Rc::new(q)),
        )
        .add_name_parts_to_scope(nsid, &x, &y)
    }

    /// `removeNameFromScope`.
    ///
    /// Caution: does not update the `nsInScope` set.  This is only used by
    /// `rebindName`, which adds the name straight back with a different kind.
    pub fn remove_name_from_scope(self, nsid: NameSpaceId, x: &CName) -> Scope {
        self.map_scope_ns(nsid, |m| m.without(x), |m| m, |s| s)
    }

    /// `addModuleToScope`.
    pub fn add_module_to_scope(self, nsid: NameSpaceId, x: CName, m: AbstractModule) -> Scope {
        self.map_scope_ns(
            nsid,
            |d| d,
            move |mods| {
                mods.alter(
                    move |old| {
                        Some(match old {
                            None => List1::singleton(m),
                            Some(old) => list1_union(old, List1::singleton(m)),
                        })
                    },
                    x,
                )
            },
            |s| s,
        )
    }

    /// `restrictPrivate`: remove the private name space of a scope.
    ///
    /// Should be a right identity for `exportedNamesInScope`.
    pub fn restrict_private(mut self) -> Scope {
        self.imports = empty_imports();
        self.set_name_space(NameSpaceId::PrivateNS, NameSpace::empty())
    }

    /// `restrictLocalPrivate`: remove private things *of the given module*.
    pub fn restrict_local_private(self, m: &ModuleName) -> Scope {
        self.map_scope_ns(
            NameSpaceId::PrivateNS,
            |names| {
                names
                    .into_iter()
                    .filter_map(|(k, xs)| {
                        List1::from_vec(
                            xs.into_vec()
                                .into_iter()
                                .filter(|a| !a.name.is_in_module(m))
                                .collect(),
                        )
                        .map(|xs| (k, xs))
                    })
                    .collect()
            },
            |mods| {
                mods.into_iter()
                    .filter_map(|(k, xs)| {
                        List1::from_vec(
                            xs.into_vec()
                                .into_iter()
                                .filter(|a| !a.name.is_lt_child_module_of(m))
                                .collect(),
                        )
                        .map(|xs| (k, xs))
                    })
                    .collect()
            },
            |s| s.into_iter().filter(|q| !q.is_in_module(m)).collect(),
        )
        .recompute_name_parts()
    }

    /// `disallowGeneralizedVars`: disallow using generalized variables from
    /// the scope.
    pub fn disallow_generalized_vars(self) -> Scope {
        self.map_scope_(
            |names| {
                names
                    .into_iter()
                    .map(|(k, xs)| {
                        (
                            k,
                            xs.map(|mut a| {
                                if a.kind == KindOfName::GeneralizeName {
                                    a.kind = KindOfName::DisallowedGeneralizeName;
                                }
                                a
                            }),
                        )
                    })
                    .collect()
            },
            |m| m,
            |s| s,
        )
    }

    /// `inScopeBecause`: add an explanation of why things are in scope.
    pub fn in_scope_because(self, f: impl Fn(WhyInScope) -> WhyInScope) -> Scope {
        self.map_scope_(
            |names| {
                names
                    .into_iter()
                    .map(|(k, xs)| {
                        (
                            k,
                            xs.map(|mut a| {
                                a.lineage = f(a.lineage);
                                a
                            }),
                        )
                    })
                    .collect()
            },
            |mods| {
                mods.into_iter()
                    .map(|(k, xs)| {
                        (
                            k,
                            xs.map(|mut a| {
                                a.lineage = f(a.lineage);
                                a
                            }),
                        )
                    })
                    .collect()
            },
            |s| s,
        )
    }

    /// `renameCanonicalNames`: rename the abstract names in a scope.
    pub fn rename_canonical_names(
        self,
        ren_d: &BTreeMap<QName, QName>,
        ren_m: &BTreeMap<ModuleName, ModuleName>,
    ) -> Scope {
        let new_name = |x: &QName| ren_d.get(x).cloned().unwrap_or_else(|| x.clone());
        let new_mod = |x: &ModuleName| ren_m.get(x).cloned().unwrap_or_else(|| x.clone());
        self.map_scope_(
            |names| {
                names
                    .into_iter()
                    .map(|(k, xs)| {
                        (
                            k,
                            xs.map(|mut a| {
                                a.name = new_name(&a.name);
                                a
                            }),
                        )
                    })
                    .collect()
            },
            |mods| {
                mods.into_iter()
                    .map(|(k, xs)| {
                        (
                            k,
                            xs.map(|mut a| {
                                a.name = new_mod(&a.name);
                                a
                            }),
                        )
                    })
                    .collect()
            },
            |s| s.iter().map(|q| std::rc::Rc::new(new_name(q))).collect(),
        )
    }
}

impl ScopeInfo {
    /// `withoutPrivates`: filter privates out of a `ScopeInfo`.
    pub fn without_privates(mut self) -> ScopeInfo {
        let m = self.current.clone();
        self.modules = self
            .modules
            .into_iter()
            .map(|(k, s)| (k, s.restrict_local_private(&m)))
            .collect();
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Import directives                                                          */
/* -------------------------------------------------------------------------- */

/// When we get here we cannot have both `using` and `hiding`.
#[derive(Clone, Debug)]
pub enum UsingOrHiding {
    UsingOnly(Vec<CImportedName>),
    HidingOnly(Vec<CImportedName>),
}

/// `usingOrHiding`.
///
/// Panics where upstream has `__IMPOSSIBLE__`: the parser rejects a directive
/// with both `using` and `hiding`.
pub fn using_or_hiding(i: &CImportDirective) -> UsingOrHiding {
    match (&i.using, i.hiding.as_slice()) {
        (CUsing::UseEverything, ys) => UsingOrHiding::HidingOnly(ys.to_vec()),
        (CUsing::Using(xs), []) => UsingOrHiding::UsingOnly(xs.to_vec()),
        _ => panic!("import directive with both `using` and `hiding`"),
    }
}

/// Apply an `ImportDirective` to a scope:
///
/// 1. rename keys (`C.Name`) according to `renaming`;
/// 2. for untouched keys, either
///    a. remove keys according to `hiding`, or
///    b. filter keys according to `using`.
///
/// Both steps could be done in one pass by first preparing key-filtering
/// functions `C.Name -> Maybe C.Name`; upstream judges the penalty of two
/// passes acceptable, and so do we.
pub fn apply_import_directive(dir: &CImportDirective, s: Scope) -> Scope {
    apply_import_directive_(dir, s).0
}

/// Version of [`apply_import_directive`] that also returns the sets of name and
/// module-name clashes introduced by `renaming` against identifiers that are
/// already imported by `using` or by the absence of `hiding`.
///
/// Returns `(merged scope, clashing names, clashing module names)`.
pub fn apply_import_directive_(
    dir: &CImportDirective,
    s: Scope,
) -> (Scope, BTreeSet<CName>, BTreeSet<CName>) {
    // Since each run rebuilds the scope at cost O(n log n), it pays to test for
    // the identity directive.
    if dir.is_null() {
        return (s, BTreeSet::new(), BTreeSet::new());
    }

    // Names kept via using/hiding.
    let s_use = use_or_hide(using_or_hiding(dir), &dir.renaming, s.clone());
    // Things kept (under a different name) via renaming.
    let s_ren = rename_scope(&dir.renaming, s);

    // Which names are considered to be defined by a module?  The ones actually
    // defined there publicly and the ones imported publicly.
    let exported_nss = [NameSpaceId::PublicNS, NameSpaceId::ImportedNS];

    // Name clashes introduced by the `renaming` clause.
    //
    // NB: `intersection` returns a subset of the first argument.  To get the
    // error location right — in the `renaming` clause rather than at the
    // definition site — the names must come from the `renaming` clause
    // (issue #4154).
    let u_names: NamesInScope = s_use.names_in_scope(&exported_nss);
    let r_names: NamesInScope = s_ren.names_in_scope(&exported_nss);
    let name_clashes: BTreeSet<CName> = r_names
        .keys()
        .filter(|k| u_names.contains_key(*k))
        .cloned()
        .collect();

    // Module name clashes introduced by the `renaming` clause.
    let u_modules: ModulesInScope = s_use.names_in_scope(&exported_nss);
    let r_modules: ModulesInScope = s_ren.names_in_scope(&exported_nss);
    let module_clashes: BTreeSet<CName> = u_modules
        .keys()
        .filter(|k| r_modules.contains_key(*k))
        .cloned()
        .collect();

    (
        merge_scope(s_use, s_ren).recompute_in_scope_sets(),
        name_clashes,
        module_clashes,
    )
}

/// Restrict a scope by the `using`/`hiding` part of a directive.
fn use_or_hide(uh: UsingOrHiding, renaming: &CRenamingDirective, s: Scope) -> Scope {
    match uh {
        // Filter the scope, keeping only `xs`.  `Set.lookupKey` returns the
        // name *stored in the set*, i.e. the one written in the directive, so
        // that the resulting scope is keyed by the directive's names (and
        // hence carries their ranges) — see the `NameSpace::names` comment.
        UsingOrHiding::UsingOnly(xs) => filter_names(
            |set: &BTreeSet<CName>, x: &CName| set.get(x).cloned(),
            xs,
            s,
        ),
        // Filter out `xs` and the to-be-renamed names.
        UsingOrHiding::HidingOnly(xs) => {
            let mut all: Vec<CImportedName> = renaming.iter().map(|r| r.from.clone()).collect();
            all.extend(xs);
            filter_names(
                |set: &BTreeSet<CName>, x: &CName| (!set.contains(x)).then(|| x.clone()),
                all,
                s,
            )
        }
    }
}

/// Filter a scope by `rel xs`.  O(n * log (length xs)).
fn filter_names(
    rel: impl Fn(&BTreeSet<CName>, &CName) -> Option<CName>,
    xs: Vec<CImportedName>,
    s: Scope,
) -> Scope {
    let mut ds = BTreeSet::new();
    let mut ms = BTreeSet::new();
    for x in xs {
        match x {
            ImportedName::ImportedName(d) => {
                ds.insert(d);
            }
            ImportedName::ImportedModule(m) => {
                ms.insert(m);
            }
        }
    }
    s.map_scope_maybe(|x| rel(&ds, x), |x| rel(&ms, x))
}

/// Apply a renaming to a scope.  O(n * (log n + log (length rho))).
fn rename_scope(rho: &CRenamingDirective, s: Scope) -> Scope {
    let mut drho: Vec<(CName, CName)> = Vec::new();
    let mut mrho: Vec<(CName, CName)> = Vec::new();
    for r in rho {
        match (&r.from, &r.to) {
            (ImportedName::ImportedName(x), ImportedName::ImportedName(y)) => {
                drho.push((x.clone(), y.clone()))
            }
            (ImportedName::ImportedModule(x), ImportedName::ImportedModule(y)) => {
                mrho.push((x.clone(), y.clone()))
            }
            // The parser guarantees that `renFrom` and `renTo` are of the same
            // kind; upstream has `__IMPOSSIBLE__` here.
            _ => panic!("renaming between a name and a module"),
        }
    }

    // New fixities of the renamed-to identifiers.
    let fixities: Vec<(CName, Fixity)> = rho
        .iter()
        .filter_map(|r| match (&r.to, &r.fixity) {
            (ImportedName::ImportedName(y), Some(fx)) => Some((y.clone(), fx.clone())),
            _ => None,
        })
        .collect();

    let apply = |assoc: &[(CName, CName)], x: &CName| -> Option<CName> {
        assoc.iter().find(|(k, _)| k == x).map(|(_, v)| v.clone())
    };

    s.map_scope_(
        |names| {
            let m = update_things_in_scope(|x| apply(&drho, x), names);
            // Update the fixity of all abstract names targeted by the renamed
            // concrete name.
            fixities.iter().fold(m, |m, (y, fx)| {
                m.alter(
                    |old| {
                        old.map(|xs| {
                            xs.map(|mut a| {
                                a.set_fixity(fx.clone());
                                a
                            })
                        })
                    },
                    y.clone(),
                )
            })
        },
        |mods| update_things_in_scope(|x| apply(&mrho, x), mods),
        |s| s,
    )
}

/// `updateThingsInScope`: rename the keys, moving the binding site of the
/// values to the range of the new key.
fn update_things_in_scope<A: InScope>(
    f: impl Fn(&CName) -> Option<CName>,
    m: ThingsInScope<A>,
) -> ThingsInScope<A> {
    m.into_iter()
        .filter_map(|(x, ys)| {
            f(&x).map(|x2| {
                let r = x2.range();
                let ys = ys.map(|y| y.set_binding_site_of(r.clone()));
                (x2, ys)
            })
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Looking things up                                                          */
/* -------------------------------------------------------------------------- */

impl ScopeInfo {
    /// [`ScopeInfo::public_modules`] as a key-ordered list, without the null
    /// module, built without restricting the modules it then drops.
    ///
    /// This is what an importer receives of an import: `iScope =
    /// publicModules $ iInsideScope i` (`Interaction/Imports.hs:1620`).
    /// The same set as `public_modules`: `chase` walks `allNamesInScope` of
    /// each module *after* `restrictPrivate`, i.e. the modules of every name
    /// space but [`NameSpaceId::PrivateNS`], so the walk reads those name
    /// spaces of the unrestricted scope directly and restricts only the
    /// modules it keeps.  A module a name points at that is not in the map
    /// is `__IMPOSSIBLE__` upstream; it is not reachable here.
    ///
    /// The null module is left out: merged into an importer, a scope keyed by
    /// `ModuleName::none()` would replace the importer's own root scope.
    pub fn public_module_entries(&self) -> Vec<(ModuleName, Scope)> {
        public_module_entries_of(&self.current, |m| self.modules.get(m))
    }
}

/// [`ScopeInfo::public_module_entries`] of the scope whose current module is
/// `current` and whose module map `get` reads: for a map that is not (yet) a
/// `ScopeInfo`, such as the one an interface's scope section is rebuilt into.
pub fn public_module_entries_of<'s>(
    current: &ModuleName,
    get: impl Fn(&ModuleName) -> Option<&'s Scope>,
) -> Vec<(ModuleName, Scope)> {
    {
        let mut reachable: BTreeSet<ModuleName> = BTreeSet::new();
        let mut stack = vec![current.clone()];
        while let Some(m) = stack.pop() {
            if reachable.contains(&m) {
                continue;
            }
            let Some(s) = get(&m) else {
                continue;
            };
            reachable.insert(m);
            for (nsid, ns) in s.name_spaces_with_id() {
                if nsid == NameSpaceId::PrivateNS {
                    continue;
                }
                for xs in ns.modules.values() {
                    for a in xs.iter() {
                        if !reachable.contains(&a.name) {
                            stack.push(a.name.clone());
                        }
                    }
                }
            }
        }
        reachable
            .into_iter()
            .filter(|m| !m.is_null())
            .filter_map(|m| {
                let s = get(&m)?.clone().restrict_private();
                Some((m, s))
            })
            .collect()
    }
}

impl ScopeInfo {

    /// `publicModules`: the public parts of the public modules of a scope.
    ///
    /// # Deviation from the Haskell original
    ///
    /// `chase` is memoised with a visited set.  Upstream builds a lazy,
    /// possibly infinite list and asks `elem` of it, which terminates only
    /// because the module graph is acyclic; the visited set gives the same
    /// answer and terminates either way.
    pub fn public_modules(&self) -> OrdMap<ModuleName, Scope> {
        let all_mods: OrdMap<ModuleName, Scope> = self
            .modules
            .iter()
            .map(|(k, s)| (k.clone(), s.clone().restrict_private()))
            .collect();

        let mut reachable: BTreeSet<ModuleName> = BTreeSet::new();
        let mut stack = vec![self.current.clone()];
        while let Some(m) = stack.pop() {
            if !reachable.insert(m.clone()) {
                continue;
            }
            let s = all_mods
                .get(&m)
                .unwrap_or_else(|| panic!("module not in scope info: {m}"));
            let mods: ModulesInScope = s.all_names_in_scope();
            for xs in mods.values() {
                for a in xs.iter() {
                    stack.push(a.name.clone());
                }
            }
        }

        all_mods
            .into_iter()
            .filter(|(m, _)| reachable.contains(m))
            .collect()
    }

    /// `publicNames`.
    pub fn public_names(&self) -> BTreeSet<AbstractName> {
        let mods: Vec<Scope> = self.public_modules().values().cloned().collect();
        public_names_of_modules(mods)
    }

    /// `everythingInScope`.
    pub fn everything_in_scope(&self) -> NameSpace {
        let s0 = self.module_scope(&self.current);
        let mut ss = vec![s0.clone()];
        ss.extend(s0.parents.iter().map(|m| self.module_scope(m).clone()));
        merge_scopes(ss).all_things_in_scope()
    }

    /// `concreteNamesInScope`: all concrete names in scope, including bound
    /// variables.
    pub fn concrete_names_in_scope(&self) -> BTreeSet<CQName> {
        let current = self.module_scope(&self.current);
        let mut ss = vec![current.clone()];
        ss.extend(current.parents.iter().map(|m| self.module_scope(m).clone()));
        let root = merge_scopes(ss);

        let mut out: BTreeSet<CQName> = BTreeSet::new();
        self.build_concrete_names(&mut out, &|q| q, &root, false);

        for (c, a) in root.imports.iter() {
            let qual = c.clone();
            self.build_concrete_names(
                &mut out,
                &|q| qualify_with(&qual, q),
                self.module_scope(a),
                true,
            );
        }

        for (x, _) in self.locals.iter() {
            out.insert(CQName::QName(x.clone()));
        }
        out
    }

    fn build_concrete_names(
        &self,
        out: &mut BTreeSet<CQName>,
        qual: &dyn Fn(CQName) -> CQName,
        s: &Scope,
        exported_only: bool,
    ) {
        let names: NamesInScope = if exported_only {
            s.exported_names_in_scope()
        } else {
            s.all_names_in_scope()
        };
        for x in names.keys() {
            out.insert(qual(CQName::QName(x.clone())));
        }
        let mods: ModulesInScope = if exported_only {
            s.exported_names_in_scope()
        } else {
            s.all_names_in_scope()
        };
        for (x, ms) in mods.iter() {
            if x.is_no_name() {
                continue;
            }
            for m in ms.iter() {
                let x = x.clone();
                self.build_concrete_names(
                    out,
                    &|q| qual(CQName::Qual(x.clone(), std::sync::Arc::new(q))),
                    self.module_scope(&m.name),
                    true,
                );
            }
        }
    }

    /// `scopeLookup`: look up a name in the scope.
    pub fn scope_lookup<A: InScope>(&self, q: &CQName) -> Vec<A> {
        self.scope_lookup_(q).into_iter().map(|(a, _)| a).collect()
    }

    /// `scopeLookup'`.
    pub fn scope_lookup_<A: InScope>(&self, q: &CQName) -> Vec<(A, Access)> {
        let all_scopes: Vec<&Scope> = {
            let current = self.module_scope(&self.current);
            let mut v = vec![current];
            v.extend(current.parents.iter().map(|m| self.module_scope(m)));
            v
        };

        // The modules reachable through `scopeImports` of the scopes in play.
        let imported = |q: &CQName| -> Vec<(ModuleName, Access)> {
            all_scopes
                .iter()
                .filter_map(|s| s.imports.get(q).cloned())
                .map(|m| (m, Access::PublicAccess))
                .collect()
        };

        // 1. Finding a name in the current scope and its parents.
        let mut out: Vec<(A, Access)> = Vec::new();
        for s in &all_scopes {
            out.extend(self.find_name(q, s));
        }

        // 2. Finding a name in the top imports.
        for (m, acc) in imported(q) {
            if let Some(a) = A::from_imported_module(m) {
                out.push((a, acc));
            }
        }

        // 3. Finding a name in the imports belonging to an initial part of the
        //    qualifier.
        for (m, x) in split_name(q) {
            for (m, _) in imported(&m) {
                let s = self.module_scope(&m).clone().restrict_private();
                out.extend(self.find_name(&x, &s));
            }
        }

        nub_on_fst(out)
    }

    /// Find a concrete, possibly qualified, name in one scope.
    fn find_name<A: InScope>(&self, q0: &CQName, s: &Scope) -> Vec<(A, Access)> {
        match q0 {
            CQName::QName(x) => s.find_name_in_scope(x),
            CQName::Qual(x, q) => {
                // Get the modules named `x` in scope `s`.
                //
                // Agda issue #836 debates also interpreting the *definitions*
                // named `x` as modules, so that a constructor may be qualified
                // by its datatype; that feature is off, exactly as upstream.
                let mods: Vec<ModuleName> = s
                    .find_name_in_scope::<AbstractModule>(x)
                    .into_iter()
                    .map(|(a, _)| a.name)
                    .collect();
                let mut out = Vec::new();
                for m in mods {
                    if let Some(s2) = self.modules.get(&m) {
                        let s2 = s2.clone().restrict_private();
                        out.extend(self.find_name(q, &s2));
                    }
                }
                out
            }
        }
    }
}

/// `publicNamesOfModules`.
pub fn public_names_of_modules(ms: Vec<Scope>) -> BTreeSet<AbstractName> {
    if ms.is_empty() {
        return BTreeSet::new();
    }
    let merged = merge_scopes(ms);
    let names: NamesInScope = merged.exported_names_in_scope();
    names.values().flat_map(|xs| xs.iter().cloned()).collect()
}

/// `qual` of `concreteNamesInScope`: `C.QName x` becomes `C.Qual x`, and
/// `C.Qual m x` recurses.
fn qualify_with(prefix: &CQName, q: CQName) -> CQName {
    match prefix {
        CQName::QName(x) => CQName::Qual(x.clone(), std::sync::Arc::new(q)),
        CQName::Qual(m, x) => CQName::Qual(m.clone(), std::sync::Arc::new(qualify_with(x, q))),
    }
}

/// All the ways to split a qualified name, e.g.
/// `splitName X.Y.Z = [(X, Y.Z), (X.Y, Z)]`.
fn split_name(q: &CQName) -> Vec<(CQName, CQName)> {
    match q {
        CQName::QName(_) => Vec::new(),
        CQName::Qual(x, q) => {
            let mut out = vec![(CQName::QName(x.clone()), (**q).clone())];
            out.extend(
                split_name(q)
                    .into_iter()
                    .map(|(m, r)| (CQName::Qual(x.clone(), std::sync::Arc::new(m)), r)),
            );
            out
        }
    }
}

/// `nubOn fst`, keeping the first occurrence.
fn nub_on_fst<A: Ord + Clone, B>(xs: Vec<(A, B)>) -> Vec<(A, B)> {
    let mut seen: BTreeSet<A> = BTreeSet::new();
    let mut out = Vec::with_capacity(xs.len());
    for (a, b) in xs {
        if seen.insert(a.clone()) {
            out.push((a, b));
        }
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Inverse look-up                                                            */
/* -------------------------------------------------------------------------- */

/// `AllowAmbiguousNames`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AllowAmbiguousNames {
    /// Used for instance arguments, to check whether a name is in scope
    /// without caring whether it is ambiguous.
    AmbiguousAnything,
    /// Ambiguous constructors, projections or pattern synonyms.
    AmbiguousConProjs,
    AmbiguousNothing,
}

impl ScopeInfo {
    /// `isNameInScope`.
    pub fn is_name_in_scope(&self, q: &QName) -> bool {
        self.in_scope.contains(q)
    }

    /// `isNameInScopeUnqualified`.
    ///
    /// Relies on [`ScopeInfo::inverse_scope_lookup_name_`] putting unqualified
    /// names first.
    pub fn is_name_in_scope_unqualified(&self, q: &QName) -> bool {
        matches!(
            self.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousNothing, q)
                .first(),
            Some(CQName::QName(_))
        )
    }

    /// `inverseScopeLookupName`: the concrete names that map (uniquely) to a
    /// given abstract qualified name, sorted by number of modules in the
    /// qualified name, unqualified names first.
    pub fn inverse_scope_lookup_name(&self, q: &QName) -> Vec<CQName> {
        self.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousConProjs, q)
    }

    /// `inverseScopeLookupName'`.
    pub fn inverse_scope_lookup_name_(&self, amb: AllowAmbiguousNames, q: &QName) -> Vec<CQName> {
        self.inverse_scope_lookup_name__(amb, q)
            .map(|e| e.concrete.into_vec())
            .unwrap_or_default()
    }

    /// `inverseScopeLookupName''`: as [`ScopeInfo::inverse_scope_lookup_name_`],
    /// but also delivering the [`KindOfName`].  Used in highlighting.
    pub fn inverse_scope_lookup_name__(
        &self,
        amb: AllowAmbiguousNames,
        q: &QName,
    ) -> Option<NameMapEntry> {
        let entry = self.with_inverse(|names, _| names.get(&q.name_id()).cloned())?;
        let k = entry.kind;

        // The unqualified original concrete name, which is probably what the
        // user wrote.
        //
        // `nameConcrete` of a name from *another* top-level module has no
        // range upstream: `instance EmbPrj Range` decodes every `Range` to
        // `noRange` (`Serialise/Instances/Common.hs:125`), and an imported
        // module's interface is always the decoded one — a builtin module's
        // is read from disk even under `--ignore-interfaces`, any other's is
        // what `encodeFile` hands back after writing (`Serialise.hs:254`).
        // So `getUserGivenName` is `Nothing` for it (`test/interaction/
        // Issue1349`: `Unit` over the builtin `⊤`).  This port keeps the
        // ranges, so the module test stands in for the lost range: the
        // current module's first name is minted in the file being checked.
        //
        // Deviation: upstream keeps the ranges of an imported module that
        // had warnings or was checked under `--no-write-interfaces` (no
        // `encodeFile`); this treats those as decoded too.
        let local = self
            .current
            .to_list()
            .first()
            .is_some_and(|m| m.id.1 == q.name.id.1);
        let user_given = if local {
            user_given_name(&CQName::QName(q.name.concrete.clone()))
        } else {
            None
        };

        let mut weighted: Vec<(CQName, SortingWeight)> = Vec::new();
        let mut seen: BTreeSet<CQName> = BTreeSet::new();
        for q2 in entry.concrete.iter() {
            if !seen.insert(q2.clone()) {
                continue;
            }
            let resolved: Vec<(AbstractName, Access)> = self.scope_lookup_(q2);
            let (y, ys) = resolved
                .split_first()
                .expect("a name in the inverse map resolves");
            let k2 = y.0.kind;

            let unambiguous = amb == AllowAmbiguousNames::AmbiguousAnything
                || ys.is_empty()
                || (amb == AllowAmbiguousNames::AmbiguousConProjs
                    && (resolved.iter().all(|(a, _)| is_con_name(a.kind).is_some())
                        || ((k2 == KindOfName::FldName || k2 == KindOfName::PatternSynName)
                            && ys.iter().all(|(a, _)| a.kind == k2))));
            if !unambiguous {
                continue;
            }

            // Priority for name printing, in lexicographic order:
            //
            // 1. less qualified names are preferred;
            // 2. names whose unqualified part is what the user originally
            //    wrote are preferred;
            // 3. names introduced later are preferred, by source position; if
            //    one module opening introduces several printable names, prefer
            //    recursively the ones introduced later within the module.
            //
            // Caveat: rule 3 only fires within the current source file, since
            // interfaces do not store ranges.
            let mut lineage_ranges: Vec<std::cmp::Reverse<Range>> = Vec::new();
            let mut why = &y.0.lineage;
            loop {
                match why {
                    WhyInScope::Defined => {
                        lineage_ranges.push(std::cmp::Reverse(q2.range()));
                        break;
                    }
                    WhyInScope::Opened(x, w) | WhyInScope::Applied(x, w) => {
                        lineage_ranges.push(std::cmp::Reverse(x.range()));
                        why = w;
                    }
                }
            }

            let qualifiers = q2.qname_parts().len();
            let prefer_user_given = match (&user_given, user_given_name(q2)) {
                (Some(x), Some(x2)) => std::cmp::Reverse(*x == x2),
                _ => std::cmp::Reverse(false),
            };
            weighted.push((q2.clone(), (qualifiers, prefer_user_given, lineage_ranges)));
        }

        // `List.sortOn` is stable.
        weighted.sort_by(|a, b| a.1.cmp(&b.1));
        let xs = List1::from_vec(weighted.into_iter().map(|(q, _)| q).collect())?;
        Some(NameMapEntry {
            kind: k,
            concrete: xs,
        })
    }

    /// `inverseScopeLookupModule`: the concrete names that map (uniquely) to a
    /// given abstract module name, shortest first.
    pub fn inverse_scope_lookup_module(&self, m: &ModuleName) -> Vec<CQName> {
        self.inverse_scope_lookup_module_(AllowAmbiguousNames::AmbiguousNothing, m)
    }

    /// `inverseScopeLookupModule'`.
    pub fn inverse_scope_lookup_module_(
        &self,
        amb: AllowAmbiguousNames,
        m: &ModuleName,
    ) -> Vec<CQName> {
        let mut best: Vec<CQName> = self
            .with_inverse(|_, modules| modules.get(m).cloned())
            .unwrap_or_default()
            .into_iter()
            .filter(|q| {
                amb == AllowAmbiguousNames::AmbiguousAnything || {
                    let rs: Vec<AbstractModule> = self.scope_lookup(q);
                    match rs.len() {
                        0 => panic!("module in the inverse map does not resolve"),
                        1 => true,
                        _ => false,
                    }
                }
            })
            .collect();
        best.sort_by_key(|q| q.qname_parts().len());
        best
    }
}

/// The sorting weight of `inverseScopeLookupName''`.
type SortingWeight = (
    usize,
    std::cmp::Reverse<bool>,
    Vec<std::cmp::Reverse<Range>>,
);

/// `getUserGivenName`: the name parts the user actually wrote, if any.
fn user_given_name(q: &CQName) -> Option<crate::concrete::name::NameParts> {
    match q {
        CQName::QName(x) => match x {
            CName::NoName { .. } => None,
            CName::Name { range, parts, .. } => {
                if range.is_none() {
                    None
                } else {
                    Some(parts.clone())
                }
            }
        },
        CQName::Qual(_, x) => user_given_name(x),
    }
}

/* -------------------------------------------------------------------------- */
/* Recomputing the cached maps                                                */
/* -------------------------------------------------------------------------- */

impl ScopeInfo {
    /// `recomputeInScopeSet`.
    pub fn recompute_in_scope_set(&self) -> InScopeSet {
        InverseSource {
            current: self.current.clone(),
            modules: self.modules.clone(),
        }
        .in_scope_set()
    }

    /// `recomputeInverseNamesAndModules`.
    ///
    /// Outer scopes are traversed first, so that inner names come first in the
    /// name lists: printing prefers inner names.
    pub fn recompute_inverse_names_and_modules(&self) -> (NameMap, ModuleMap) {
        InverseSource {
            current: self.current.clone(),
            modules: self.modules.clone(),
        }
        .names_and_modules()
    }
}

/// What the inverse maps are a function of: the current module and the scope
/// stack, captured by `recomputeInverseScope`.  See [`InverseMaps`].
#[derive(Clone, Debug)]
struct InverseSource {
    current: ModuleName,
    modules: OrdMap<ModuleName, Scope>,
}

impl InverseSource {
    fn module_scope(&self, m: &ModuleName) -> &Scope {
        self.modules
            .get(m)
            .unwrap_or_else(|| panic!("module not in scope info: {m}"))
    }

    /// `recomputeInScopeSet` (`Scope/Base.hs:1543-1561`).
    /// `recomputeInScopeSet`: the union of the in-scope sets of the current
    /// module, its parents and the modules they reach.
    fn in_scope_set(&self) -> InScopeSet {
        let mut out: InScopeSet = empty_in_scope_set();
        let mut seen: BTreeSet<ModuleName> = BTreeSet::new();
        let s0 = self.current.clone();
        self.in_scope_go(true, &s0, &mut out, &mut seen);
        for m in self.module_scope(&s0).parents.clone() {
            self.in_scope_go(true, &m, &mut out, &mut seen);
        }
        out
    }

    fn in_scope_go(
        &self,
        is_current: bool,
        m: &ModuleName,
        out: &mut InScopeSet,
        seen: &mut BTreeSet<ModuleName>,
    ) {
        if !seen.insert(m.clone()) {
            return;
        }
        let s = self.module_scope(m);
        // Names and submodules.
        for (nsid, ns) in s.name_spaces_with_id() {
            if is_current || nsid != NameSpaceId::PrivateNS {
                union_in_scope_into(out, &ns.in_scope);
                for (k, ms) in ns.modules.iter() {
                    if k.is_in_scope() == NameInScope::InScope {
                        for m2 in ms.iter() {
                            self.in_scope_go(false, &m2.name.clone(), out, seen);
                        }
                    }
                }
            }
        }
        // Imports.
        if is_current {
            for m2 in s.imports.values() {
                self.in_scope_go(false, &m2.clone(), out, seen);
            }
        }
    }

    fn names_and_modules(&self) -> (NameMap, ModuleMap) {
        let mut names: NameMap = ImHashMap::new();
        let mut modules: ModuleMap = ImHashMap::new();
        let s0 = self.module_scope(&self.current);
        // `goParents` walks the parents from the outermost inwards.
        for m in s0.parents.iter().rev() {
            self.recompute_inverse_go(&[], self.module_scope(m), &mut names, &mut modules);
        }
        self.recompute_inverse_go(&[], s0, &mut names, &mut modules);
        (names, modules)
    }

    fn recompute_inverse_go(
        &self,
        quals: &[CName],
        s: &Scope,
        names: &mut NameMap,
        modules: &mut ModuleMap,
    ) {
        for (nsid, ns) in s.name_spaces_with_id() {
            if !(quals.is_empty() || nsid != NameSpaceId::PrivateNS) {
                continue;
            }

            for (x, ys) in ns.names.iter() {
                let qualx = apply_quals(CQName::QName(x.clone()), quals);
                if internal_name(&qualx) || unqualified_keyword(&qualx) {
                    continue;
                }
                for y in ys.iter() {
                    let nid = y.name_id();
                    let entry = NameMapEntry::new(y.kind, List1::singleton(qualx.clone()));
                    match names.get(&nid).cloned() {
                        // `insertWith upd`, where `upd _ (NameMapEntry k xs) =
                        // NameMapEntry k (qualx <| xs)`.
                        Some(old) => {
                            let mut concrete = List1::singleton(qualx.clone());
                            for q in old.concrete.iter() {
                                concrete.push(q.clone());
                            }
                            names.insert(
                                nid,
                                NameMapEntry {
                                    kind: old.kind,
                                    concrete,
                                },
                            );
                        }
                        None => {
                            names.insert(nid, entry);
                        }
                    }
                }
            }

            for (x, ms) in ns.modules.iter() {
                if x.is_in_scope() != NameInScope::InScope {
                    continue;
                }
                let qualx = apply_quals(CQName::QName(x.clone()), quals);
                if internal_name(&qualx) {
                    continue;
                }
                for m in ms.iter() {
                    update_modules(modules, qualx.clone(), &m.name);
                    let mut quals2 = vec![x.clone()];
                    quals2.extend_from_slice(quals);
                    self.recompute_inverse_go(&quals2, self.module_scope(&m.name), names, modules);
                }
            }
        }

        if quals.is_empty() {
            for (x, m) in s.imports.iter() {
                let qualx = apply_quals(x.clone(), quals);
                if internal_name(&qualx) {
                    continue;
                }
                update_modules(modules, qualx, m);
                self.recompute_inverse_go(
                    &upd_quals(x, quals),
                    self.module_scope(m),
                    names,
                    modules,
                );
            }
        }
    }
}

impl ScopeInfo {
    /// `recomputeInverseScope'`.
    ///
    /// The inverse maps are left as a suspension of the scope stack they are
    /// a function of; see [`InverseMaps`].
    pub fn recompute_inverse_scope(mut self) -> ScopeInfo {
        let source = InverseSource {
            current: self.current.clone(),
            modules: self.modules.clone(),
        };
        self.in_scope = LazyInScopeSet::suspended(source.clone());
        self.inverse = InverseMaps::suspended(source);
        self
    }

    /// `addNameToInverseScope`'s half for `_scopeInverseName`:
    /// `Map.insertWith (<>) (A.nameId y) (NameMapEntry k (singleton x))`.
    pub fn add_to_inverse_name(&mut self, id: NameId, entry: NameMapEntry) {
        self.inverse.add_name(id, entry);
    }

    /// Run `f` on `_scopeInverseName` and `_scopeInverseModule`, forcing them.
    pub fn with_inverse<R>(&self, f: impl FnOnce(&NameMap, &ModuleMap) -> R) -> R {
        self.inverse.with(f)
    }
}

/// `_scopeInScope`, **lazy, as upstream's is**.
///
/// `recomputeInverseScope'` (`Scope/Base.hs:1571-1580`) sets the field to
/// `recomputeInScopeSet scope`, a thunk: it runs at every binding, `open` and
/// module application, and the set is read only by `isNameInScope`
/// (`Scope/Base.hs:1358`).  Computing it each time walks every name in scope
/// and builds a fresh set, which every scope snapshot taken before the next
/// recomputation then keeps alive.
///
/// The thunk is shared by the clones of the `ScopeInfo` it was made for (a
/// snapshot is a clone), so it is forced at most once, and it drops its
/// capture of the scope stack when it is.  `addNameToInverseScope`'s
/// `Set.insert y'` (`Scope/Monad.hs:502`) goes on top of it, per value.
#[derive(Clone, Debug, Default)]
pub struct LazyInScopeSet {
    /// The last `recomputeInScopeSet`; `None` for `emptyScopeInfo`'s empty set.
    base: Option<std::rc::Rc<InScopeThunk>>,
    /// The names inserted since.
    added: Option<InScopeSet>,
}

struct InScopeThunk(std::cell::RefCell<InScopeState>);

enum InScopeState {
    Suspended(InverseSource),
    Forced(InScopeSet),
}

impl std::fmt::Debug for InScopeThunk {
    /// Without forcing.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &*self.0.borrow() {
            InScopeState::Suspended(_) => f.write_str("<in-scope set, not computed>"),
            InScopeState::Forced(s) => s.fmt(f),
        }
    }
}

impl LazyInScopeSet {
    fn suspended(source: InverseSource) -> LazyInScopeSet {
        LazyInScopeSet {
            base: Some(std::rc::Rc::new(InScopeThunk(std::cell::RefCell::new(
                InScopeState::Suspended(source),
            )))),
            added: None,
        }
    }

    /// Run `f` on the recomputed set, forcing it.
    fn with_base<R>(&self, f: impl FnOnce(Option<&InScopeSet>) -> R) -> R {
        let Some(base) = &self.base else {
            return f(None);
        };
        {
            let mut st = base.0.borrow_mut();
            if let InScopeState::Suspended(src) = &*st {
                let set = src.in_scope_set();
                *st = InScopeState::Forced(set);
            }
        }
        match &*base.0.borrow() {
            InScopeState::Forced(s) => f(Some(s)),
            InScopeState::Suspended(_) => unreachable!("forced just above"),
        }
    }

    /// `Set.insert`.
    pub fn insert(&mut self, q: std::rc::Rc<QName>) {
        self.added.get_or_insert_with(empty_in_scope_set).insert(q);
    }

    /// `Set.member`.
    pub fn contains(&self, q: &QName) -> bool {
        self.added.as_ref().is_some_and(|a| a.contains(q))
            || self.with_base(|b| b.is_some_and(|b| b.contains(q)))
    }

    /// `Set.null`.
    pub fn is_empty(&self) -> bool {
        self.added.as_ref().map_or(true, |a| a.is_empty())
            && self.with_base(|b| b.map_or(true, |b| b.is_empty()))
    }

    /// Force the shared thunk, so that it lets go of the scope stack it
    /// captured.  For a value that is kept (a scope snapshot): unforced, it
    /// would keep that whole version of the scope stack alive.
    pub fn force_shared(&self) {
        self.with_base(|_| ());
    }

    /// Identity, as `im::OrdSet::ptr_eq`: the same recomputation with the same
    /// insertions on top.
    pub fn ptr_eq(&self, other: &LazyInScopeSet) -> bool {
        let base = match (&self.base, &other.base) {
            (None, None) => true,
            (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
            _ => false,
        };
        let added = match (&self.added, &other.added) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            _ => false,
        };
        base && added
    }

    /// The set itself.
    pub fn force(&self) -> InScopeSet {
        let mut out = self.with_base(|b| b.cloned().unwrap_or_else(empty_in_scope_set));
        if let Some(a) = &self.added {
            for q in a.iter() {
                out.insert(q.clone());
            }
        }
        out
    }
}

/// `_scopeInverseName` and `_scopeInverseModule`, **lazy, as upstream's are**.
///
/// Upstream's `ScopeInfo` fields are not strict, so `recomputeInverseScope`,
/// which runs at every binding, `open` and module application, builds a thunk
/// that is only forced when a name is printed.  Computing the maps eagerly
/// walks every name in scope each time: about a fifth of all CPU time on
/// `Cubical.Data.Int`'s cone, for maps no batch run reads.
///
/// The suspension keeps exactly what the thunk closes over -- the current
/// module and the scope stack at the time of the recomputation (a persistent
/// map, so the capture is a reference-count bump) -- plus, in order, the
/// `addNameToInverseScope`s applied on top of it since.  Forcing computes the
/// maps from that capture and replays the additions, which is the value
/// upstream's thunk-plus-`insertWith`s denotes, whatever happened to the scope
/// in between.
#[derive(Clone, Debug, Default)]
pub struct InverseMaps(std::cell::RefCell<InverseState>);

#[derive(Clone, Debug, Default)]
struct InverseState {
    /// The maps, once forced.
    forced: Option<(NameMap, ModuleMap)>,
    /// The capture of the last `recomputeInverseScope`; `None` for the empty
    /// maps of `emptyScopeInfo`.
    source: Option<InverseSource>,
    /// `addNameToInverseScope`s since that capture, oldest first.
    pending: Vec<(NameId, NameMapEntry)>,
}

impl InverseMaps {
    fn suspended(source: InverseSource) -> InverseMaps {
        InverseMaps(std::cell::RefCell::new(InverseState {
            forced: None,
            source: Some(source),
            pending: Vec::new(),
        }))
    }

    fn insert_with(names: &mut NameMap, id: NameId, entry: NameMapEntry) {
        let merged = match names.get(&id) {
            Some(old) => old.clone().append(entry),
            None => entry,
        };
        names.insert(id, merged);
    }

    fn add_name(&mut self, id: NameId, entry: NameMapEntry) {
        let st = self.0.get_mut();
        match st.forced.as_mut() {
            Some((names, _)) => InverseMaps::insert_with(names, id, entry),
            None => st.pending.push((id, entry)),
        }
    }

    fn with<R>(&self, f: impl FnOnce(&NameMap, &ModuleMap) -> R) -> R {
        {
            let mut st = self.0.borrow_mut();
            if st.forced.is_none() {
                let (mut names, modules) = match st.source.take() {
                    Some(src) => src.names_and_modules(),
                    None => (ImHashMap::new(), ImHashMap::new()),
                };
                for (id, entry) in std::mem::take(&mut st.pending) {
                    InverseMaps::insert_with(&mut names, id, entry);
                }
                st.forced = Some((names, modules));
            }
        }
        let st = self.0.borrow();
        let (names, modules) = st.forced.as_ref().expect("forced just above");
        f(names, modules)
    }
}

fn update_modules(modules: &mut ModuleMap, qualx: CQName, m: &ModuleName) {
    match modules.get_mut(m) {
        Some(v) => v.insert(0, qualx),
        None => {
            modules.insert(m.clone(), vec![qualx]);
        }
    }
}

/// `applyQuals`.
fn apply_quals(x: CQName, quals: &[CName]) -> CQName {
    quals
        .iter()
        .fold(x, |acc, q| CQName::Qual(q.clone(), std::sync::Arc::new(acc)))
}

/// `updQuals`.
fn upd_quals(x: &CQName, quals: &[CName]) -> Vec<CName> {
    match x {
        CQName::QName(x) => {
            let mut v = vec![x.clone()];
            v.extend_from_slice(quals);
            v
        }
        CQName::Qual(x, n) => {
            let mut v = vec![x.clone()];
            v.extend_from_slice(quals);
            upd_quals(n, &v)
        }
    }
}

/// Recognise the fresh names created by `Parser.y`, whose single part starts
/// with `.#`.
fn internal_name(q: &CQName) -> bool {
    match q {
        CQName::QName(_) => false,
        CQName::Qual(m, n) => {
            let intern = m
                .is_simple_name()
                .is_some_and(|s| s.as_str().starts_with(".#"));
            intern || internal_name(n)
        }
    }
}

/// The pseudo-name `constructor` bound in a record module is a keyword, so it
/// cannot be parsed unqualified and must not be offered as an unqualified
/// rendering of the record constructor.  Qualified renderings like
/// `R.constructor` are fine.
fn unqualified_keyword(q: &CQName) -> bool {
    match q {
        CQName::QName(x) => x
            .is_simple_name()
            .is_some_and(|s| s.as_str() == "constructor"),
        CQName::Qual(..) => false,
    }
}

/* -------------------------------------------------------------------------- */
/* Update binding site                                                        */
/* -------------------------------------------------------------------------- */

/// `SetBindingSite`: set the `nameBindingSite` in an abstract name.
pub trait SetBindingSite: Sized {
    fn set_binding_site(self, r: Range) -> Self;
}

impl SetBindingSite for Name {
    fn set_binding_site(mut self, r: Range) -> Name {
        self.binding_site = r;
        self
    }
}

impl SetBindingSite for QName {
    fn set_binding_site(mut self, r: Range) -> QName {
        self.name = self.name.set_binding_site(r);
        self
    }
}

/// Sets the binding site of all names in the path.
impl SetBindingSite for ModuleName {
    fn set_binding_site(self, r: Range) -> ModuleName {
        ModuleName::from_list(
            self.into_list()
                .into_iter()
                .map(|x| x.set_binding_site(r.clone()))
                .collect(),
        )
    }
}

impl SetBindingSite for AbstractName {
    fn set_binding_site(mut self, r: Range) -> AbstractName {
        self.name = self.name.set_binding_site(r);
        self
    }
}

impl SetBindingSite for AbstractModule {
    fn set_binding_site(mut self, r: Range) -> AbstractModule {
        self.name = self.name.set_binding_site(r);
        self
    }
}

impl<A: SetBindingSite> SetBindingSite for Vec<A> {
    fn set_binding_site(self, r: Range) -> Vec<A> {
        self.into_iter()
            .map(|x| x.set_binding_site(r.clone()))
            .collect()
    }
}

impl<A: SetBindingSite> SetBindingSite for List1<A> {
    fn set_binding_site(self, r: Range) -> List1<A> {
        self.map(|x| x.set_binding_site(r.clone()))
    }
}

/* -------------------------------------------------------------------------- */
/* Scope copy info                                                            */
/* -------------------------------------------------------------------------- */

/// Renaming (generic).  `Agda.Syntax.Abstract.Ren`.
pub type Ren<A> = BTreeMap<A, List1<A>>;

/// `renamingSize`: the size of the range of the renaming.
pub fn renaming_size<A>(r: &Ren<A>) -> usize {
    r.values().map(|xs| xs.len()).sum()
}

/// Information created by the scope checker, necessary for type-checking a
/// module copy.
///
/// # Deviation from the Haskell original
///
/// `ScopeCopyInfo` and `Ren` live in `Agda.Syntax.Abstract` upstream, i.e. in
/// `crate::abstract_syntax`, which has not been ported yet.  They are here
/// because module application is a scope operation and this is the module that
/// owns it; when `Agda.Syntax.Abstract` lands, move them and re-export.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ScopeCopyInfo {
    /// `renModules`: for each original module name, the copies to create.
    pub modules: Ren<ModuleName>,
    /// `renNames`: the same, for definitions.
    pub names: Ren<QName>,
}

impl ScopeCopyInfo {
    pub fn is_empty(&self) -> bool {
        self.modules.is_empty() && self.names.is_empty()
    }
}

impl std::fmt::Display for ScopeCopyInfo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fn pr_ren<A: std::fmt::Display>(
            f: &mut std::fmt::Formatter<'_>,
            s: &str,
            r: &Ren<A>,
        ) -> std::fmt::Result {
            writeln!(f, "{s}")?;
            for (k, vs) in r {
                for v in vs.iter() {
                    writeln!(f, "  {k} -> {v}")?;
                }
            }
            Ok(())
        }
        pr_ren(f, "renModules =", &self.modules)?;
        pr_ren(f, "renNames   =", &self.names)
    }
}

/* -------------------------------------------------------------------------- */
/* Checking an import directive                                               */
/* -------------------------------------------------------------------------- */

/// A diagnostic produced while checking an import directive.
///
/// # Deviation from the Haskell original
///
/// `Agda.Syntax.Scope.Monad.applyImportDirectiveM` performs these checks in
/// `ScopeM`, raising type errors and warnings as it goes.  The checks
/// themselves are pure; they are ported here, *returning* the diagnostics, so
/// that they can be tested without a type-checking monad and so that the
/// `Scope.Monad` port has only to translate them into `TypeError`s and
/// `Warning`s.  The variant names are the upstream error/warning constructors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportDirectiveProblem {
    /// `RepeatedNamesInImportDirective`: a name occurs more than once across
    /// `using`, `hiding` and the left-hand sides of `renaming`.  A type error.
    RepeatedNamesInImportDirective(List1<List2<CImportedName>>),
    /// `DuplicateImports`: a name is imported more than once.  A type error.
    DuplicateImports(List1<CImportedName>),
    /// `ModuleDoesntExport`: the directive mentions names the module does not
    /// export.  A warning; the names are dropped.
    ModuleDoesntExport {
        names_in_scope: Vec<CName>,
        modules_in_scope: Vec<CName>,
        missing: List1<CImportedName>,
    },
    /// `DuplicateUsing`: duplicates in a `using` directive.  A warning; they
    /// are dropped.
    DuplicateUsing(List1<CImportedName>),
    /// `UselessHiding`: `hiding` next to `using` may only mention modules whose
    /// twins are mentioned.  A warning.
    UselessHiding(List1<CImportedName>),
    /// `FixityInRenamingModule`: a fixity annotation on `renaming module`.  A
    /// warning; module names have no fixity.
    FixityInRenamingModule(List1<Range>),
    /// `ClashesViaRenaming`: `renaming` introduced a name that is already in
    /// scope.  A warning.
    ClashesViaRenaming(NameOrModule, BTreeSet<CName>),
}

/// `checkNoFixityInRenamingModule`.
pub fn check_no_fixity_in_renaming_module(
    ren: &CRenamingDirective,
) -> Option<ImportDirectiveProblem> {
    let rs: Vec<Range> = ren
        .iter()
        .filter_map(|r| match (&r.from, &r.fixity) {
            (ImportedName::ImportedModule(_), Some(fx)) => Some(fx.range()),
            _ => None,
        })
        .collect();
    List1::from_vec(rs).map(ImportDirectiveProblem::FixityInRenamingModule)
}

/// `verifyImportDirective`: check that an import directive does not contain
/// repeated names.
pub fn verify_import_directive(
    usn: &[CImportedName],
    hdn: &CHidingDirective,
    ren: &CRenamingDirective,
) -> Option<ImportDirectiveProblem> {
    let mut all: Vec<CImportedName> = usn.to_vec();
    all.extend(hdn.iter().cloned());
    all.extend(ren.iter().map(|r| r.from.clone()));
    all.sort();
    let mut groups: Vec<List2<CImportedName>> = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let mut j = i + 1;
        while j < all.len() && all[j] == all[i] {
            j += 1;
        }
        if let Some(g) = List2::from_vec(all[i..j].to_vec()) {
            groups.push(g);
        }
        i = j;
    }
    List1::from_vec(groups).map(ImportDirectiveProblem::RepeatedNamesInImportDirective)
}

/// `discardDuplicatesInUsing`: the names of a `using` directive, without
/// duplicates, plus the duplicates that were dropped.
pub fn discard_duplicates_in_using(
    u: &CUsing,
) -> (Vec<CImportedName>, Option<ImportDirectiveProblem>) {
    match u {
        CUsing::UseEverything => (Vec::new(), None),
        CUsing::Using(xs) => {
            let mut kept: Vec<CImportedName> = Vec::new();
            let mut dups: Vec<CImportedName> = Vec::new();
            for x in xs {
                if kept.contains(x) {
                    dups.push(x.clone());
                } else {
                    kept.push(x.clone());
                }
            }
            (
                kept,
                List1::from_vec(dups).map(ImportDirectiveProblem::DuplicateUsing),
            )
        }
    }
}

/// `allDuplicates`: the elements occurring more than once, each once.
fn all_duplicates(xs: &[CImportedName]) -> Vec<CImportedName> {
    let mut seen: Vec<CImportedName> = Vec::new();
    let mut dups: Vec<CImportedName> = Vec::new();
    for x in xs {
        if seen.contains(x) {
            if !dups.contains(x) {
                dups.push(x.clone());
            }
        } else {
            seen.push(x.clone());
        }
    }
    dups
}

/// The names of the directive that the scope does not export, and the ones it
/// does, resolved.  `checkExist`.
#[allow(clippy::type_complexity)]
pub fn check_exist(
    xs: &[CImportedName],
    scope: &Scope,
) -> (
    Vec<CImportedName>,
    Vec<ImportedName<(CName, QName), (CName, ModuleName)>>,
) {
    let names: NamesInScope = scope.all_names_in_scope();
    let modules: ModulesInScope = scope.all_names_in_scope();
    let mut missing = Vec::new();
    let mut found = Vec::new();
    for x in xs {
        match x {
            ImportedName::ImportedName(n) => match names.get(n) {
                None => missing.push(x.clone()),
                Some(ys) => found.push(ImportedName::ImportedName((
                    n.clone(),
                    ys.head().name.clone().set_range(n.range()),
                ))),
            },
            ImportedName::ImportedModule(m) => match modules.get(m) {
                None => missing.push(x.clone()),
                Some(ys) => found.push(ImportedName::ImportedModule((
                    m.clone(),
                    ys.head().name.clone().set_range(m.range()),
                ))),
            },
        }
    }
    (missing, found)
}

/// The pure core of `applyImportDirectiveM`: check the directive against the
/// scope, clean it up, and apply it.
///
/// Returns the cleaned-up directive, the resulting scope, and every problem
/// found, in the order upstream reports them.  A
/// [`ImportDirectiveProblem::RepeatedNamesInImportDirective`] or
/// [`ImportDirectiveProblem::DuplicateImports`] is a *type error* upstream, so
/// a caller that mirrors `applyImportDirectiveM` should abort on those.
///
/// As upstream, the private parts of the scope are removed before the directive
/// is applied: an import directive may not mention private things (issue
/// #4773), and a module copy never needs to copy private definitions, since
/// they can be referred to neither qualified nor by `open`.
pub fn apply_import_directive_checked(
    dir: &CImportDirective,
    scope0: Scope,
) -> (CImportDirective, Scope, Vec<ImportDirectiveProblem>) {
    let (dir, scope, problems, _) = apply_import_directive_abstract(dir, scope0);
    (dir, scope, problems)
}

/// [`apply_import_directive_checked`], also returning upstream's `adir`: the
/// *abstract* directive `applyImportDirectiveM` returns
/// (`Scope/Monad.hs:885-961`), `mapImportDir namesA definedA dir` over the
/// cleaned-up directive (missing names removed, before `addExtraModules`).
/// The imported names (`checkExist`) are the input scope's, with the range
/// of the concrete name written; a renaming's target is looked up in the
/// scope after the directive (`look x namesInScope'`) and becomes `upd x
/// nm`, the unqualified name with the target's concrete name and range.
pub fn apply_import_directive_abstract(
    dir: &CImportDirective,
    scope0: Scope,
) -> (
    CImportDirective,
    Scope,
    Vec<ImportDirectiveProblem>,
    crate::abstract_syntax::ImportDirective,
) {
    let mut problems = Vec::new();
    let scope = scope0.restrict_private();

    // Module names have no fixities, so complain about fixity annotations on
    // `renaming module` clauses.
    problems.extend(check_no_fixity_in_renaming_module(&dir.renaming));

    // Duplicates in a `using` directive are dropped with a warning (#4707).
    let (using_list, dup) = discard_duplicates_in_using(&dir.using);
    problems.extend(dup);

    // A check originally performed by the parser.
    problems.extend(verify_import_directive(
        &using_list,
        &dir.hiding,
        &dir.renaming,
    ));

    // All of the names talked about in the directive must exist; those that do
    // not are removed, with a warning.
    let mentioned: Vec<CImportedName> = using_list
        .iter()
        .cloned()
        .chain(dir.hiding.iter().cloned())
        .chain(dir.renaming.iter().map(|r| r.from.clone()))
        .collect();
    let (missing, resolved) = check_exist(&mentioned, &scope);
    if let Some(missing1) = List1::from_vec(missing.clone()) {
        let names: NamesInScope = scope.all_names_in_scope();
        let modules: ModulesInScope = scope.all_names_in_scope();
        problems.push(ImportDirectiveProblem::ModuleDoesntExport {
            names_in_scope: names.keys().cloned().collect(),
            modules_in_scope: modules.keys().cloned().collect(),
            missing: missing1,
        });
    }

    let not_missing = |x: &CImportedName| !missing.contains(x);
    let usn: Vec<CImportedName> = using_list
        .iter()
        .filter(|x| not_missing(x))
        .cloned()
        .collect();
    let hdn: CHidingDirective = dir
        .hiding
        .iter()
        .filter(|x| not_missing(x))
        .cloned()
        .collect();
    let ren: CRenamingDirective = dir
        .renaming
        .iter()
        .filter(|r| not_missing(&r.from))
        .cloned()
        .collect();
    let mut dir = CImportDirective {
        range: dir.range.clone(),
        using: match &dir.using {
            CUsing::UseEverything => CUsing::UseEverything,
            CUsing::Using(_) => CUsing::Using(usn.clone()),
        },
        hiding: hdn.clone(),
        renaming: ren.clone(),
        public_open: dir.public_open.clone(),
    };
    let cleaned = dir.clone();

    // Convenient shorthands.
    let mut names: Vec<CImportedName> = ren.iter().map(|r| r.from.clone()).collect();
    names.extend(hdn.iter().cloned());
    names.extend(usn.iter().cloned());
    let defined_names: Vec<CImportedName> = ren.iter().map(|r| r.to.clone()).collect();
    let mut target_names = usn.clone();
    target_names.extend(defined_names.iter().cloned());

    let in_names = |x: &CImportedName| names.contains(x);
    // Whether a module import should be added alongside the import of a
    // definition (as for a data or record definition).  The last conjunct means
    // that `hiding (module M)` prevents `module M` from entering the `using`
    // list.
    let extra = |x: &CName| {
        in_names(&ImportedName::ImportedName(x.clone()))
            && not_missing(&ImportedName::ImportedModule(x.clone()))
            && !in_names(&ImportedName::ImportedModule(x.clone()))
    };

    dir = add_extra_modules(&extra, dir);

    // If both `using` and `hiding` are present, `hiding` may only mention
    // modules whose twins are mentioned; it has then served its purpose and can
    // be emptied.
    if matches!(dir.using, CUsing::Using(_)) {
        let useless: Vec<CImportedName> = dir
            .hiding
            .iter()
            .filter(|y| match y {
                ImportedName::ImportedName(_) => true,
                ImportedName::ImportedModule(y) => {
                    !in_names(&ImportedName::ImportedName(y.clone()))
                }
            })
            .cloned()
            .collect();
        problems.extend(List1::from_vec(useless).map(ImportDirectiveProblem::UselessHiding));
        dir.hiding = Vec::new();
    }

    // Duplicate imports in a single import directive.
    problems.extend(
        List1::from_vec(all_duplicates(&target_names))
            .map(ImportDirectiveProblem::DuplicateImports),
    );

    let (scope, name_clashes, module_clashes) = apply_import_directive_(&dir, scope);

    // Clashes introduced by the `renaming` (issue #4154).
    if !name_clashes.is_empty() {
        problems.push(ImportDirectiveProblem::ClashesViaRenaming(
            NameOrModule::NameNotModule,
            name_clashes,
        ));
    }
    if !module_clashes.is_empty() {
        problems.push(ImportDirectiveProblem::ClashesViaRenaming(
            NameOrModule::ModuleNotName,
            module_clashes,
        ));
    }

    let adir = map_import_dir(&cleaned, &resolved, &scope);
    (dir, scope, problems, adir)
}

/// `mapImportDir namesA definedA dir` (`Scope/Monad.hs:1037`), with
/// `definedA` computed from `scope'` (`Scope/Monad.hs:940-959`).  A name
/// missing from either map is upstream's `__IMPOSSIBLE__`; here it is left
/// out of the abstract directive, which only the highlighting and `record
/// where` read.
fn map_import_dir(
    dir: &CImportDirective,
    src: &[ImportedName<(CName, QName), (CName, ModuleName)>],
    scope1: &Scope,
) -> crate::abstract_syntax::ImportDirective {
    use crate::common::{Renaming, Using};
    let names_after: NamesInScope = scope1.all_names_in_scope();
    let modules_after: ModulesInScope = scope1.all_names_in_scope();
    let look_src = |x: &CImportedName| -> Option<ImportedName<QName, ModuleName>> {
        src.iter().find_map(|s| match (s, x) {
            (ImportedName::ImportedName((c, q)), ImportedName::ImportedName(y)) if c == y => {
                Some(ImportedName::ImportedName(q.clone()))
            }
            (ImportedName::ImportedModule((c, m)), ImportedName::ImportedModule(y)) if c == y => {
                Some(ImportedName::ImportedModule(m.clone()))
            }
            _ => None,
        })
    };
    // `upd x nm = setRange (getRange x) $ qualify_ $ (qnameName nm) { nameConcrete = x }`.
    let look_tgt = |x: &CImportedName| -> Option<ImportedName<QName, ModuleName>> {
        match x {
            ImportedName::ImportedName(c) => names_after.get(c).map(|ys| {
                let mut n = ys.head().name.name.clone();
                n.concrete = c.clone();
                ImportedName::ImportedName(n.qualify_().set_range(c.range()))
            }),
            ImportedName::ImportedModule(c) => modules_after
                .get(c)
                .map(|ys| ImportedName::ImportedModule(ys.head().name.clone().set_range(c.range()))),
        }
    };
    crate::abstract_syntax::ImportDirective {
        range: dir.range.clone(),
        using: match &dir.using {
            CUsing::UseEverything => Using::UseEverything,
            CUsing::Using(xs) => Using::Using(xs.iter().filter_map(look_src).collect()),
        },
        hiding: dir.hiding.iter().filter_map(look_src).collect(),
        renaming: dir
            .renaming
            .iter()
            .filter_map(|r| {
                Some(Renaming {
                    from: look_src(&r.from)?,
                    to: look_tgt(&r.to)?,
                    fixity: r.fixity.clone(),
                    to_range: r.to_range.clone(),
                })
            })
            .collect(),
        public_open: dir.public_open.clone(),
    }
}

/// `addExtraModules`: alongside every imported name that also names a module,
/// import the module.
fn add_extra_modules(extra: &impl Fn(&CName) -> bool, dir: CImportDirective) -> CImportDirective {
    let add_extra = |f: CImportedName| -> Vec<CImportedName> {
        match &f {
            ImportedName::ImportedName(y) if extra(y) => {
                vec![f.clone(), ImportedName::ImportedModule(y.clone())]
            }
            _ => vec![f],
        }
    };
    let extra_renaming = |r: CRenaming| -> Vec<CRenaming> {
        match (&r.from, &r.to) {
            (ImportedName::ImportedName(y), ImportedName::ImportedName(z)) if extra(y) => {
                let m = CRenaming {
                    from: ImportedName::ImportedModule(y.clone()),
                    to: ImportedName::ImportedModule(z.clone()),
                    fixity: None,
                    to_range: r.to_range.clone(),
                };
                vec![r, m]
            }
            _ => vec![r],
        }
    };
    CImportDirective {
        range: dir.range,
        using: dir
            .using
            .map_using(|xs| xs.into_iter().flat_map(add_extra).collect()),
        hiding: dir.hiding.into_iter().flat_map(add_extra).collect(),
        renaming: dir.renaming.into_iter().flat_map(extra_renaming).collect(),
        public_open: dir.public_open,
    }
}

/* -------------------------------------------------------------------------- */
/* (Debug) printing                                                           */
/* -------------------------------------------------------------------------- */
//
// # Deviation from the Haskell original
//
// Upstream renders these with `Agda.Syntax.Common.Pretty`'s `Doc`, whose `sep`
// and `fsep` break lines depending on the available width.  There is no `Doc`
// in the port yet, so these instances lay the output out with fixed
// indentation, which agrees with the Haskell whenever the Haskell does not
// need to break a line.  They exist for debugging (`reportS "scope"`); nothing
// asserts their exact shape.

impl std::fmt::Display for NameSpaceId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            NameSpaceId::PublicNS => "public",
            NameSpaceId::PrivateNS => "private",
            NameSpaceId::ImportedNS => "imported",
        })
    }
}

/// `blockOfLines`: add the header only if the list is non-empty.
fn block_of_lines(out: &mut Vec<String>, hd: &str, ss: Vec<String>) {
    if ss.is_empty() {
        return;
    }
    out.push(hd.to_string());
    out.extend(ss.into_iter().map(|s| format!("  {s}")));
}

/// `prettyNameSpace`.
pub fn pretty_name_space(ns: &NameSpace) -> Vec<String> {
    let mut out = Vec::new();
    block_of_lines(
        &mut out,
        "names",
        ns.names
            .iter()
            .map(|(x, ys)| {
                let ys: Vec<String> = ys
                    .iter()
                    .map(|y| {
                        // `PrettyWithInstance`.
                        use crate::common::IsInstanceDef;
                        if y.metadata.is_instance_def().is_some() {
                            format!("instance {y}")
                        } else {
                            y.to_string()
                        }
                    })
                    .collect();
                format!("{x} --> [{}]", ys.join(", "))
            })
            .collect(),
    );
    block_of_lines(
        &mut out,
        "name parts",
        ns.name_parts
            .iter()
            .map(|(x, ys)| {
                format!(
                    "{x} --> [{}]",
                    ys.keys()
                        .map(|k| k.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect(),
    );
    block_of_lines(
        &mut out,
        "modules",
        ns.modules
            .iter()
            .map(|(x, ys)| {
                format!(
                    "{x} --> [{}]",
                    ys.iter()
                        .map(|y| y.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect(),
    );
    out
}

impl std::fmt::Display for NameSpace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&pretty_name_space(self).join("\n"))
    }
}

impl std::fmt::Display for Scope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut lines = vec![format!("scope {}", self.name)];
        for (nsid, ns) in self.name_spaces_with_id() {
            let mut block = Vec::new();
            block_of_lines(&mut block, &nsid.to_string(), pretty_name_space(ns));
            lines.extend(block.into_iter().map(|s| format!("  {s}")));
        }
        if !self.imports.is_empty() {
            let ks: Vec<String> = self.imports.keys().map(|k| k.to_string()).collect();
            let mut block = Vec::new();
            block_of_lines(&mut block, "imports", vec![format!("[{}]", ks.join(", "))]);
            lines.extend(block.into_iter().map(|s| format!("  {s}")));
        }
        f.write_str(&lines.join("\n"))
    }
}

impl std::fmt::Display for ScopeInfo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut lines = vec![
            "ScopeInfo".to_string(),
            format!("  current = {}", self.current),
        ];
        if !self.vars_to_bind.is_empty() {
            lines.push(format!("  toBind  = {}", show_locals(&self.vars_to_bind)));
        }
        if !self.locals.is_empty() {
            lines.push(format!("  locals  = {}", show_locals(&self.locals)));
        }
        if !self.fixities.is_empty() {
            let fs: Vec<String> = self
                .fixities
                .iter()
                .map(|(k, v)| format!("({k}, {v})"))
                .collect();
            lines.push(format!("  fixities= [{}]", fs.join(", ")));
        }
        lines.push(format!("  context = {:?}", self.precedence));
        lines.push("  modules".to_string());
        for s in self.modules.values() {
            lines.extend(s.to_string().lines().map(|l| format!("    {l}")));
        }
        f.write_str(&lines.join("\n"))
    }
}

fn show_locals(ls: &LocalVars) -> String {
    format!(
        "[{}]",
        ls.iter()
            .map(|(c, v)| format!("({c}, {v})"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

impl std::fmt::Display for OperatorScope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let scope: Vec<String> = self
            .scope
            .iter()
            .map(|(k, vs)| {
                format!(
                    "({k}, [{}])",
                    vs.iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect();
        let locals: Vec<String> = self
            .locals
            .iter()
            .map(|(k, v)| format!("({k}, {v})"))
            .collect();
        write!(f, "([{}], [{}])", scope.join(", "), locals.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abstract_syntax::name::NameMetadata;
    use crate::common::KwRange;
    use crate::concrete::name::simple_name;
    use crate::position::{Interval, Position, SrcFile};
    use crate::top_level_module_name::boot::ModuleNameHash;
    use agda_utils::intern;

    /* -- builders ---------------------------------------------------------- */

    fn cname(s: &str) -> CName {
        simple_name(s)
    }

    /// A concrete name carrying a distinguishable range, for the tests that
    /// check *which* copy of a name ends up as a map key.
    fn cname_at(s: &str, p: u32) -> CName {
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(p, 1, p), Position::new(p + 1, 1, p + 1)),
        );
        match cname(s) {
            CName::Name {
                in_scope, parts, ..
            } => CName::Name {
                range: r,
                in_scope,
                parts,
            },
            n => n,
        }
    }

    /// An abstract name whose `NameId` is determined by its spelling, so that
    /// two names built from the same string are the same name.
    fn aname(s: &str) -> Name {
        aname_n(s, 0)
    }

    /// As [`aname`], but with a disambiguating index: `aname_n("x", 1)` and
    /// `aname_n("x", 2)` are *different* names that print the same, which is
    /// exactly the situation an ambiguous concrete name creates.
    fn aname_n(s: &str, n: u64) -> Name {
        Name::make(
            NameId(
                (intern(s).index() as u64 + 1) * 1000 + n,
                ModuleNameHash::NONE,
            ),
            cname(s),
            Range::None,
            Fixity_::NONE,
            false,
        )
    }

    fn mname(ms: &[&str]) -> ModuleName {
        ModuleName::from_list(ms.iter().map(|m| aname(m)).collect())
    }

    fn qname(ms: &[&str], s: &str) -> QName {
        QName::new(mname(ms), aname(s))
    }

    fn abs(ms: &[&str], s: &str, kind: KindOfName) -> AbstractName {
        AbstractName {
            name: qname(ms, s),
            kind,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::none(),
        }
    }

    fn abs_n(ms: &[&str], s: &str, n: u64, kind: KindOfName) -> AbstractName {
        AbstractName {
            name: QName::new(mname(ms), aname_n(s, n)),
            kind,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::none(),
        }
    }

    fn amod(ms: &[&str]) -> AbstractModule {
        AbstractModule {
            name: mname(ms),
            lineage: WhyInScope::Defined,
        }
    }

    /// A scope named `m` with the given public names and modules.
    fn scope_of(
        m: &[&str],
        names: &[(CName, AbstractName)],
        mods: &[(CName, AbstractModule)],
    ) -> Scope {
        let mut s = Scope::empty();
        s.name = mname(m);
        for (x, y) in names {
            s = s.add_name_to_scope(NameSpaceId::PublicNS, x.clone(), y.clone());
        }
        for (x, y) in mods {
            s = s.add_module_to_scope(NameSpaceId::PublicNS, x.clone(), y.clone());
        }
        s
    }

    fn names_of(s: &Scope) -> Vec<String> {
        let m: NamesInScope = s.all_names_in_scope();
        m.keys().map(|k| k.to_string()).collect()
    }

    fn dir(
        using: CUsing,
        hiding: Vec<CImportedName>,
        renaming: CRenamingDirective,
    ) -> CImportDirective {
        CImportDirective {
            range: Range::None,
            using,
            hiding,
            renaming,
            public_open: None,
        }
    }

    fn ren(from: &str, to: CName) -> CRenaming {
        CRenaming {
            from: ImportedName::ImportedName(cname(from)),
            to: ImportedName::ImportedName(to),
            fixity: None,
            to_range: Range::None,
        }
    }

    /* -- list union -------------------------------------------------------- */

    #[test]
    fn list1_union_keeps_the_left_order_and_drops_duplicates() {
        let a = List1::cons(1, vec![2, 3]);
        let b = List1::cons(3, vec![4, 2, 5]);
        assert_eq!(list1_union(a, b).as_slice(), &[1, 2, 3, 4, 5]);
    }

    /* -- merging ----------------------------------------------------------- */

    #[test]
    fn merge_scope_unions_the_name_spaces() {
        let s1 = scope_of(
            &["M"],
            &[(cname("x"), abs(&["M"], "x", KindOfName::FunName))],
            &[],
        );
        let s2 = scope_of(
            &["N"],
            &[(cname("y"), abs(&["N"], "y", KindOfName::FunName))],
            &[],
        );
        let m = merge_scope(s1, s2);
        assert_eq!(names_of(&m), vec!["x", "y"]);
        // "The result has the name of the first scope."
        assert_eq!(m.name, mname(&["M"]));
    }

    #[test]
    fn merge_scope_collects_ambiguous_names_under_one_key() {
        let a1 = abs_n(&["M"], "x", 1, KindOfName::ConName);
        let a2 = abs_n(&["N"], "x", 2, KindOfName::ConName);
        let s1 = scope_of(&["M"], &[(cname("x"), a1.clone())], &[]);
        let s2 = scope_of(&["N"], &[(cname("x"), a2.clone())], &[]);
        let m = merge_scope(s1, s2);
        let names: NamesInScope = m.all_names_in_scope();
        let xs = names.get(&cname("x")).unwrap();
        assert_eq!(xs.len(), 2);
        assert_eq!(xs.as_slice(), &[a1, a2]);
    }

    #[test]
    fn merge_scope_is_idempotent_on_equal_names() {
        let a = abs(&["M"], "x", KindOfName::FunName);
        let s = scope_of(&["M"], &[(cname("x"), a)], &[]);
        let m = merge_scope(s.clone(), s.clone());
        let names: NamesInScope = m.all_names_in_scope();
        assert_eq!(names.get(&cname("x")).unwrap().len(), 1);
    }

    #[test]
    fn merge_scope_recomputes_nothing_but_still_knows_what_is_in_scope() {
        let a = abs(&["M"], "x", KindOfName::FunName);
        let s1 = scope_of(&["M"], &[(cname("x"), a.clone())], &[]);
        let s2 = scope_of(
            &["N"],
            &[(cname("y"), abs(&["N"], "y", KindOfName::FunName))],
            &[],
        );
        let m = merge_scope(s1, s2);
        assert!(m
            .name_space(NameSpaceId::PublicNS)
            .in_scope
            .contains(&a.name));
    }

    #[test]
    fn merge_scopes_takes_the_name_of_the_first() {
        let s1 = scope_of(&["M"], &[], &[]);
        let s2 = scope_of(&["N"], &[], &[]);
        let s3 = scope_of(&["O"], &[], &[]);
        assert_eq!(merge_scopes(vec![s1, s2, s3]).name, mname(&["M"]));
    }

    /* -- import directives ------------------------------------------------- */

    fn abc_scope() -> Scope {
        scope_of(
            &["M"],
            &[
                (cname("a"), abs(&["M"], "a", KindOfName::FunName)),
                (cname("b"), abs(&["M"], "b", KindOfName::FunName)),
                (cname("c"), abs(&["M"], "c", KindOfName::FunName)),
            ],
            &[(cname("Sub"), amod(&["M", "Sub"]))],
        )
    }

    #[test]
    fn the_null_directive_is_the_identity() {
        let s = abc_scope();
        let (s2, n, m) =
            apply_import_directive_(&dir(CUsing::UseEverything, vec![], vec![]), s.clone());
        assert_eq!(s2, s);
        assert!(n.is_empty() && m.is_empty());
    }

    #[test]
    fn using_keeps_only_the_named() {
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedName(cname("a"))]),
            vec![],
            vec![],
        );
        let s = apply_import_directive(&d, abc_scope());
        assert_eq!(names_of(&s), vec!["a"]);
    }

    #[test]
    fn using_a_module_keeps_the_module_not_the_name() {
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedModule(cname("Sub"))]),
            vec![],
            vec![],
        );
        let s = apply_import_directive(&d, abc_scope());
        assert!(names_of(&s).is_empty());
        let mods: ModulesInScope = s.all_names_in_scope();
        assert_eq!(
            mods.keys().map(|k| k.to_string()).collect::<Vec<_>>(),
            vec!["Sub"]
        );
    }

    #[test]
    fn using_rekeys_the_scope_with_the_directives_own_names() {
        // `Set.lookupKey` returns the name stored in the set, i.e. the one the
        // user wrote in the directive, so that highlighting points at the
        // directive.  The scope's own `a` has no range; the directive's has.
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedName(cname_at("a", 7))]),
            vec![],
            vec![],
        );
        let s = apply_import_directive(&d, abc_scope());
        let names: NamesInScope = s.all_names_in_scope();
        let (k, _) = names.iter().next().unwrap();
        assert_eq!(k.range().start().map(|p| p.pos), Some(7));
    }

    #[test]
    fn hiding_removes_the_named() {
        let d = dir(
            CUsing::UseEverything,
            vec![ImportedName::ImportedName(cname("b"))],
            vec![],
        );
        let s = apply_import_directive(&d, abc_scope());
        assert_eq!(names_of(&s), vec!["a", "c"]);
    }

    #[test]
    fn renaming_moves_a_name_and_hides_the_original() {
        let d = dir(CUsing::UseEverything, vec![], vec![ren("a", cname("a2"))]);
        let s = apply_import_directive(&d, abc_scope());
        assert_eq!(names_of(&s), vec!["a2", "b", "c"]);
        // The abstract name behind `a2` is still `M.a`.
        let names: NamesInScope = s.all_names_in_scope();
        assert_eq!(
            names.get(&cname("a2")).unwrap().head().name,
            qname(&["M"], "a")
        );
    }

    #[test]
    fn renaming_sets_the_binding_site_to_the_new_name() {
        let d = dir(
            CUsing::UseEverything,
            vec![],
            vec![ren("a", cname_at("a2", 11))],
        );
        let s = apply_import_directive(&d, abc_scope());
        let names: NamesInScope = s.all_names_in_scope();
        let a = names.get(&cname("a2")).unwrap().head().clone();
        assert_eq!(a.name.name.binding_site.start().map(|p| p.pos), Some(11));
    }

    #[test]
    fn renaming_can_set_a_new_fixity() {
        use crate::fixity::{Associativity, Fixity, FixityLevel, PrecedenceLevel};
        let fx = Fixity::new(
            Range::None,
            FixityLevel::Related(PrecedenceLevel(42.0)),
            Associativity::LeftAssoc,
        );
        let mut r = ren("a", cname("a2"));
        r.fixity = Some(fx.clone());
        let s = apply_import_directive(&dir(CUsing::UseEverything, vec![], vec![r]), abc_scope());
        let names: NamesInScope = s.all_names_in_scope();
        let a = names.get(&cname("a2")).unwrap().head().clone();
        assert_eq!(*LensFixity::fixity(&a), fx);
    }

    #[test]
    fn renaming_onto_a_name_that_is_still_in_scope_clashes() {
        // `renaming (a to b)` while `b` is still imported.
        let d = dir(CUsing::UseEverything, vec![], vec![ren("a", cname("b"))]);
        let (_, name_clashes, module_clashes) = apply_import_directive_(&d, abc_scope());
        assert_eq!(
            name_clashes
                .iter()
                .map(|k| k.to_string())
                .collect::<Vec<_>>(),
            vec!["b"]
        );
        assert!(module_clashes.is_empty());
    }

    #[test]
    fn renaming_onto_a_hidden_name_does_not_clash() {
        let d = dir(
            CUsing::UseEverything,
            vec![ImportedName::ImportedName(cname("b"))],
            vec![ren("a", cname("b"))],
        );
        let (s, name_clashes, _) = apply_import_directive_(&d, abc_scope());
        assert!(name_clashes.is_empty());
        assert_eq!(names_of(&s), vec!["b", "c"]);
    }

    /* -- import directive diagnostics -------------------------------------- */

    fn problems(d: &CImportDirective) -> Vec<ImportDirectiveProblem> {
        apply_import_directive_checked(d, abc_scope()).2
    }

    #[test]
    fn a_name_mentioned_twice_in_a_directive_is_an_error() {
        let d = dir(
            CUsing::UseEverything,
            vec![ImportedName::ImportedName(cname("a"))],
            vec![ren("a", cname("a2"))],
        );
        assert!(problems(&d)
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::RepeatedNamesInImportDirective(_))));
    }

    #[test]
    fn duplicates_in_using_are_dropped_with_a_warning() {
        let d = dir(
            CUsing::Using(vec![
                ImportedName::ImportedName(cname("a")),
                ImportedName::ImportedName(cname("a")),
            ]),
            vec![],
            vec![],
        );
        let (d2, s, ps) = apply_import_directive_checked(&d, abc_scope());
        assert!(ps
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::DuplicateUsing(_))));
        match &d2.using {
            // Exactly one `a` survives.  (There may be a second entry: an
            // imported name that also names a module brings the module in
            // too, see `addExtraModules`.)
            CUsing::Using(xs) => assert_eq!(
                xs.iter()
                    .filter(|x| **x == ImportedName::ImportedName(cname("a")))
                    .count(),
                1
            ),
            _ => panic!("using clause lost"),
        }
        assert_eq!(names_of(&s), vec!["a"]);
    }

    #[test]
    fn renaming_something_not_in_scope_warns_and_is_dropped() {
        let d = dir(CUsing::UseEverything, vec![], vec![ren("zzz", cname("q"))]);
        let (d2, s, ps) = apply_import_directive_checked(&d, abc_scope());
        match ps
            .iter()
            .find(|p| matches!(p, ImportDirectiveProblem::ModuleDoesntExport { .. }))
        {
            Some(ImportDirectiveProblem::ModuleDoesntExport { missing, .. }) => {
                assert_eq!(missing.len(), 1);
            }
            _ => panic!("expected a ModuleDoesntExport warning"),
        }
        // The bad renaming is removed, so the scope is untouched.
        assert!(d2.renaming.is_empty());
        assert_eq!(names_of(&s), vec!["a", "b", "c"]);
    }

    #[test]
    fn using_something_not_in_scope_warns_and_is_dropped() {
        let d = dir(
            CUsing::Using(vec![
                ImportedName::ImportedName(cname("a")),
                ImportedName::ImportedName(cname("nope")),
            ]),
            vec![],
            vec![],
        );
        let (_, s, ps) = apply_import_directive_checked(&d, abc_scope());
        assert!(ps
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::ModuleDoesntExport { .. })));
        assert_eq!(names_of(&s), vec!["a"]);
    }

    #[test]
    fn importing_the_same_name_twice_is_an_error() {
        // `using (a) renaming (b to a)`: `a` is imported twice.
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedName(cname("a"))]),
            vec![],
            vec![ren("b", cname("a"))],
        );
        assert!(problems(&d)
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::DuplicateImports(_))));
    }

    #[test]
    fn hiding_a_name_next_to_using_is_useless() {
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedName(cname("a"))]),
            vec![ImportedName::ImportedName(cname("b"))],
            vec![],
        );
        let (d2, _, ps) = apply_import_directive_checked(&d, abc_scope());
        assert!(ps
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::UselessHiding(_))));
        // `hiding` has served its purpose and is emptied.
        assert!(d2.hiding.is_empty());
    }

    #[test]
    fn a_fixity_on_renaming_module_is_useless() {
        use crate::fixity::Fixity;
        let d = dir(
            CUsing::UseEverything,
            vec![],
            vec![CRenaming {
                from: ImportedName::ImportedModule(cname("Sub")),
                to: ImportedName::ImportedModule(cname("Sub2")),
                fixity: Some(Fixity::NONE),
                to_range: Range::None,
            }],
        );
        assert!(problems(&d)
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::FixityInRenamingModule(_))));
    }

    #[test]
    fn a_clash_via_renaming_is_reported_by_the_checked_version_too() {
        let d = dir(CUsing::UseEverything, vec![], vec![ren("a", cname("b"))]);
        assert!(problems(&d).iter().any(|p| matches!(
            p,
            ImportDirectiveProblem::ClashesViaRenaming(NameOrModule::NameNotModule, _)
        )));
    }

    #[test]
    fn a_directive_may_not_mention_private_things() {
        // Issue #4773: `restrictPrivate` runs before the directive is applied,
        // so a private name is simply not there to be used.
        let mut s = abc_scope();
        s = s.add_name_to_scope(
            NameSpaceId::PrivateNS,
            cname("p"),
            abs(&["M"], "p", KindOfName::FunName),
        );
        let d = dir(
            CUsing::Using(vec![ImportedName::ImportedName(cname("p"))]),
            vec![],
            vec![],
        );
        let (_, s2, ps) = apply_import_directive_checked(&d, s);
        assert!(ps
            .iter()
            .any(|p| matches!(p, ImportDirectiveProblem::ModuleDoesntExport { .. })));
        assert!(names_of(&s2).is_empty());
    }

    /* -- lineage ----------------------------------------------------------- */

    #[test]
    fn in_scope_because_records_the_opening() {
        let s = abc_scope();
        let q = CQName::QName(cname("M"));
        let s = s.in_scope_because(|w| WhyInScope::Opened(q.clone(), std::rc::Rc::new(w)));
        let names: NamesInScope = s.all_names_in_scope();
        let a = names.get(&cname("a")).unwrap().head().clone();
        assert_eq!(
            a.lineage,
            WhyInScope::Opened(q, std::rc::Rc::new(WhyInScope::Defined))
        );
    }

    #[test]
    fn why_in_scope_explains_the_chain() {
        let opened = WhyInScope::Opened(
            CQName::QName(cname("M")),
            std::rc::Rc::new(WhyInScope::Applied(
                CQName::QName(cname("N")),
                std::rc::Rc::new(WhyInScope::Defined),
            )),
        );
        let lines = why_in_scope_lines(&Range::None, &opened);
        assert_eq!(
            lines,
            vec![
                "- the opening of M at ",
                "- the application of N at ",
                "- its definition at "
            ]
        );
        assert_eq!(
            kind_of_name_noun(KindOfName::CoConName),
            "coinductive constructor"
        );
        assert_eq!(
            kind_of_name_noun(KindOfName::DisallowedGeneralizeName),
            "generalizable variable from let open"
        );
    }

    #[test]
    fn an_anonymous_opening_is_skipped_in_the_explanation() {
        let why = WhyInScope::Opened(
            CQName::QName(CName::no_name_()),
            std::rc::Rc::new(WhyInScope::Defined),
        );
        assert_eq!(why_in_scope_lines(&Range::None, &why).len(), 1);
    }

    /* -- kinds ------------------------------------------------------------- */

    #[test]
    fn def_name_kinds_are_exactly_those_above_data_name() {
        let all: Vec<KindOfName> = KindOfName::ALL
            .iter()
            .copied()
            .filter(|&k| is_def_name(k))
            .collect();
        assert_eq!(all, DEF_NAME_KINDS);
    }

    #[test]
    fn kinds_of_names_membership() {
        let some = KindsOfNames::some([KindOfName::ConName, KindOfName::FldName]);
        assert!(some.contains(KindOfName::ConName));
        assert!(!some.contains(KindOfName::FunName));
        let except = KindsOfNames::except([KindOfName::ConName]);
        assert!(!except.contains(KindOfName::ConName));
        assert!(except.contains(KindOfName::FunName));
        assert!(KindsOfNames::all().contains(KindOfName::ConName));
    }

    #[test]
    fn constructor_induction_is_approximated_only_when_unambiguous() {
        assert_eq!(
            is_con_name(KindOfName::CoConName),
            Some(Induction::CoInductive)
        );
        assert_eq!(is_con_name(KindOfName::FunName), None);
        assert_eq!(
            exact_con_induction([Induction::Inductive]),
            Some(Induction::Inductive)
        );
        assert_eq!(
            exact_con_induction([Induction::Inductive, Induction::CoInductive]),
            None
        );
        assert_eq!(
            con_kind_of_name_([Induction::Inductive, Induction::CoInductive]),
            KindOfName::ConName
        );
    }

    /* -- name resolution --------------------------------------------------- */

    /// A `ScopeInfo` whose current module `M` has the given names, with the
    /// inverse maps recomputed.
    fn info_with(names: &[(CName, AbstractName)]) -> ScopeInfo {
        let s = scope_of(&["M"], names, &[]);
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), s);
        info.recompute_inverse_scope()
    }

    #[test]
    fn scope_lookup_finds_a_name_with_its_access() {
        let a = abs(&["M"], "a", KindOfName::FunName);
        let info = info_with(&[(cname("a"), a.clone())]);
        let rs: Vec<(AbstractName, Access)> = info.scope_lookup_(&CQName::QName(cname("a")));
        assert_eq!(rs.len(), 1);
        assert_eq!(rs[0].0, a);
        assert_eq!(rs[0].1, Access::PublicAccess);
        let none: Vec<AbstractName> = info.scope_lookup(&CQName::QName(cname("zzz")));
        assert!(none.is_empty());
    }

    #[test]
    fn scope_lookup_reports_every_alternative_of_an_ambiguous_name() {
        let a1 = abs_n(&["M"], "c", 1, KindOfName::ConName);
        let a2 = abs_n(&["M"], "c", 2, KindOfName::CoConName);
        let mut s = scope_of(&["M"], &[(cname("c"), a1.clone())], &[]);
        s = s.add_name_to_scope(NameSpaceId::PublicNS, cname("c"), a2.clone());
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), s);
        let info = info.recompute_inverse_scope();
        let rs: Vec<AbstractName> = info.scope_lookup(&CQName::QName(cname("c")));
        assert_eq!(rs, vec![a1.clone(), a2.clone()]);

        // Both are in scope, and both can be printed back.
        assert!(info.is_name_in_scope(&a1.name));
        assert!(info.is_name_in_scope(&a2.name));

        // Ambiguity is allowed for constructors but not in general.
        assert_eq!(
            info.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousNothing, &a1.name),
            Vec::new()
        );
        assert_eq!(
            info.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousConProjs, &a1.name),
            vec![CQName::QName(cname("c"))]
        );
        assert_eq!(
            info.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousAnything, &a1.name),
            vec![CQName::QName(cname("c"))]
        );
    }

    #[test]
    fn an_ambiguous_field_is_only_unambiguous_among_fields() {
        let a1 = abs_n(&["M"], "f", 1, KindOfName::FldName);
        let a2 = abs_n(&["M"], "f", 2, KindOfName::FunName);
        let mut s = scope_of(&["M"], &[(cname("f"), a1.clone())], &[]);
        s = s.add_name_to_scope(NameSpaceId::PublicNS, cname("f"), a2);
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), s);
        let info = info.recompute_inverse_scope();
        // The first resolvent is a field but the second is not, so
        // `AmbiguousConProjs` is not enough.
        assert_eq!(
            info.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousConProjs, &a1.name),
            Vec::new()
        );
    }

    #[test]
    fn inverse_lookup_prefers_the_less_qualified_rendering() {
        // `M` has `a`, and a submodule `S` that also exports it, so `a` can be
        // printed as `a` or as `S.a`.
        let a = abs(&["M"], "a", KindOfName::FunName);
        let sub = scope_of(&["M", "S"], &[(cname("a"), a.clone())], &[]);
        let mut top = scope_of(&["M"], &[(cname("a"), a.clone())], &[]);
        top = top.add_module_to_scope(NameSpaceId::PublicNS, cname("S"), amod(&["M", "S"]));
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), top).update(mname(&["M", "S"]), sub);
        let info = info.recompute_inverse_scope();
        let rs = info.inverse_scope_lookup_name(&a.name);
        assert_eq!(rs.first(), Some(&CQName::QName(cname("a"))));
        assert!(info.is_name_in_scope_unqualified(&a.name));
    }

    #[test]
    fn ambiguous_name_reason_lists_every_alternative() {
        let a1 = abs_n(&["M"], "c", 1, KindOfName::ConName);
        let a2 = abs_n(&["M"], "c", 2, KindOfName::ConName);
        let r = AmbiguousNameReason::AmbiguousDeclName(List2::new(a1.clone(), a2.clone(), vec![]));
        assert_eq!(r.names().as_slice(), &[a1.name.clone(), a2.name.clone()]);

        let v = LocalVar::new(aname("c"), BindingSource::LambdaBound);
        let r = AmbiguousNameReason::AmbiguousLocalVar(Box::new(v), List1::singleton(a1.clone()));
        assert_eq!(r.names().len(), 2);
    }

    /* -- restricting ------------------------------------------------------- */

    #[test]
    fn restrict_private_drops_the_private_name_space_and_the_imports() {
        let mut s = abc_scope();
        s = s.add_name_to_scope(
            NameSpaceId::PrivateNS,
            cname("p"),
            abs(&["M"], "p", KindOfName::FunName),
        );
        s.imports = OrdMap::unit(CQName::QName(cname("I")), mname(&["I"]));
        let exported_before: NamesInScope = s.exported_names_in_scope();
        let r = s.restrict_private();
        assert!(r.imports.is_empty());
        assert_eq!(names_of(&r), vec!["a", "b", "c"]);
        // `exportedNamesInScope . restrictPrivate == exportedNamesInScope`.
        let exported_after: NamesInScope = r.exported_names_in_scope();
        assert_eq!(exported_before, exported_after);
    }

    #[test]
    fn set_scope_access_moves_everything_to_one_name_space() {
        let s = abc_scope().set_scope_access(NameSpaceId::PrivateNS);
        assert!(s.name_space(NameSpaceId::PublicNS).names.is_empty());
        assert_eq!(s.name_space(NameSpaceId::PrivateNS).names.len(), 3);
    }

    #[test]
    fn disallow_generalized_vars_only_touches_generalizable_ones() {
        let s = scope_of(
            &["M"],
            &[
                (cname("g"), abs(&["M"], "g", KindOfName::GeneralizeName)),
                (cname("f"), abs(&["M"], "f", KindOfName::FunName)),
            ],
            &[],
        )
        .disallow_generalized_vars();
        let names: NamesInScope = s.all_names_in_scope();
        assert_eq!(
            names.get(&cname("g")).unwrap().head().kind,
            KindOfName::DisallowedGeneralizeName
        );
        assert_eq!(
            names.get(&cname("f")).unwrap().head().kind,
            KindOfName::FunName
        );
    }

    #[test]
    fn rename_canonical_names_rewrites_names_modules_and_the_in_scope_set() {
        let a = abs(&["M"], "a", KindOfName::FunName);
        let s = scope_of(
            &["M"],
            &[(cname("a"), a.clone())],
            &[(cname("S"), amod(&["M", "S"]))],
        );
        let mut rd = BTreeMap::new();
        rd.insert(a.name.clone(), qname(&["N"], "a"));
        let mut rm = BTreeMap::new();
        rm.insert(mname(&["M", "S"]), mname(&["N", "S"]));
        let s = s.rename_canonical_names(&rd, &rm);
        let names: NamesInScope = s.all_names_in_scope();
        assert_eq!(
            names.get(&cname("a")).unwrap().head().name,
            qname(&["N"], "a")
        );
        let mods: ModulesInScope = s.all_names_in_scope();
        assert_eq!(
            mods.get(&cname("S")).unwrap().head().name,
            mname(&["N", "S"])
        );
        assert!(s
            .name_space(NameSpaceId::PublicNS)
            .in_scope
            .contains(&qname(&["N"], "a")));
    }

    #[test]
    fn public_modules_only_keeps_what_the_current_module_can_reach() {
        let reachable = scope_of(&["M", "R"], &[], &[]);
        let unreachable = scope_of(&["U"], &[], &[]);
        let mut top = scope_of(&["M"], &[], &[]);
        top = top.add_module_to_scope(NameSpaceId::PublicNS, cname("R"), amod(&["M", "R"]));
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), top)
            .update(mname(&["M", "R"]), reachable)
            .update(mname(&["U"]), unreachable);
        let pm = info.public_modules();
        assert!(pm.contains_key(&mname(&["M"])));
        assert!(pm.contains_key(&mname(&["M", "R"])));
        assert!(!pm.contains_key(&mname(&["U"])));
    }

    /* -- name parts -------------------------------------------------------- */

    #[test]
    fn operator_parts_are_indexed_but_plain_names_are_not() {
        let plus = crate::concrete::name::simple_binary_operator("+");
        let a = abs(&["M"], "+", KindOfName::FunName);
        let s = Scope::empty().add_name_to_scope(NameSpaceId::PublicNS, plus, a.clone());
        let nps = &s.name_space(NameSpaceId::PublicNS).name_parts;
        assert!(nps.contains_key(&intern("+")));

        // A name with no holes is not an operator, so it has no parts.
        let s2 = abc_scope();
        assert!(s2.name_space(NameSpaceId::PublicNS).name_parts.is_empty());
    }

    #[test]
    fn recompute_name_parts_agrees_with_incremental_insertion() {
        let plus = crate::concrete::name::simple_binary_operator("+");
        let a = abs(&["M"], "+", KindOfName::FunName);
        let s = Scope::empty().add_name_to_scope(NameSpaceId::PublicNS, plus, a);
        let s2 = s.clone().recompute_name_parts();
        assert_eq!(
            s.name_space(NameSpaceId::PublicNS).name_parts,
            s2.name_space(NameSpaceId::PublicNS).name_parts
        );
    }

    /* -- local variables --------------------------------------------------- */

    #[test]
    fn a_shadowed_local_prints_with_a_dot_and_is_not_returned() {
        let v = LocalVar::new(aname("x"), BindingSource::LambdaBound);
        assert_eq!(v.to_string(), "x");
        assert!(v.not_shadowed_local().is_some());
        let v = v.shadow_local(List1::singleton(abs(&["M"], "x", KindOfName::FunName)));
        assert_eq!(v.to_string(), ".x");
        assert!(v.not_shadowed_local().is_none());
        assert!(not_shadowed_locals(&vec![(cname("x"), v)]).is_empty());
    }

    #[test]
    fn pattern_bound_becomes_lambda_bound_as_a_module_parameter() {
        let v = LocalVar::new(
            aname("x"),
            BindingSource::PatternBound(crate::common::Hiding::NotHidden),
        );
        assert_eq!(v.to_string(), "x");
        assert_eq!(
            v.pattern_to_module_bound().binding_source,
            BindingSource::LambdaBound
        );
    }

    /* -- memory: structural sharing --------------------------------------- */

    /// A scope with `n` public names, to make the sharing question interesting.
    fn big_scope(n: u64) -> Scope {
        let mut s = Scope::empty();
        s.name = mname(&["Big"]);
        for i in 0..n {
            let x = cname(&format!("x{i}"));
            let a = AbstractName {
                name: QName::new(mname(&["Big"]), aname_n("x", i)),
                kind: KindOfName::FunName,
                lineage: WhyInScope::Defined,
                metadata: NameMetadata::none(),
            };
            s = s.add_name_to_scope(NameSpaceId::PublicNS, x, a);
        }
        s
    }

    #[test]
    fn cloning_a_scope_does_not_copy_its_maps() {
        // This is the property the whole representation is chosen for: a module
        // application copies a scope, and the copy must share, not duplicate.
        let s = big_scope(2000);
        let t = s.clone();
        for nsid in NameSpaceId::ALL {
            assert!(
                s.name_space(nsid).names.ptr_eq(&t.name_space(nsid).names),
                "the {nsid} name map was copied"
            );
            assert!(s
                .name_space(nsid)
                .modules
                .ptr_eq(&t.name_space(nsid).modules));
            assert!(s
                .name_space(nsid)
                .name_parts
                .ptr_eq(&t.name_space(nsid).name_parts));
        }
        assert!(s.imports.ptr_eq(&t.imports));
    }

    #[test]
    fn cloning_a_scope_info_does_not_copy_its_modules() {
        let mut info = ScopeInfo::empty();
        info.modules = OrdMap::unit(mname(&["Big"]), big_scope(2000));
        let copy = info.clone();
        assert!(info.modules.ptr_eq(&copy.modules));
        assert!(info.in_scope.ptr_eq(&copy.in_scope));
    }

    #[test]
    fn merging_a_small_scope_into_a_big_one_keeps_the_big_one_intact() {
        let big = big_scope(2000);
        let small = scope_of(
            &["S"],
            &[(
                cname("just-one"),
                abs(&["S"], "just-one", KindOfName::FunName),
            )],
            &[],
        );
        let merged = merge_scope(big.clone(), small);
        // The original is untouched — persistence, not mutation.
        assert_eq!(big.name_space(NameSpaceId::PublicNS).names.len(), 2000);
        assert_eq!(merged.name_space(NameSpaceId::PublicNS).names.len(), 2001);
        // ... and the untouched name spaces are still literally the same maps.
        assert!(big
            .name_space(NameSpaceId::ImportedNS)
            .names
            .ptr_eq(&merged.name_space(NameSpaceId::ImportedNS).names));
    }

    #[test]
    fn restricting_the_private_name_space_shares_the_public_one() {
        let s = big_scope(2000);
        let r = s.clone().restrict_private();
        assert!(s
            .name_space(NameSpaceId::PublicNS)
            .names
            .ptr_eq(&r.name_space(NameSpaceId::PublicNS).names));
        assert!(r.name_space(NameSpaceId::PrivateNS).names.is_empty());
    }

    #[test]
    fn a_scope_is_a_handful_of_words() {
        // Three name spaces of four persistent handles, plus a module name, a
        // parent list, an import map and a tag.  Nothing in here is a name
        // *table*: they all live behind refcounted roots.
        assert!(
            std::mem::size_of::<NameSpace>() <= 4 * 32,
            "{}",
            std::mem::size_of::<NameSpace>()
        );
        assert!(
            std::mem::size_of::<Scope>() <= 3 * std::mem::size_of::<NameSpace>() + 80,
            "{}",
            std::mem::size_of::<Scope>()
        );
    }

    /* -- misc -------------------------------------------------------------- */

    #[test]
    fn scope_copy_info_counts_the_copies() {
        let mut c = ScopeCopyInfo::default();
        c.names.insert(
            qname(&["M"], "a"),
            List1::cons(qname(&["N"], "a"), vec![qname(&["O"], "a")]),
        );
        assert_eq!(renaming_size(&c.names), 2);
        assert!(!c.is_empty());
    }

    #[test]
    fn live_names_are_kept_alive_by_their_module() {
        let live = LiveNames::SomeLiveNames {
            modules: [mname(&["M"])].into_iter().collect(),
            names: BTreeSet::new(),
        };
        assert!(live.is_name_alive(&qname(&["M", "Sub"], "x")));
        assert!(!live.is_name_alive(&qname(&["N"], "x")));
        assert!(LiveNames::AllLiveNames.is_name_alive(&qname(&["N"], "x")));
        assert!(matches!(
            live.clone().append(LiveNames::AllLiveNames),
            LiveNames::AllLiveNames
        ));
    }

    #[test]
    fn name_space_ids_are_in_the_upstream_order() {
        assert_eq!(NameSpaceId::PrivateNS.index(), 0);
        assert_eq!(NameSpaceId::PublicNS.index(), 1);
        assert_eq!(NameSpaceId::ImportedNS.index(), 2);
        assert_eq!(
            local_name_space(&Access::PublicAccess),
            NameSpaceId::PublicNS
        );
        assert_eq!(
            local_name_space(&Access::PrivateAccess(
                KwRange::default(),
                Default::default()
            )),
            NameSpaceId::PrivateNS
        );
        assert_eq!(
            name_space_access(NameSpaceId::ImportedNS),
            Access::PublicAccess
        );
    }

    #[test]
    fn an_empty_scope_info_has_the_anonymous_module() {
        let info = ScopeInfo::empty();
        assert_eq!(info.current, ModuleName::none());
        assert!(info.modules.contains_key(&ModuleName::none()));
        assert_eq!(info, ScopeInfo::empty());
    }

    #[test]
    fn map_union_is_left_biased_whichever_side_is_bigger() {
        // `im`'s own `OrdMap::union` gets this wrong when the right operand is
        // the larger one; see the note on `map_union_left`.
        let small: OrdMap<i32, i32> = OrdMap::unit(3, 30);
        let big: OrdMap<i32, i32> = vec![(2, 2), (3, 4), (5, 5)].into_iter().collect();
        assert_eq!(
            map_union_left(small.clone(), big.clone()).get(&3),
            Some(&30)
        );
        assert_eq!(map_union_left(big, small).get(&3), Some(&4));
    }

    #[test]
    fn set_union_is_left_biased_whichever_side_is_bigger() {
        // Elements that compare equal but are distinguishable: the left one
        // must survive, as `Data.Set.union` guarantees.
        #[derive(Clone, Debug)]
        struct Tagged(i32, &'static str);
        impl PartialEq for Tagged {
            fn eq(&self, o: &Self) -> bool {
                self.0 == o.0
            }
        }
        impl Eq for Tagged {}
        impl PartialOrd for Tagged {
            fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
                Some(self.cmp(o))
            }
        }
        impl Ord for Tagged {
            fn cmp(&self, o: &Self) -> std::cmp::Ordering {
                self.0.cmp(&o.0)
            }
        }
        let small: OrdSet<Tagged> = OrdSet::unit(Tagged(3, "left"));
        let big: OrdSet<Tagged> = vec![Tagged(2, "r"), Tagged(3, "right"), Tagged(5, "r")]
            .into_iter()
            .collect();
        let u = set_union_left(small.clone(), big.clone());
        assert_eq!(u.iter().find(|t| t.0 == 3).unwrap().1, "left");
        let u = set_union_left(big, small);
        assert_eq!(u.iter().find(|t| t.0 == 3).unwrap().1, "right");
    }
}
