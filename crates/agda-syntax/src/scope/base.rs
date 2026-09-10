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
    AbstractModule, AbstractName, HasNameBindingSite, HasNameId, KindOfName, ModuleName, Name,
    NameId, QName, Suffix, WhyInScope,
};
use crate::common::{
    private_access_inserted, Access, Induction, ImportedName, Renaming, Using,
};
use crate::concrete::name::{
    IsNoName, LensInScope, Name as CName, NameInScope, NamePart, QName as CQName,
};
use crate::concrete::{
    HidingDirective as CHidingDirective, ImportDirective as CImportDirective,
    ImportedName as CImportedName, Renaming as CRenaming, RenamingDirective as CRenamingDirective,
    Using as CUsing,
};
use crate::fixity::{Fixity, Fixity_, LensFixity, PrecedenceStack};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::{List1, Symbol};
use im::{HashMap as ImHashMap, OrdMap, OrdSet};
use std::collections::{BTreeMap, BTreeSet};

pub use crate::abstract_syntax::name::{KindOfName as Kind, WhyInScope as Why};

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
            name_spaces: [
                NameSpace::empty(),
                NameSpace::empty(),
                NameSpace::empty(),
            ],
            imports: OrdMap::new(),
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
            let ns = std::mem::replace(&mut self.name_spaces[nsid.index()], NameSpace::empty());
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
    /// `_scopeInverseName`.
    pub inverse_name: NameMap,
    /// `_scopeInverseModule`.
    pub inverse_module: ModuleMap,
    /// `_scopeInScope`.
    pub in_scope: InScopeSet,
    /// `_scopeFixities`: maps concrete names to fixities.
    pub fixities: Fixities,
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
        concrete.extend(other.concrete);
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
    /// `emptyScopeInfo`.
    pub fn empty() -> ScopeInfo {
        ScopeInfo {
            current: ModuleName::none(),
            modules: OrdMap::unit(ModuleName::none(), Scope::empty()),
            vars_to_bind: Vec::new(),
            locals: Vec::new(),
            precedence: PrecedenceStack::default(),
            inverse_name: ImHashMap::new(),
            inverse_module: ImHashMap::new(),
            in_scope: OrdSet::new(),
            fixities: BTreeMap::new(),
        }
    }

    /// The scope of a module known to be in this `ScopeInfo`.
    ///
    /// Panics where upstream's `fromMaybe __IMPOSSIBLE__` would.
    fn module_scope(&self, m: &ModuleName) -> &Scope {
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
    PatternBound(crate::common::Hiding),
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
pub type InScopeSet = OrdSet<QName>;

impl NameSpace {
    /// `emptyNameSpace`.
    pub fn empty() -> NameSpace {
        NameSpace {
            names: OrdMap::new(),
            name_parts: OrdMap::new(),
            modules: OrdMap::new(),
            in_scope: OrdSet::new(),
        }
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
                (0..=xs.len())
                    .any(|i| modules.contains(&ModuleName::from_list(xs[..i].to_vec())))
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
