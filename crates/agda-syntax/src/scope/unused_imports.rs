//! Mirrors `Agda.Syntax.Scope.UnusedImports`: warn about unused imports.
//!
//! For each `open` statement we want to warn about the concrete names it
//! brought into scope that are not referenced afterwards.  To that end, every
//! time the scope checker looks a concrete name up it calls [`looked_up_name`]
//! with the result, and every `open` calls [`register_module_opening`] with the
//! names it introduced.  When the file has been checked, [`unused_imports`]
//! walks the record and reports what was never used.
//!
//! # Deviation from the Haskell original
//!
//! The three exported functions are `ScopeM ()`/`TCM ()` upstream and reach
//! into the `TCState` through lenses, read the enabled-warning set and the
//! `--qualified-instances` flag, and call `warning`.  Here they are pure
//! functions over the [`UnusedImportsState`] that upstream keeps in the
//! `TCState`, taking the flags as arguments and *returning* the warnings.  The
//! computation — which is all of the interesting content — is unchanged; a
//! caller in `TCM` supplies `stWarningSet`, `stDisambiguatedNames` and
//! `optQualifiedInstances` and turns each [`UnusedImports`] into the
//! corresponding `Warning`.
//!
//! `withCurrentModule parent` and `setCurrentRange` around the warning are the
//! caller's business too; the `parent` module and the range are in the returned
//! value.

use super::base::{
    merge_names_many, List2, NamesInScope, OpenedModule, ResolvedName, Scope, UnusedImportsState,
};
use crate::abstract_syntax::name::{AbstractName, ModuleName, QName, WhyInScope};
use crate::common::{IsInstanceDef, KwRange};
use crate::concrete::name::{Name as CName, QName as CQName};
use crate::concrete::ImportDirective as CImportDirective;
use crate::position::{HasRange, Range, SetRange};
use agda_utils::List1;
use std::collections::BTreeMap;

/// `rangeToPosPos`: the character offset a name starts at.
///
/// `None` when the name has no range, which happens e.g. for a name that came
/// from an expanded ellipsis.
pub fn range_to_pos_pos<A: HasRange + ?Sized>(x: &A) -> Option<u32> {
    x.range().start().map(|p| p.pos)
}

/// Call this whenever a concrete name was translated to an abstract one.
///
/// `lookedupName`.
pub fn looked_up_name(st: &mut UnusedImportsState, x: &CQName, r: &ResolvedName) {
    let add = |st: &mut UnusedImportsState, ys: &List1<AbstractName>| {
        match List2::from_list1(ys.clone()) {
            None => st.unambiguous_lookups.push(ys.head().clone()),
            // A concrete identifier can have no range, e.g. when it comes from
            // an expanded ellipsis.  Then the lookup is not recorded: it will
            // already have been recorded for the original left-hand side that
            // the ellipsis expansion duplicated.
            Some(xs) => {
                if let Some(i) = range_to_pos_pos(x) {
                    st.ambiguous_lookups.insert(i, xs);
                }
            }
        }
    };
    match r {
        ResolvedName::DefinedName(_, y, _) => st.unambiguous_lookups.push((**y).clone()),
        ResolvedName::FieldName(ys) => add(st, ys),
        ResolvedName::ConstructorName(_, ys) => add(st, ys),
        ResolvedName::PatternSynResName(ys) => add(st, ys),
        ResolvedName::VarName { .. } | ResolvedName::UnknownName => {}
    }
}

/// Call this when opening a module, with all the names it brings into scope.
///
/// `registerModuleOpening`.  `do_warn` is upstream's
/// `UnusedImports_ \`Set.member\` stWarningSet`: when the warning is off we do
/// not collect the information at all, so that e.g. the automatically inserted
/// `open import Agda.Primitive using (Set)` produces nothing.
///
/// Panics where upstream has `__IMPOSSIBLE__`: the scope passed in has been
/// through `restrictPrivate`, so its imports are empty.
pub fn register_module_opening(
    st: &mut UnusedImportsState,
    do_warn: bool,
    kwr: KwRange,
    current_module: ModuleName,
    x: &CQName,
    dir: &CImportDirective,
    scope: &Scope,
) {
    assert!(
        scope.imports.is_empty(),
        "registerModuleOpening: imports should have been removed by restrictPrivate"
    );
    if !do_warn || dir.public_open.is_some() {
        return;
    }
    let m = scope.name.clone().set_range(x.range());
    let brought_into_scope: NamesInScope =
        merge_names_many(scope.name_spaces.iter().map(|ns| ns.names.clone()));
    let k = range_to_pos_pos(x).expect("an `open` statement has a range");
    let has_dir = !dir.using.is_null() || !dir.renaming.is_empty();
    st.opened_modules.insert(
        k,
        OpenedModule {
            range: kwr,
            parent: current_module,
            module: m,
            has_dir,
            scope: brought_into_scope,
        },
    );
}

/// One `UnusedImports` warning.
///
/// `Warning`'s `UnusedImports m mnames`, plus the range and parent module that
/// `warnUnusedImports` wraps the warning in with `setCurrentRange` and
/// `withCurrentModule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnusedImports {
    /// The range of the `open` keyword together with the opened module.
    pub range: Range,
    /// The module the warning is reported in.
    pub parent: ModuleName,
    /// The module that was opened.
    pub module: ModuleName,
    /// `None` warns about the whole `open`; `Some` about these names.
    pub names: Option<List1<CName>>,
}

/// Generate the unused-import warnings for each opened module.
///
/// `warnUnusedImports`.  Assumes every name has been looked up via
/// [`looked_up_name`].
///
/// * `disambiguated` is upstream's `stDisambiguatedNames`, which the *type*
///   checker fills in: it says which of an ambiguous name's candidates was
///   actually meant.  A missing entry means "count them all", as upstream.
/// * `qualified_instances` is `--qualified-instances`.  If instances can be
///   used qualified they do not need to be imported, so unused instances are
///   worth warning about.
/// * `warn_all` is `UnusedImportsAll_ \`Set.member\` stWarningSet`.
pub fn unused_imports(
    st: &UnusedImportsState,
    disambiguated: &BTreeMap<u32, QName>,
    qualified_instances: bool,
    warn_all: bool,
) -> Vec<UnusedImports> {
    // Disambiguate the overloaded lookups.
    let mut all_lookups: Vec<AbstractName> = st.unambiguous_lookups.clone();
    for (i, ys) in st.ambiguous_lookups.iter() {
        match disambiguated.get(i) {
            Some(x) => all_lookups.extend(ys.iter().filter(|y| y.name == *x).cloned()),
            None => all_lookups.extend(ys.iter().cloned()),
        }
    }

    // To make a set out of the looked-up `AbstractName`s we must convert them
    // to `ImportedName`s, lest names from different openings be conflated.
    let lookups: Vec<ImportedName> = all_lookups.iter().filter_map(to_imported_name).collect();
    let is_used = |x: &ImportedName| {
        lookups.contains(x) || (!qualified_instances && x.name.is_instance_def().is_some())
    };

    let mut out = Vec::new();
    for om in st.opened_modules.values() {
        // Partition the names the `open` brought into scope into used and
        // unused.
        let mut used: Vec<(CName, List1<ImportedName>)> = Vec::new();
        let mut unused: Vec<(CName, List1<ImportedName>)> = Vec::new();
        for (x, ys) in om.scope.iter() {
            // Every name in an opened scope has an `Opened` lineage, so this
            // conversion cannot fail; upstream has `__IMPOSSIBLE_VERBOSE__`.
            let Some(ys) = ys
                .iter()
                .map(to_imported_name)
                .collect::<Option<Vec<_>>>()
                .and_then(List1::from_vec)
            else {
                panic!("name in an opened module without an `Opened` lineage");
            };
            let ys = ys.map(|y| ImportedName {
                where_: y.where_,
                name: y.name.set_range(x.range()),
            });
            if ys.iter().any(is_used) {
                used.push((x.clone(), ys));
            } else {
                unused.push((x.clone(), ys));
            }
        }

        let warn_each = |out: &mut Vec<UnusedImports>| {
            if let Some(unused1) =
                List1::from_vec(unused.iter().map(|(x, _)| x.clone()).collect())
            {
                out.push(UnusedImports {
                    range: om.range.range().fuse(&om.module.range()),
                    parent: om.parent.clone(),
                    module: om.module.clone(),
                    names: Some(unused1),
                });
            }
        };

        // If nothing was used, warn about the whole import.  If the `open` has
        // a `using` or `renaming` directive, or if `UnusedImportsAll_` is
        // enabled, warn about each unused name individually.  Otherwise say
        // nothing.
        if om.has_dir {
            warn_each(&mut out);
        } else if used.is_empty() {
            out.push(UnusedImports {
                range: om.range.range().fuse(&om.module.range()),
                parent: om.parent.clone(),
                module: om.module.clone(),
                names: None,
            });
        } else if warn_all {
            warn_each(&mut out);
        }
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Auxiliary definitions                                                      */
/* -------------------------------------------------------------------------- */

/// A wrapper around [`AbstractName`] that makes the position of the `Opened` in
/// the lineage available.
///
/// It is needed when `AbstractName`s are stored in sets, so that two names with
/// the same underlying `A.QName` brought into scope by two different `open`
/// statements are not conflated.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImportedName {
    /// `iWhere`: position of the `Opened` extracted from the `AbstractName`.
    pub where_: u32,
    /// `iName`.
    pub name: AbstractName,
}

impl HasRange for ImportedName {
    fn range(&self) -> Range {
        self.name.range()
    }
}

impl SetRange for ImportedName {
    fn set_range(self, r: Range) -> ImportedName {
        ImportedName {
            where_: self.where_,
            name: self.name.set_range(r),
        }
    }
}

impl IsInstanceDef for ImportedName {
    fn is_instance_def(&self) -> Option<KwRange> {
        self.name.is_instance_def()
    }
}

impl std::fmt::Display for ImportedName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} (at position {})", self.name, self.where_)
    }
}

/// `toImportedName`: convert an [`AbstractName`] to an [`ImportedName`] if it
/// was brought into scope by an `open` statement.
pub fn to_imported_name(x: &AbstractName) -> Option<ImportedName> {
    match &x.lineage {
        WhyInScope::Opened(m, _) => range_to_pos_pos(&*m).map(|i| ImportedName {
            where_: i,
            name: x.clone(),
        }),
        WhyInScope::Applied(..) | WhyInScope::Defined => None,
    }
}
