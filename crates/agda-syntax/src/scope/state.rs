//! Mirrors `Agda.Syntax.Scope.State`: general functions for stateful
//! manipulation of the scope.
//!
//! The module exists upstream only to break an import cycle between
//! `Agda.Syntax.Scope.Monad` and `Agda.Syntax.Scope.UnusedImports`.
//!
//! # Deviation from the Haskell original
//!
//! Everything here is phrased in terms of `TCM`: `type ScopeM = TCM`, and the
//! four functions are `useScope`/`modifyScope` wrappers.  The type-checking
//! monad is a separate port (`agda-tc`), and `Agda.Syntax.Scope.Monad` is not
//! ported at all yet, so what is here is the *state transformation* each of
//! those functions performs, on a [`ScopeInfo`] passed explicitly.  When the
//! monad lands, `ScopeM`'s versions should be one-line wrappers around these:
//!
//! | Haskell                    | here                          |
//! |----------------------------|-------------------------------|
//! | `getCurrentModule`         | [`get_current_module`]        |
//! | `setCurrentModule`         | [`set_current_module`]        |
//! | `withCurrentModule`        | [`with_current_module`]       |
//! | `withCurrentModule'`       | — (a `MonadTrans` lifting of the above) |
//!
//! `type ScopeM = TCM` itself has no counterpart here for the same reason.

use super::base::ScopeInfo;
use crate::abstract_syntax::name::ModuleName;
use crate::position::{Range, SetRange};

/// `getCurrentModule`.
///
/// The range is stripped: the current module's name is used as a key, and a
/// range on it would make it compare unequal to the same module named
/// elsewhere.
pub fn get_current_module(scope: &ScopeInfo) -> ModuleName {
    scope.current.clone().set_range(Range::None)
}

/// `setCurrentModule`.
///
/// Recomputes the inverse scope, as upstream does, since the renderings of an
/// abstract name depend on which module we are in.
pub fn set_current_module(scope: ScopeInfo, m: ModuleName) -> ScopeInfo {
    let mut scope = scope;
    scope.current = m;
    scope.recompute_inverse_scope()
}

/// `withCurrentModule`: run `action` with `new` as the current module, then
/// restore the old one.
pub fn with_current_module<A>(
    scope: ScopeInfo,
    new: ModuleName,
    action: impl FnOnce(ScopeInfo) -> (A, ScopeInfo),
) -> (A, ScopeInfo) {
    let old = get_current_module(&scope);
    let scope = set_current_module(scope, new);
    let (x, scope) = action(scope);
    (x, set_current_module(scope, old))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abstract_syntax::name::{Name, NameId};
    use crate::concrete::name::simple_name;
    use crate::fixity::Fixity_;
    use crate::position::{HasRange, Interval, Position, SrcFile};
    use crate::top_level_module_name::boot::ModuleNameHash;
    use agda_utils::intern;

    fn aname(s: &str) -> Name {
        Name::make(
            NameId(intern(s).index() as u64 + 1, ModuleNameHash::NONE),
            simple_name(s),
            Range::None,
            Fixity_::NONE,
            false,
        )
    }

    fn mname(ms: &[&str]) -> ModuleName {
        ModuleName::from_list(ms.iter().map(|m| aname(m)).collect())
    }

    fn with_range(m: ModuleName) -> ModuleName {
        m.set_range(Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(3, 1, 3), Position::new(4, 1, 4)),
        ))
    }

    #[test]
    fn the_current_module_is_reported_without_its_range() {
        let mut scope = ScopeInfo::empty();
        let m = with_range(mname(&["M"]));
        assert!(!m.range().is_none());
        scope.current = m;
        assert!(get_current_module(&scope).range().is_none());
    }

    #[test]
    fn with_current_module_restores_the_old_one() {
        let mut scope = ScopeInfo::empty();
        scope.modules = scope
            .modules
            .update(mname(&["M"]), super::super::base::Scope::empty());
        let old = get_current_module(&scope);
        let (seen, scope) = with_current_module(scope, mname(&["M"]), |s| {
            (get_current_module(&s), s)
        });
        assert_eq!(seen, mname(&["M"]));
        assert_eq!(get_current_module(&scope), old);
    }
}
