//! Annotations and locks: Fitch-style dependent right adjoints.
//!
//! See "Modal Dependent Type Theory and Dependent Right Adjoints"
//! (arXiv:1804.05236).

use super::support::Null;
use crate::position::{HasRange, KillRange, Range};

/* -------------------------------------------------------------------------- */
/* Locks                                                                      */
/* -------------------------------------------------------------------------- */

/// How the user wrote the lock annotation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LockOrigin {
    /// The user wrote `@lock`.
    LockOLock,
    /// The user wrote `@tick`.
    LockOTick,
}

impl LockOrigin {
    pub const ALL: [LockOrigin; 2] = [LockOrigin::LockOLock, LockOrigin::LockOTick];
}

/// Is this argument a lock?
///
/// In the future there might be different kinds of them; for now we assume lock
/// weakening.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Lock {
    #[default]
    IsNotLock,
    IsLock(LockOrigin),
}

/// `defaultLock`.
pub fn default_lock() -> Lock {
    Lock::IsNotLock
}

impl Null for Lock {
    fn null(&self) -> bool {
        matches!(self, Lock::IsNotLock)
    }
}

impl std::fmt::Display for Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Lock::IsLock(LockOrigin::LockOLock) => "@lock",
            Lock::IsLock(LockOrigin::LockOTick) => "@tick",
            Lock::IsNotLock => "",
        })
    }
}

/// A lens to access the `Lock` attribute in data structures.
pub trait LensLock {
    fn get_lock(&self) -> Lock;

    fn map_lock(&mut self, f: impl FnOnce(Lock) -> Lock);

    fn set_lock(&mut self, l: Lock) {
        self.map_lock(|_| l);
    }
}

impl LensLock for Lock {
    fn get_lock(&self) -> Lock {
        *self
    }
    fn map_lock(&mut self, f: impl FnOnce(Lock) -> Lock) {
        *self = f(*self);
    }
}

/// `prettyLock`.
pub fn pretty_lock<A: LensLock>(a: &A, doc: &str) -> String {
    super::support::hsep2(&a.get_lock().to_string(), doc)
}

/* -------------------------------------------------------------------------- */
/* Annotations                                                                */
/* -------------------------------------------------------------------------- */

/// A tuple of annotations, which might not be fully orthogonal.
///
/// At the moment there is only one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Annotation {
    /// Fitch-style dependent right adjoints.
    pub lock: Lock,
}

/// `defaultAnnotation`.
pub fn default_annotation() -> Annotation {
    Annotation {
        lock: default_lock(),
    }
}

impl Null for Annotation {
    fn null(&self) -> bool {
        self.lock.null()
    }
}

impl HasRange for Annotation {
    fn range(&self) -> Range {
        Range::None
    }
}

impl KillRange for Annotation {
    fn kill_range(self) -> Self {
        self
    }
}

impl LensLock for Annotation {
    fn get_lock(&self) -> Lock {
        self.lock
    }
    fn map_lock(&mut self, f: impl FnOnce(Lock) -> Lock) {
        self.lock = f(self.lock);
    }
}

/// A lens to access the `Annotation` attribute in data structures.
pub trait LensAnnotation {
    fn get_annotation(&self) -> Annotation;

    fn set_annotation(&mut self, a: Annotation);

    fn map_annotation(&mut self, f: impl FnOnce(Annotation) -> Annotation) {
        let a = f(self.get_annotation());
        self.set_annotation(a);
    }
}

impl LensAnnotation for Annotation {
    fn get_annotation(&self) -> Annotation {
        *self
    }
    fn set_annotation(&mut self, a: Annotation) {
        *self = a;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_default_annotation_is_lock_free_and_null() {
        assert_eq!(default_annotation(), Annotation::empty());
        assert!(default_annotation().null());
        assert!(default_lock().null());
    }

    #[test]
    fn lens_lock_reaches_through_the_annotation() {
        let mut a = default_annotation();
        a.set_lock(Lock::IsLock(LockOrigin::LockOTick));
        assert_eq!(a.get_lock(), Lock::IsLock(LockOrigin::LockOTick));
        assert!(!a.null());
        assert_eq!(pretty_lock(&a, "x"), "@tick x");
        assert_eq!(pretty_lock(&default_annotation(), "x"), "x");
    }
}
