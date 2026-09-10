//! Annotations: locks and rewrite arguments.
//!
//! Locks are Fitch-style dependent right adjoints; see "Modal Dependent Type
//! Theory and Dependent Right Adjoints" (arXiv:1804.05236).

use super::pretty::{text_non_empty, Doc, Pretty};
use super::support::Null;
use crate::position::{HasRange, KillRange, Range, SetRange};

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

impl Pretty for Lock {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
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
pub fn pretty_lock<A: LensLock>(a: &A, doc: Doc) -> Doc {
    a.get_lock().pretty().beside_sp(doc)
}

/* -------------------------------------------------------------------------- */
/* Rewrite arguments                                                          */
/* -------------------------------------------------------------------------- */

/// Was this argument marked `@rewrite`?
///
/// Equality and ordering look only at the flag, not at the range, exactly as
/// upstream.
#[derive(Clone, Debug, Default)]
pub enum RewriteAnn {
    #[default]
    IsNotRewrite,
    IsRewrite(Range),
}

/// `defaultRewrite`.
pub fn default_rewrite() -> RewriteAnn {
    RewriteAnn::IsNotRewrite
}

impl PartialEq for RewriteAnn {
    fn eq(&self, other: &Self) -> bool {
        is_rewrite(self) == is_rewrite(other)
    }
}
impl Eq for RewriteAnn {}

impl Ord for RewriteAnn {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        is_rewrite(self).cmp(&is_rewrite(other))
    }
}

impl PartialOrd for RewriteAnn {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for RewriteAnn {
    /// Consistent with `Eq`: only the flag is hashed.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&is_rewrite(self), state);
    }
}

impl Null for RewriteAnn {
    fn null(&self) -> bool {
        !is_rewrite(self)
    }
}

impl HasRange for RewriteAnn {
    fn range(&self) -> Range {
        match self {
            RewriteAnn::IsRewrite(r) => r.clone(),
            RewriteAnn::IsNotRewrite => Range::None,
        }
    }
}

impl SetRange for RewriteAnn {
    fn set_range(self, r: Range) -> Self {
        match self {
            RewriteAnn::IsRewrite(_) => RewriteAnn::IsRewrite(r),
            RewriteAnn::IsNotRewrite => RewriteAnn::IsNotRewrite,
        }
    }
}

impl KillRange for RewriteAnn {
    fn kill_range(self) -> Self {
        self.set_range(Range::None)
    }
}

impl Pretty for RewriteAnn {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for RewriteAnn {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            RewriteAnn::IsRewrite(_) => "@rewrite",
            RewriteAnn::IsNotRewrite => "",
        })
    }
}

/// A lens to access the `RewriteAnn` attribute in data structures.
pub trait LensRewriteAnn {
    fn get_rewrite_ann(&self) -> RewriteAnn;

    fn map_rewrite_ann(&mut self, f: impl FnOnce(RewriteAnn) -> RewriteAnn);

    fn set_rewrite_ann(&mut self, r: RewriteAnn) {
        self.map_rewrite_ann(|_| r);
    }
}

impl LensRewriteAnn for RewriteAnn {
    fn get_rewrite_ann(&self) -> RewriteAnn {
        self.clone()
    }
    fn map_rewrite_ann(&mut self, f: impl FnOnce(RewriteAnn) -> RewriteAnn) {
        *self = f(self.clone());
    }
}

/// `isRewrite`.
pub fn is_rewrite<A: LensRewriteAnn>(a: &A) -> bool {
    matches!(a.get_rewrite_ann(), RewriteAnn::IsRewrite(_))
}

/// Drop a `@rewrite` annotation, warning about it first.
///
/// # Deviation from the Haskell original
///
/// Upstream this is monadic (`ignoreRew :: Monad m => ...`).  Here the warning
/// action is a plain closure, which covers every use: the monad is only ever
/// used to emit a warning.
pub fn ignore_rew<A: LensRewriteAnn>(warn: impl FnOnce(RewriteAnn), info: &mut A) {
    if is_rewrite(info) {
        warn(info.get_rewrite_ann());
        info.set_rewrite_ann(RewriteAnn::IsNotRewrite);
    }
}

/// `prettyRewriteAnn`.
pub fn pretty_rewrite_ann<A: LensRewriteAnn>(a: &A, doc: Doc) -> Doc {
    a.get_rewrite_ann().pretty().beside_sp(doc)
}

/* -------------------------------------------------------------------------- */
/* Annotations                                                                */
/* -------------------------------------------------------------------------- */

/// A tuple of annotations, which might not be fully orthogonal.
///
/// At the moment there is only one.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Annotation {
    /// Fitch-style dependent right adjoints.
    pub lock: Lock,
    /// Was the argument marked `@rewrite`?
    pub rewrite: RewriteAnn,
}

/// `defaultAnnotation`.
pub fn default_annotation() -> Annotation {
    Annotation {
        lock: default_lock(),
        rewrite: default_rewrite(),
    }
}

impl Null for Annotation {
    fn null(&self) -> bool {
        self.lock.null() && self.rewrite.null()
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

impl LensRewriteAnn for Annotation {
    fn get_rewrite_ann(&self) -> RewriteAnn {
        self.rewrite.clone()
    }
    fn map_rewrite_ann(&mut self, f: impl FnOnce(RewriteAnn) -> RewriteAnn) {
        self.rewrite = f(self.rewrite.clone());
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
        self.clone()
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
    fn rewrite_annotations_compare_by_flag_only() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(9, 1, 9)),
        );
        let a = RewriteAnn::IsRewrite(r.clone());
        let b = RewriteAnn::IsRewrite(Range::None);
        assert_eq!(a, b);
        assert_ne!(a, RewriteAnn::IsNotRewrite);
        assert!(is_rewrite(&a));
        assert!(RewriteAnn::IsNotRewrite.null());
        assert_eq!(a.range(), r);
        assert!(a.clone().kill_range().range().is_none());
        use crate::common::pretty::{render, text};
        let p = |r: &RewriteAnn| render(&pretty_rewrite_ann(r, text("x")));
        assert_eq!(p(&a), "@rewrite x");
        assert_eq!(p(&RewriteAnn::IsNotRewrite), "x");
    }

    #[test]
    fn ignore_rew_warns_once_and_clears_the_flag() {
        let mut seen = 0;
        let mut ann = RewriteAnn::IsRewrite(Range::None);
        ignore_rew(|_| seen += 1, &mut ann);
        assert_eq!(seen, 1);
        assert!(!is_rewrite(&ann));
        ignore_rew(|_| seen += 1, &mut ann);
        assert_eq!(seen, 1);
    }

    #[test]
    fn lens_lock_reaches_through_the_annotation() {
        let mut a = default_annotation();
        a.set_lock(Lock::IsLock(LockOrigin::LockOTick));
        assert_eq!(a.get_lock(), Lock::IsLock(LockOrigin::LockOTick));
        assert!(!a.null());
        use crate::common::pretty::{render, text};
        let p = |ann: &Annotation| render(&pretty_lock(ann, text("x")));
        assert_eq!(p(&a), "@tick x");
        assert_eq!(p(&default_annotation()), "x");
    }
}
