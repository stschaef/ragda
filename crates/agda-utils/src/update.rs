//! Mirrors `Agda.Utils.Update`.
//!
//! A "did anything change" (dirty-bit) tracker, used elsewhere in the type
//! checker to short-circuit re-normalisation of a term that a pass left
//! untouched.
//!
//! # Deviation from the Haskell original
//! Upstream builds this as a monad transformer stack: `ChangeT m` wraps
//! `WriterT Any m`, `Change = ChangeT Identity`, and `Updater a = a -> Change
//! a`, with `MonadChange` abstracting `tellDirty`/`listenDirty` over an
//! arbitrary base monad `m`. Rust has no generic monad transformer stack to
//! mirror that with, so the whole hierarchy collapses to one concrete type,
//! [`Dirty<T>`]: a value paired with a bit recording whether *this* value,
//! or anything that produced it, changed. [`Dirty::and_then`] sequences two
//! updates, OR-ing their dirty bits -- the same combination `WriterT Any`
//! performs via `Any`'s `Semigroup`/`Monoid` instance (`mappend = (||)`).
//!
//! - `ChangeT`/`UpdaterT`/`MonadChange`/`mapChangeT`/`IdentityT` (the
//!   transformer machinery and its instances for `Identity`/`IdentityT`) are
//!   not ported for the reason above; [`Dirty`] plays their role directly,
//!   with no base monad to parameterise over.
//! - `Updater1`/`Updater2` (type classes generalising "traverse a
//!   `Functor`/`Bifunctor`, preserving sharing" to an arbitrary container)
//!   are not ported as traits -- Rust has no higher-kinded polymorphism to
//!   express them generically. The two concrete instances upstream actually
//!   gives, `Updater1 Maybe` and `Updater1 []`, are ported directly as
//!   [`update_option`] and [`update_vec`]; a caller with its own container
//!   type follows the same shape at its own call site.
//! - The commented-out "mock updater" block at the end of the Haskell file
//!   is dead code upstream (inside a `{-- BEGIN MOCK ... END MOCK --}` block
//!   comment) and has no behaviour to port.

/// A value paired with whether it (or something feeding into it) changed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Dirty<T> {
    pub value: T,
    pub changed: bool,
}

impl<T> Dirty<T> {
    /// `dirty`: mark `value` as changed.
    pub fn dirty(value: T) -> Self {
        Dirty { value, changed: true }
    }

    /// The "nothing changed" counterpart to [`Dirty::dirty`]. Upstream has
    /// no separate name for this (a plain `return`/`pure` in the `Change`
    /// monad), but it is worth naming explicitly here since [`Dirty`] is a
    /// concrete struct, not a monad with a generic `return`.
    pub fn clean(value: T) -> Self {
        Dirty { value, changed: false }
    }

    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Dirty<U> {
        Dirty { value: f(self.value), changed: self.changed }
    }

    /// Sequence another update after this one; the result is dirty iff
    /// either step was -- the `WriterT Any` bind.
    pub fn and_then<U>(self, f: impl FnOnce(T) -> Dirty<U>) -> Dirty<U> {
        let next = f(self.value);
        Dirty { value: next.value, changed: self.changed || next.changed }
    }

    /// `ifDirty`.
    pub fn if_dirty<U>(self, on_dirty: impl FnOnce(T) -> U, on_clean: impl FnOnce(T) -> U) -> U {
        if self.changed { on_dirty(self.value) } else { on_clean(self.value) }
    }

    pub fn into_pair(self) -> (T, bool) {
        (self.value, self.changed)
    }
}

/// `sharing`: run an updater, but discard the update and return the
/// original value if nothing actually changed.
///
/// Upstream gets this for free from structural sharing: an update thunk
/// that turns out to be unnecessary is simply never forced, so the original
/// value's heap object is reused as-is. Rust has no such laziness, so this
/// clones the original eagerly to have it on hand in case `f` reports no
/// change; a caller on a hot path where that clone is itself expensive
/// should instead have `f` decide, from a borrow, whether to allocate at
/// all.
pub fn sharing<T: Clone>(value: T, f: impl FnOnce(T) -> Dirty<T>) -> Dirty<T> {
    let original = value.clone();
    let updated = f(value);
    if updated.changed { updated } else { Dirty::clean(original) }
}

/// `evalUpdater` (composed, as upstream defines it, from [`sharing`]): run
/// an updater and keep only the resulting value.
pub fn eval_updater<T: Clone>(value: T, f: impl FnOnce(T) -> Dirty<T>) -> T {
    sharing(value, f).value
}

/// `Updater1 Maybe`: run an updater under an `Option`, doing nothing on
/// `None`.
pub fn update_option<T>(opt: Option<T>, f: impl FnOnce(T) -> Dirty<T>) -> Dirty<Option<T>> {
    match opt {
        None => Dirty::clean(None),
        Some(x) => f(x).map(Some),
    }
}

/// `Updater1 []`: run an updater over every element of a `Vec`; the result
/// is dirty iff any element was.
pub fn update_vec<T>(xs: Vec<T>, mut f: impl FnMut(T) -> Dirty<T>) -> Dirty<Vec<T>> {
    let mut changed = false;
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let d = f(x);
        changed |= d.changed;
        out.push(d.value);
    }
    Dirty { value: out, changed }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dirty_and_clean_constructors_set_the_flag() {
        assert!(Dirty::dirty(1).changed);
        assert!(!Dirty::clean(1).changed);
    }

    #[test]
    fn and_then_ors_the_dirty_flags() {
        let clean_then_clean = Dirty::clean(1).and_then(|x| Dirty::clean(x + 1));
        assert_eq!(clean_then_clean.into_pair(), (2, false));

        let dirty_then_clean = Dirty::dirty(1).and_then(|x| Dirty::clean(x + 1));
        assert_eq!(dirty_then_clean.into_pair(), (2, true));

        let clean_then_dirty = Dirty::clean(1).and_then(|x| Dirty::dirty(x + 1));
        assert_eq!(clean_then_dirty.into_pair(), (2, true));
    }

    #[test]
    fn if_dirty_dispatches_on_the_flag() {
        assert_eq!(Dirty::dirty(1).if_dirty(|x| x + 100, |x| x), 101);
        assert_eq!(Dirty::clean(1).if_dirty(|x| x + 100, |x| x), 1);
    }

    #[test]
    fn sharing_returns_the_original_value_when_nothing_changed() {
        let original = vec![1, 2, 3];
        let result = sharing(original.clone(), |v| Dirty::clean(v)); // pretend-rebuild, but unchanged
        assert_eq!(result.value, original);
        assert!(!result.changed);
    }

    #[test]
    fn sharing_keeps_the_updated_value_when_something_changed() {
        let result = sharing(vec![1, 2, 3], |mut v| {
            v.push(4);
            Dirty::dirty(v)
        });
        assert_eq!(result.value, vec![1, 2, 3, 4]);
        assert!(result.changed);
    }

    #[test]
    fn eval_updater_keeps_only_the_value() {
        assert_eq!(eval_updater(1, |x| Dirty::dirty(x + 1)), 2);
    }

    #[test]
    fn update_option_is_a_no_op_on_none() {
        let r = update_option(None::<i32>, |x| Dirty::dirty(x + 1));
        assert_eq!(r.into_pair(), (None, false));
    }

    #[test]
    fn update_option_runs_the_updater_on_some() {
        let r = update_option(Some(1), |x| Dirty::dirty(x + 1));
        assert_eq!(r.into_pair(), (Some(2), true));
    }

    #[test]
    fn update_vec_is_dirty_iff_any_element_changed() {
        let all_clean = update_vec(vec![1, 2, 3], Dirty::clean);
        assert_eq!(all_clean.into_pair(), (vec![1, 2, 3], false));

        let mut i = 0;
        let one_dirty = update_vec(vec![1, 2, 3], |x| {
            i += 1;
            if i == 2 { Dirty::dirty(x * 10) } else { Dirty::clean(x) }
        });
        assert_eq!(one_dirty.into_pair(), (vec![1, 20, 3], true));
    }
}
