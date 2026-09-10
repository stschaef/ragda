//! Mirrors `Agda.Utils.Tuple`.
//!
//! Small combinators on pairs and triples that Haskell's tuples don't carry
//! named projections/uncurries for, plus a couple of `Applicative`-flavoured
//! helpers specialised to `Result`, since Rust has no generic `Monad` to
//! abstract `mapPairM`/`firstM`/`secondM` over.
//!
//! # Deviation from the Haskell original
//!
//! - `(//)` (strict pairing via `BangPatterns`) is dropped: Rust has no
//!   laziness to force in the first place, so every pair built here is
//!   already as strict as `(//)` would make it.
//! - `(***)`/`(&&&)`/`first`/`second` (the `Control.Arrow`/`Data.Bifunctor`
//!   combinators) are not ported: a plain closure building a tuple
//!   (`|x| (f(x), g(x))`, `|(a, b)| (f(a), b)`) is exactly as convenient in
//!   Rust and needs no named combinator.
//! - `mapPairM`/`firstM`/`secondM` generalise over an arbitrary `Applicative
//!   m`; Rust has no such abstraction to port faithfully, so only the
//!   `Result`-specialised forms Agda's own call sites actually need are
//!   given here ([`map_pair_result`], [`first_result`], [`second_result`]).
//! - The `Pair` type (a strict pair with a bespoke `Applicative` instance)
//!   is not ported: nothing needs a zippable two-element functor distinct
//!   from the plain tuple `(A, A)`, which already serves every use a reader
//!   would reach for it.

/// `fst3`.
pub fn fst3<A, B, C>((a, _, _): (A, B, C)) -> A {
    a
}

/// `snd3`.
pub fn snd3<A, B, C>((_, b, _): (A, B, C)) -> B {
    b
}

/// `thd3`.
pub fn thd3<A, B, C>((_, _, c): (A, B, C)) -> C {
    c
}

/// `uncurry3`.
pub fn uncurry3<A, B, C, D>(f: impl FnOnce(A, B, C) -> D, (a, b, c): (A, B, C)) -> D {
    f(a, b, c)
}

/// `uncurry4`.
pub fn uncurry4<A, B, C, D, E>(f: impl FnOnce(A, B, C, D) -> E, (a, b, c, d): (A, B, C, D)) -> E {
    f(a, b, c, d)
}

/// `Data.Tuple.swap`, re-exported by `Agda.Utils.Tuple`.
pub fn swap<A, B>((a, b): (A, B)) -> (B, A) {
    (b, a)
}

/// `sortPair`: order a pair so the smaller element comes first.
pub fn sort_pair<A: Ord>((x, y): (A, A)) -> (A, A) {
    if x <= y { (x, y) } else { (y, x) }
}

/// `mapPairM` specialised to `Result`: run both projections, short-circuiting
/// on the first error (`f`'s, if it fails).
pub fn map_pair_result<A, B, C, D, E>(
    f: impl FnOnce(A) -> Result<C, E>,
    g: impl FnOnce(B) -> Result<D, E>,
    (a, b): (A, B),
) -> Result<(C, D), E> {
    Ok((f(a)?, g(b)?))
}

/// `firstM` specialised to `Result`.
pub fn first_result<A, B, C, E>(
    f: impl FnOnce(A) -> Result<C, E>,
    (a, b): (A, B),
) -> Result<(C, B), E> {
    Ok((f(a)?, b))
}

/// `secondM` specialised to `Result`.
pub fn second_result<A, B, D, E>(
    g: impl FnOnce(B) -> Result<D, E>,
    (a, b): (A, B),
) -> Result<(A, D), E> {
    Ok((a, g(b)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projections_pick_the_right_slot() {
        let t = (1, "two", 3.0);
        assert_eq!(fst3(t), 1);
        assert_eq!(snd3(t), "two");
        assert_eq!(thd3(t), 3.0);
    }

    #[test]
    fn uncurry_applies_the_function_to_every_component() {
        assert_eq!(uncurry3(|a, b, c| a + b + c, (1, 2, 3)), 6);
        assert_eq!(uncurry4(|a, b, c, d| a + b + c + d, (1, 2, 3, 4)), 10);
    }

    #[test]
    fn swap_flips_the_pair() {
        assert_eq!(swap((1, "a")), ("a", 1));
    }

    #[test]
    fn sort_pair_orders_ascending_and_is_stable_on_ties() {
        assert_eq!(sort_pair((2, 1)), (1, 2));
        assert_eq!(sort_pair((1, 2)), (1, 2));
        assert_eq!(sort_pair((1, 1)), (1, 1));
    }

    #[test]
    fn map_pair_result_runs_both_and_short_circuits_on_the_first_failure() {
        let ok: Result<(i32, i32), &str> = map_pair_result(|a: i32| Ok(a + 1), |b: i32| Ok(b + 1), (1, 2));
        assert_eq!(ok, Ok((2, 3)));

        let err_first: Result<(i32, i32), &str> =
            map_pair_result(|_: i32| Err("bad first"), |b: i32| Ok(b + 1), (1, 2));
        assert_eq!(err_first, Err("bad first"));

        let err_second: Result<(i32, i32), &str> =
            map_pair_result(|a: i32| Ok(a + 1), |_: i32| Err("bad second"), (1, 2));
        assert_eq!(err_second, Err("bad second"));
    }

    #[test]
    fn first_and_second_result_leave_the_other_component_untouched() {
        let r: Result<(i32, &str), &str> = first_result(|a: i32| Ok(a + 1), (1, "kept"));
        assert_eq!(r, Ok((2, "kept")));

        let r: Result<(&str, i32), &str> = second_result(|b: i32| Ok(b + 1), ("kept", 1));
        assert_eq!(r, Ok(("kept", 2)));
    }
}
