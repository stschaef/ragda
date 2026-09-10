//! Mirrors `Agda.Utils.Three`.
//!
//! Tools for 3-way partitioning: a 3-element enum tagging each list element,
//! and a stable partition into three groups by that tag.
//!
//! # Deviation from the Haskell original
//! - `Either3`/`partitionEithers3`/`mapEither3`/`mkEither3` are ported
//!   alongside `Three`/`partition3` since they are the same partitioning
//!   idea phrased over a sum type instead of an enum tag, and are equally
//!   short and non-GHC-specific.
//! - `mapEither3M`/`forEither3M` generalise over an arbitrary `Applicative
//!   m` (`traverse` then partition); Rust has no such abstraction to port
//!   generically, so they are dropped. A caller can `map`/`collect` its own
//!   `Result`/`Option` traversal into a `Vec<Either3<..>>` and then call
//!   [`partition_eithers3`].

/// `Agda.Utils.Three.Three`: an enum type with 3 elements.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Three {
    One,
    Two,
    Three,
}

/// `partition3`: partition a list into 3 groups, preserving relative order.
pub fn partition3<A>(f: impl Fn(&A) -> Three, xs: Vec<A>) -> (Vec<A>, Vec<A>, Vec<A>) {
    let mut ones = Vec::new();
    let mut twos = Vec::new();
    let mut threes = Vec::new();
    for x in xs {
        match f(&x) {
            Three::One => ones.push(x),
            Three::Two => twos.push(x),
            Three::Three => threes.push(x),
        }
    }
    (ones, twos, threes)
}

/// `Either3`: a disjoint sum of three.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Either3<A, B, C> {
    In1(A),
    In2(B),
    In3(C),
}

/// `partitionEithers3`, preserving relative order within each output list.
pub fn partition_eithers3<A, B, C>(xs: Vec<Either3<A, B, C>>) -> (Vec<A>, Vec<B>, Vec<C>) {
    let mut a_s = Vec::new();
    let mut b_s = Vec::new();
    let mut c_s = Vec::new();
    for x in xs {
        match x {
            Either3::In1(a) => a_s.push(a),
            Either3::In2(b) => b_s.push(b),
            Either3::In3(c) => c_s.push(c),
        }
    }
    (a_s, b_s, c_s)
}

/// `mapEither3`.
pub fn map_either3<A, B, C, D>(
    f: impl Fn(A) -> Either3<B, C, D>,
    xs: Vec<A>,
) -> (Vec<B>, Vec<C>, Vec<D>) {
    partition_eithers3(xs.into_iter().map(f).collect())
}

/// `mkEither3`: convert a `Three`-tagged value into an `Either3`.
pub fn mk_either3<A>(tag: Three, a: A) -> Either3<A, A, A> {
    match tag {
        Three::One => Either3::In1(a),
        Three::Two => Either3::In2(a),
        Three::Three => Either3::In3(a),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partition3_preserves_relative_order_within_each_group() {
        let f = |x: &i32| match x % 3 {
            0 => Three::One,
            1 => Three::Two,
            _ => Three::Three,
        };
        let (ones, twos, threes) = partition3(f, vec![0, 1, 2, 3, 4, 5, 6]);
        assert_eq!(ones, vec![0, 3, 6]);
        assert_eq!(twos, vec![1, 4]);
        assert_eq!(threes, vec![2, 5]);
    }

    #[test]
    fn partition3_of_empty_is_all_empty() {
        let (a, b, c) = partition3(|_: &i32| Three::One, vec![]);
        assert!(a.is_empty() && b.is_empty() && c.is_empty());
    }

    #[test]
    fn partition_eithers3_sorts_by_variant_preserving_order() {
        let xs = vec![
            Either3::In2("b1"),
            Either3::In1(1),
            Either3::In3(1.5),
            Either3::In1(2),
        ];
        let (a_s, b_s, c_s) = partition_eithers3(xs);
        assert_eq!(a_s, vec![1, 2]);
        assert_eq!(b_s, vec!["b1"]);
        assert_eq!(c_s, vec![1.5]);
    }

    #[test]
    fn map_either3_matches_map_then_partition() {
        let f = |x: i32| {
            if x < 0 {
                Either3::In1(x)
            } else if x == 0 {
                Either3::In2(())
            } else {
                Either3::In3(x as u32)
            }
        };
        let (neg, zero, pos) = map_either3(f, vec![-1, 0, 1, -2, 2, 0]);
        assert_eq!(neg, vec![-1, -2]);
        assert_eq!(zero, vec![(), ()]);
        assert_eq!(pos, vec![1, 2]);
    }

    #[test]
    fn mk_either3_tags_correctly() {
        assert!(matches!(mk_either3(Three::One, "x"), Either3::In1("x")));
        assert!(matches!(mk_either3(Three::Two, "x"), Either3::In2("x")));
        assert!(matches!(mk_either3(Three::Three, "x"), Either3::In3("x")));
    }
}
