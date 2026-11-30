//! Mirrors `Agda.Termination.Order`.
//!
//! An abstract domain of *relative sizes*: the difference between the size of
//! a formal parameter of the caller and the size of the corresponding
//! argument in a recursive call.
//!
//! In the paper this is based on ("A Predicative Analysis of Structural
//! Recursion", Abel and Altenkirch) there is an order `Unknown <= Le <= Lt`.
//! Here that is generalised to `Unknown <= Decr k`, with `Decr 1` for `Lt` and
//! `Decr 0` for `Le`.  A *negative* decrease is an increase, which lets the
//! checker record "grew by 1" and have it cancelled by a later "shrank by 2".
//! [`super::cut_off::CutOff`] bounds how far it can count, which is what keeps
//! the domain finite and hence the completion in [`super::call_graph`]
//! terminating.
//!
//! # Deviation from the Haskell original
//!
//! * **`?cutoff` becomes an explicit argument.**  Upstream uses an implicit
//!   parameter; every function here that needs it takes a [`CutOff`] first.
//!   This is also why the semiring stays a value rather than a trait — see
//!   [`super::semiring`]'s deviation note.
//!
//! * **`(.*.)` is [`times`] and `maxO`/`minO` are [`max_o`]/[`min_o`]**;
//!   Rust has no user-defined operators, and `std::ops::Mul` cannot take the
//!   cut-off.
//!
//! * **`Order::Mat` is kept but is dead.**  Upstream marks it "currently
//!   UNUSED" and makes `PartialOrd`/`NotWorse` `__IMPOSSIBLE__` on it;
//!   nothing in `TermCheck` constructs one.  It is retained so that the two
//!   trees diff, and so that [`order_mat`]'s smart-constructor behaviour is
//!   available if matrix-shaped orders are ever revived.  The functions that
//!   recurse through it ([`times`], [`collapse`], [`max_o`], [`min_o`]) are
//!   the only recursion in this module, and their depth is the nesting depth
//!   of `Mat`, which is zero in practice — not a normal form, so no explicit
//!   stack is warranted.

use std::fmt;

use agda_utils::partial_ord::{
    Comparable, PartialOrdering, comparable_ord, or_po, POAny, POEQ, POGT, POLT,
};

use super::cut_off::CutOff;
use super::semiring::{HasZero, Semiring};
use super::sparse_matrix::{self, Matrix};

/// `Agda.Termination.Order.Order`.
///
/// The derived `Ord` matches upstream's (`Decr < Unknown < Mat`, and within
/// `Decr`, unusable before usable and then by size); [`super::sparse_matrix`]
/// does not depend on it, but `CMSet` deduplication and test oracles do.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Order {
    /// `Decr usable k`: decrease of the callee argument w.r.t. the caller
    /// parameter.
    ///
    /// `usable` says whether the decrease, if any, may be used: a chain needs
    /// at least one usable decrease.  Unusable decreases came from `SIZELT`
    /// constraints outside an inductive pattern match; upstream note
    /// (Andreas, 2017-07-26) records that feature #2331 turned out to be
    /// unsound, so the infrastructure remains but `TermCheck` generates no
    /// unusable decreases.
    Decr(bool, i32),
    /// No relation, infinite increase, or increase beyond termination depth.
    Unknown,
    /// Matrix-shaped order.  Dead; see the module deviation note.
    Mat(Matrix<Order>),
}

impl HasZero for Order {
    fn zero_element() -> Self {
        Order::Unknown
    }
}

/// `le`: `Decr False 0`.  Exported for backwards compatibility and external
/// use, as upstream.
pub fn le() -> Order {
    Order::Decr(false, 0)
}

/// `lt`: usable decrease, `Decr True 1`.
pub fn lt() -> Order {
    Order::Decr(true, 1)
}

/// `unknown`.
pub fn unknown() -> Order {
    Order::Unknown
}

/// Information order: `Unknown` is least information.  The more we decrease,
/// the more information we have.
///
/// When two call matrices are comparable we keep the *lesser* one: call-graph
/// completion works towards losing the good calls, tending towards `Unknown`.
/// That is the conservative direction, and it is why [`agda_utils::Favorites`]
/// (which keeps the `POLT` side) is the right container for a `CMSet`.
impl Comparable for Order {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        fn comparable_bool(u: bool, v: bool) -> PartialOrdering {
            match (u, v) {
                (false, true) => POLT,
                (true, false) => POGT,
                _ => POEQ,
            }
        }
        match (self, other) {
            (Order::Unknown, Order::Unknown) => POEQ,
            (Order::Unknown, _) => POLT,
            (_, Order::Unknown) => POGT,
            (Order::Decr(u, k), Order::Decr(v, l)) => {
                or_po(comparable_bool(*u, *v), comparable_ord(k, l))
            }
            // Matrix-shaped orders are no longer supported: `__IMPOSSIBLE__`
            // upstream.  Returning `POAny` (no information) rather than
            // panicking keeps the checker sound — incomparable can only cost
            // us precision, never let a non-terminating program through.
            (Order::Mat(_), _) | (_, Order::Mat(_)) => POAny,
        }
    }
}

/// A partial order aimed at deciding whether a call graph gets *worse* during
/// completion: `Agda.Termination.Order.NotWorse`.
pub trait NotWorse {
    /// `notWorse`.
    fn not_worse(&self, other: &Self) -> bool;
}

/// "It does not get worse than ``increase''.  If we are still decreasing, it
/// can get worse: less decreasing."
impl NotWorse for Order {
    fn not_worse(&self, other: &Self) -> bool {
        match (self, other) {
            // We are unboundedly increasing: nothing is worse than that.
            (_, Order::Unknown) => true,
            // We are increasing.
            (Order::Unknown, Order::Decr(_, k)) => *k < 0,
            (Order::Decr(u, l), Order::Decr(v, k)) => {
                // Increasing, or decreasing but not less, and not less usable.
                *k < 0 || (*l >= *k && (*u || !*v))
            }
            // Matrix-shaped orders are no longer supported (`__IMPOSSIBLE__`).
            // `false` is the sound answer: "it got worse" only ever makes the
            // completion do more work / reject more programs.
            (Order::Mat(_), _) | (_, Order::Mat(_)) => false,
        }
    }
}

/// "We assume the matrices have the same dimension."
impl<O: HasZero + NotWorse> NotWorse for Matrix<O> {
    fn not_worse(&self, other: &Self) -> bool {
        if self.size() != other.size() {
            // `__IMPOSSIBLE__` upstream.  `false` is the conservative answer.
            return false;
        }
        // If an element is only in `self` it is `Unknown` in `other`, so it
        // got better at best — in any case not worse.  `true` is the unit of
        // the `and` fold and so counts as the zero of the result matrix.
        let z = sparse_matrix::zip_matrices(
            |_: &O| true,
            |o: &O| O::zero_element().not_worse(o),
            |a: &O, b: &O| a.not_worse(b),
            |c: &bool| *c,
            self,
            other,
        );
        // Every surviving entry is `false`.
        z.un_m().is_empty()
    }
}

/// `increase`: raw increase, which does not cut off.
pub fn increase(i: i32, o: &Order) -> Order {
    match o {
        Order::Unknown => Order::Unknown,
        // Upstream TODO: should `u` be set to `False` if `k - i < 0`?
        Order::Decr(u, k) => Order::Decr(*u, k - i),
        Order::Mat(m) => Order::Mat(m.map_non_zeros(|_, _, o| increase(i, o))),
    }
}

/// `decrease`: raw decrease, which does not cut off.
pub fn decrease(i: i32, o: &Order) -> Order {
    increase(-i, o)
}

/// `setUsability`.
pub fn set_usability(u: bool, o: &Order) -> Order {
    match o {
        Order::Decr(_, k) => Order::Decr(u, *k),
        _ => o.clone(),
    }
}

/// `makeIncreaseInfinite`: turn any increase into infinite increase
/// (`Unknown`).
pub fn make_increase_infinite(o: &Order) -> Order {
    match o {
        Order::Decr(_, k) if *k < 0 => Order::Unknown,
        _ => o.clone(),
    }
}

/// `decr`: smart constructor for `Decr k` that cuts off too-big values.
///
/// The result always satisfies `-c <= k <= c + 1` for `CutOff c`.  This is
/// the *only* place `Order::Decr` should be built from an unbounded integer;
/// see [`is_order`].
pub fn decr(cutoff: CutOff, u: bool, k: i32) -> Order {
    match cutoff.depth() {
        Some(c) if k < -c => Order::Unknown,
        Some(c) if k > c => Order::Decr(u, c + 1),
        _ => Order::Decr(u, k),
    }
}

/// `withinCutOff`.
pub fn within_cut_off(cutoff: CutOff, k: i32) -> bool {
    match cutoff.depth() {
        None => true,
        Some(c) => k >= -c && k <= c + 1,
    }
}

/// `isOrder`: is this a legal order at the given cut-off?
pub fn is_order(cutoff: CutOff, o: &Order) -> bool {
    match o {
        Order::Decr(_, k) => within_cut_off(cutoff, *k),
        Order::Unknown => true,
        // Upstream TODO: extend to matrices.
        Order::Mat(_) => false,
    }
}

/// `orderMat`: smart constructor for matrix-shaped orders, avoiding empty and
/// singleton matrices.
pub fn order_mat(m: Matrix<Order>) -> Order {
    if m.is_empty() {
        le() // 0×0 matrix is the neutral element
    } else if let Some(o) = m.is_singleton() {
        o // 1×1 matrix
    } else {
        Order::Mat(m)
    }
}

/// `nonIncreasing`.
pub fn non_increasing(o: &Order) -> bool {
    matches!(o, Order::Decr(_, k) if *k >= 0)
}

/// `decreasing`: decreasing *and* usable.
pub fn decreasing(o: &Order) -> bool {
    matches!(o, Order::Decr(u, k) if *u && *k > 0)
}

/// `isDecr`.  A matrix-shaped order is decreasing if any diagonal element is.
pub fn is_decr(o: &Order) -> bool {
    match o {
        Order::Mat(m) => m.diagonal().iter().any(is_decr),
        _ => decreasing(o),
    }
}

/// `(.*.)`: multiplication of orders, i.e. sequential composition.
pub fn times(cutoff: CutOff, o1: &Order, o2: &Order) -> Order {
    match (o1, o2) {
        (Order::Unknown, _) => Order::Unknown,
        (_, Order::Unknown) => Order::Unknown,
        // If one is usable, so is the composition.
        (Order::Decr(u, k), Order::Decr(v, l)) => decr(cutoff, *u || *v, k + l),
        (Order::Decr(_, 0), Order::Mat(m)) => Order::Mat(m.clone()),
        (Order::Decr(..), Order::Mat(m)) => times(cutoff, o1, &collapse(cutoff, m)),
        (Order::Mat(m1), Order::Mat(m2)) => {
            if ok_m(m1, m2) {
                Order::Mat(sparse_matrix::mul(&order_semiring(cutoff), m1, m2))
            } else {
                times(cutoff, &collapse(cutoff, m1), &collapse(cutoff, m2))
            }
        }
        (Order::Mat(m), Order::Decr(_, 0)) => Order::Mat(m.clone()),
        (Order::Mat(m), Order::Decr(..)) => times(cutoff, &collapse(cutoff, m), o2),
    }
}

/// `collapse`: collapse a matrix that codes a permutation into a single order.
///
/// Each row is assumed to have at most one column that is not `Unknown`.  We
/// take the best value of each column and multiply them: if one column is all
/// `Unknown` — no argument relates to that parameter — the collapsed value is
/// `Unknown` too.  This is what makes order multiplication associative.
pub fn collapse(cutoff: CutOff, m: &Matrix<Order>) -> Order {
    let columns = m.transpose().to_lists();
    // `__IMPOSSIBLE__` upstream: cannot happen if order matrices are built by
    // `order_mat`, which rejects empty matrices.  `Unknown` is the sound
    // fallback (least information).
    if columns.is_empty() || columns.iter().any(|c| c.is_empty()) {
        return Order::Unknown;
    }
    let mut result: Option<Order> = None;
    for column in columns {
        let mut best = column[0].clone();
        for o in &column[1..] {
            best = max_o(cutoff, &best, o);
        }
        result = Some(match result {
            None => best,
            Some(acc) => times(cutoff, &acc, &best),
        });
    }
    result.expect("columns is non-empty")
}

/// `collapseO`.
pub fn collapse_o(cutoff: CutOff, o: &Order) -> Order {
    match o {
        Order::Mat(m) => collapse(cutoff, m),
        _ => o.clone(),
    }
}

/// `okM`: can these two matrices be multiplied together?
pub fn ok_m(m1: &Matrix<Order>, m2: &Matrix<Order>) -> bool {
    m2.size().rows == m1.size().cols
}

/// `supremum`: the supremum of a possibly empty list of orders.  More
/// information (more decrease) is bigger, so `Unknown` is the smallest.
pub fn supremum<'a>(cutoff: CutOff, os: impl DoubleEndedIterator<Item = &'a Order>) -> Order {
    // `foldr maxO Unknown`; `max_o` is commutative, but fold from the right
    // anyway so that ties break exactly as upstream.
    let mut acc = Order::Unknown;
    for o in os.rev() {
        acc = max_o(cutoff, o, &acc);
    }
    acc
}

/// `infimum`: the infimum of a *non-empty* list of orders.  Gets the worst
/// information; `Unknown` is the least element and thus dominant.
///
/// Upstream's `infimum []` is `__IMPOSSIBLE__`; here the empty case is
/// `None`, which callers must handle.
pub fn infimum<'a>(cutoff: CutOff, os: impl Iterator<Item = &'a Order>) -> Option<Order> {
    let mut it = os;
    let mut acc = it.next()?.clone();
    for o in it {
        acc = min_o(cutoff, &acc, o);
    }
    Some(acc)
}

/// `maxO`: `(Order, maxO, (.*.))` forms a semiring with `Unknown` as zero and
/// `Le` as one.
pub fn max_o(cutoff: CutOff, o1: &Order, o2: &Order) -> Order {
    match (o1, o2) {
        // Strictly speaking the maximum does not exist — which is better, an
        // unusable decrease by 2 or a usable decrease by 1?  We give usable
        // information priority when it is a decrease.
        (Order::Decr(false, _), Order::Decr(true, l)) if *l > 0 => o2.clone(),
        (Order::Decr(true, k), Order::Decr(false, _)) if *k > 0 => o1.clone(),
        (Order::Decr(_, k), Order::Decr(_, l)) => {
            if l > k {
                o2.clone()
            } else {
                o1.clone()
            }
        }
        (Order::Unknown, _) => o2.clone(),
        (_, Order::Unknown) => o1.clone(),
        (Order::Mat(m1), Order::Mat(m2)) => {
            Order::Mat(sparse_matrix::add(|a, b| max_o(cutoff, a, b), m1, m2))
        }
        (Order::Mat(m), _) => max_o(cutoff, &collapse(cutoff, m), o2),
        (_, Order::Mat(m)) => max_o(cutoff, o1, &collapse(cutoff, m)),
    }
}

/// `minO`: pick the worst information.
pub fn min_o(cutoff: CutOff, o1: &Order, o2: &Order) -> Order {
    match (o1, o2) {
        (Order::Unknown, _) | (_, Order::Unknown) => Order::Unknown,
        // Different usability: pick the unusable one if it is not a decrease,
        // or decreases no more than the usable one.
        (Order::Decr(false, k), Order::Decr(true, l)) => {
            if *k <= 0 || k <= l {
                o1.clone()
            } else {
                o2.clone()
            }
        }
        (Order::Decr(true, k), Order::Decr(false, l)) => {
            if *l <= 0 || l <= k {
                o2.clone()
            } else {
                o1.clone()
            }
        }
        // Same usability.
        (Order::Decr(u, k), Order::Decr(_, l)) => Order::Decr(*u, *k.min(l)),
        (Order::Mat(m1), Order::Mat(m2)) => {
            if m1.size() == m2.size() {
                Order::Mat(sparse_matrix::intersect_with(|a, b| min_o(cutoff, a, b), m1, m2))
            } else {
                min_o(cutoff, &collapse(cutoff, m1), &collapse(cutoff, m2))
            }
        }
        (Order::Mat(m1), _) => min_o(cutoff, &collapse(cutoff, m1), o2),
        (_, Order::Mat(m2)) => min_o(cutoff, o1, &collapse(cutoff, m2)),
    }
}

/// `orderSemiring`: `add = maxO`, `mul = (.*.)`, `zero = Unknown`.
///
/// A value rather than a trait impl because it depends on `cutoff`; see
/// [`super::semiring`]'s deviation note.
pub fn order_semiring(cutoff: CutOff) -> Semiring<'static, Order> {
    Semiring::new(
        move |a: &Order, b: &Order| max_o(cutoff, a, b),
        move |a: &Order, b: &Order| times(cutoff, a, b),
        Order::Unknown,
    )
}

impl fmt::Display for Order {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Order::Decr(_, 0) => write!(f, "="),
            Order::Decr(u, k) => {
                if *u {
                    write!(f, "{}", -k)
                } else {
                    write!(f, "({})", -k)
                }
            }
            Order::Unknown => write!(f, "?"),
            Order::Mat(m) => write!(f, "Mat {m}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::semiring::semiring_invariant;
    use crate::termination::sparse_matrix::Size;
    use crate::termination::tests_support::Rng;

    /// The upstream `Arbitrary Order` instance: 30% `Unknown`, 70%
    /// `Decr True k` for `k` in `{0, 1}`.
    fn arb_order(rng: &mut Rng) -> Order {
        if rng.u32_below(10) < 3 {
            Order::Unknown
        } else {
            Order::Decr(true, rng.u32_below(2) as i32)
        }
    }

    /// A wider generator than upstream's, for the laws that should hold at
    /// every usability and depth.
    fn arb_order_wide(rng: &mut Rng) -> Order {
        if rng.u32_below(10) < 3 {
            Order::Unknown
        } else {
            Order::Decr(rng.u32_below(2) == 1, rng.i64_in(-4, 4) as i32)
        }
    }

    /// `prop_decr`: `decr` always produces a legal order.
    #[test]
    fn decr_always_produces_a_legal_order() {
        let mut rng = Rng::new(21);
        for cutoff in [CutOff::DontCutOff, CutOff::CutOff(0), CutOff::CutOff(2), CutOff::CutOff(7)]
        {
            for _ in 0..2000 {
                let k = rng.i64_in(-1000, 1000) as i32;
                let u = rng.u32_below(2) == 1;
                assert!(is_order(cutoff, &decr(cutoff, u, k)), "cutoff {cutoff}, k {k}");
            }
        }
    }

    /// `prop_orderSemiring`, at `DontCutOff` exactly as upstream ("don't cut
    /// off in tests!").
    #[test]
    fn the_order_semiring_satisfies_the_semiring_laws() {
        let cutoff = CutOff::DontCutOff;
        let s = order_semiring(cutoff);
        let mut rng = Rng::new(22);
        for _ in 0..5000 {
            let (x, y, z) = (arb_order(&mut rng), arb_order(&mut rng), arb_order(&mut rng));
            assert!(semiring_invariant(&s, &x, &y, &z), "failed at {x} {y} {z}");
        }
    }

    /// The same laws at a finite cut-off.  Upstream deliberately does *not*
    /// test this, and it turns out associativity of `(.*.)` genuinely fails
    /// when cutting off: `(2 * 2) * (-3)` clamps to `3` first and then gives
    /// `0`, while `2 * (2 * (-3))` gives `1`.  The cut-off is a deliberate
    /// loss of precision, which is sound (it only ever loses decrease) but is
    /// not a semiring.  Recorded here so nobody "fixes" it later.
    #[test]
    fn cutting_off_breaks_associativity_of_order_multiplication() {
        use agda_utils::partial_ord::POLE;
        let cutoff = CutOff::CutOff(2);
        let (x, y, z) = (Order::Decr(true, 2), Order::Decr(true, 2), Order::Decr(true, -3));
        let left = times(cutoff, &times(cutoff, &x, &y), &z);
        let right = times(cutoff, &x, &times(cutoff, &y, &z));
        assert_eq!(left, Order::Decr(true, 0));
        assert_eq!(right, Order::Decr(true, 1));
        assert_ne!(left, right);
        // ... and the clamped result is always the *less* informative one, so
        // the loss is in the safe direction.
        assert_eq!(left.comparable(&right), POLE);
    }

    /// Multiplication respects the information order: making either factor
    /// less informative cannot make the product more informative.  This is
    /// the monotonicity that the completion argument in `CallGraph` relies on.
    ///
    /// Holds on the whole domain, including unusable decreases: `u || u'` is
    /// monotone in the usability component and `k + l` (then clamped by
    /// [`decr`], which is monotone) is monotone in the size component.
    #[test]
    fn multiplication_is_monotone_in_the_information_order() {
        use agda_utils::partial_ord::{POLE, leq_po};
        let mut rng = Rng::new(23);
        for cutoff in [CutOff::DontCutOff, CutOff::CutOff(2)] {
            for _ in 0..20000 {
                let (a, b, c) =
                    (arb_order_wide(&mut rng), arb_order_wide(&mut rng), arb_order_wide(&mut rng));
                // If a <= b (a is less informative), then a*c <= b*c.
                if leq_po(a.comparable(&b), POLE) {
                    let (ac, bc) = (times(cutoff, &a, &c), times(cutoff, &b, &c));
                    assert!(leq_po(ac.comparable(&bc), POLE), "{a} {b} {c}: {ac} vs {bc}");
                    let (ca, cb) = (times(cutoff, &c, &a), times(cutoff, &c, &b));
                    assert!(leq_po(ca.comparable(&cb), POLE), "{a} {b} {c}: {ca} vs {cb}");
                }
            }
        }
    }

    /// Composing with a usable order makes the result usable (`u || u'`).
    /// Pinned because it is the arithmetic behind `Order::Decr`'s note that
    /// feature #2331 (unusable decreases from `SIZELT` constraints) turned
    /// out to be unsound; `TermCheck` consequently generates none.
    #[test]
    fn usability_propagates_through_composition() {
        let cutoff = CutOff::DontCutOff;
        let unusable = Order::Decr(false, 0);
        let usable = Order::Decr(true, 0);
        assert_eq!(times(cutoff, &unusable, &unusable), Order::Decr(false, 0));
        assert_eq!(times(cutoff, &unusable, &usable), Order::Decr(true, 0));
        assert_eq!(times(cutoff, &usable, &unusable), Order::Decr(true, 0));
    }

    /// `maxO` is the join and `minO` the meet of the information order — on
    /// the *usable* fragment, which is the whole of the domain `TermCheck`
    /// generates.  See
    /// `max_o_is_not_a_join_when_usability_differs_without_decrease`.
    #[test]
    fn max_o_and_min_o_are_the_join_and_meet() {
        use agda_utils::partial_ord::{POLE, leq_po};
        let cutoff = CutOff::DontCutOff;
        let mut rng = Rng::new(24);
        let usable = |rng: &mut Rng| match arb_order_wide(rng) {
            Order::Decr(_, k) => Order::Decr(true, k),
            o => o,
        };
        for _ in 0..20000 {
            let (a, b) = (usable(&mut rng), usable(&mut rng));
            let j = max_o(cutoff, &a, &b);
            let m = min_o(cutoff, &a, &b);
            assert!(leq_po(a.comparable(&j), POLE), "join above a: {a} {b} -> {j}");
            assert!(leq_po(b.comparable(&j), POLE), "join above b: {a} {b} -> {j}");
            assert!(leq_po(m.comparable(&a), POLE), "meet below a: {a} {b} -> {m}");
            assert!(leq_po(m.comparable(&b), POLE), "meet below b: {a} {b} -> {m}");
        }
    }

    /// `maxO` is not a true join once unusable orders are in play.  Upstream
    /// says so at the definition — "strictly speaking the maximum does not
    /// exist ... We give the usable information priority *if it is a
    /// decrease*" — and this is the case the caveat excludes: two *increases*
    /// of the same magnitude, differing only in usability.  The max picks the
    /// unusable one, which is strictly below the usable one in the
    /// information order.
    ///
    /// Sound (less information can only reject more programs), and
    /// unreachable while `TermCheck` generates no unusable decreases, but it
    /// means `orderSemiring`'s `add` is not a lattice join in general.
    #[test]
    fn max_o_is_not_a_join_when_usability_differs_without_decrease() {
        use agda_utils::partial_ord::{POGE, POLE, leq_po};
        let cutoff = CutOff::DontCutOff;
        let a = Order::Decr(false, -3); // unusable increase by 3
        let b = Order::Decr(true, -3); // usable increase by 3
        let j = max_o(cutoff, &a, &b);
        assert_eq!(j, a);
        assert_eq!(b.comparable(&j), POGE);
        assert!(!leq_po(b.comparable(&j), POLE), "the 'join' is below b");
    }

    /// `comparable` is reflexive and antisymmetric on `Order`.
    #[test]
    fn the_information_order_is_a_partial_order() {
        use agda_utils::partial_ord::opp_po;
        let mut rng = Rng::new(25);
        for _ in 0..20000 {
            let (a, b) = (arb_order_wide(&mut rng), arb_order_wide(&mut rng));
            assert_eq!(a.comparable(&a), POEQ);
            assert_eq!(a.comparable(&b), opp_po(b.comparable(&a)), "{a} vs {b}");
        }
    }

    /// `notWorse` is reflexive, and `Unknown` is worse than every decrease.
    #[test]
    fn not_worse_is_reflexive_and_unknown_is_the_worst_decrease() {
        let mut rng = Rng::new(26);
        for _ in 0..20000 {
            let a = arb_order_wide(&mut rng);
            assert!(a.not_worse(&a), "{a}");
            // Nothing is worse than unbounded increase.
            assert!(a.not_worse(&Order::Unknown));
        }
        // Going from a decrease to `Unknown` *is* getting worse ...
        assert!(!Order::Unknown.not_worse(&lt()));
        assert!(!Order::Unknown.not_worse(&le()));
        // ... unless we were increasing anyway.
        assert!(Order::Unknown.not_worse(&Order::Decr(true, -1)));
    }

    #[test]
    fn order_mat_avoids_empty_and_singleton_matrices() {
        assert_eq!(order_mat(Matrix::from_lists(Size::new(0, 0), vec![])), le());
        assert_eq!(order_mat(Matrix::from_lists(Size::new(1, 1), vec![vec![lt()]])), lt());
        let m = Matrix::from_lists(
            Size::new(2, 2),
            vec![vec![lt(), unknown()], vec![unknown(), le()]],
        );
        assert!(matches!(order_mat(m), Order::Mat(_)));
    }

    #[test]
    fn decr_clamps_in_both_directions() {
        let c = CutOff::CutOff(2);
        assert_eq!(decr(c, true, -3), Order::Unknown);
        assert_eq!(decr(c, true, -2), Order::Decr(true, -2));
        assert_eq!(decr(c, true, 3), Order::Decr(true, 3));
        assert_eq!(decr(c, true, 99), Order::Decr(true, 3));
        assert_eq!(decr(CutOff::DontCutOff, true, 99), Order::Decr(true, 99));
    }

    #[test]
    fn display_matches_upstreams_pretty_printer() {
        assert_eq!(le().to_string(), "=");
        assert_eq!(lt().to_string(), "-1");
        assert_eq!(Order::Decr(false, 1).to_string(), "(-1)");
        assert_eq!(Order::Decr(true, -2).to_string(), "2");
        assert_eq!(unknown().to_string(), "?");
    }

    #[test]
    fn increase_and_decrease_are_inverse_and_do_not_cut_off() {
        let o = Order::Decr(true, 1);
        assert_eq!(increase(5, &o), Order::Decr(true, -4));
        assert_eq!(decrease(5, &o), Order::Decr(true, 6));
        assert_eq!(increase(3, &decrease(3, &o)), o);
        assert_eq!(increase(3, &Order::Unknown), Order::Unknown);
    }

    #[test]
    fn make_increase_infinite_only_touches_increases() {
        assert_eq!(make_increase_infinite(&Order::Decr(true, -1)), Order::Unknown);
        assert_eq!(make_increase_infinite(&Order::Decr(true, 0)), Order::Decr(true, 0));
        assert_eq!(make_increase_infinite(&Order::Unknown), Order::Unknown);
    }

    #[test]
    fn supremum_of_nothing_is_unknown_and_infimum_of_nothing_is_none() {
        let cutoff = CutOff::DontCutOff;
        assert_eq!(supremum(cutoff, [].iter()), Order::Unknown);
        assert_eq!(infimum(cutoff, [].iter()), None);
        let os = [le(), lt(), Order::Unknown];
        assert_eq!(supremum(cutoff, os.iter()), lt());
        assert_eq!(infimum(cutoff, os.iter()), Some(Order::Unknown));
    }

    #[test]
    fn is_decr_needs_usability_and_strict_decrease() {
        assert!(is_decr(&lt()));
        assert!(!is_decr(&le()));
        assert!(!is_decr(&Order::Decr(false, 1)));
        assert!(!is_decr(&Order::Unknown));
        assert!(non_increasing(&le()));
        assert!(!non_increasing(&Order::Decr(true, -1)));
    }
}
