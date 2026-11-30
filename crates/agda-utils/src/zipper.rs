//! Mirrors `Agda.Utils.Zipper`.
//!
//! A small zipper abstraction: focusing a `Carrier` (the whole structure)
//! onto its `first_hole` yields an `Element` (what is under focus) and a
//! zipper `Self` (everything else, ready to be plugged or moved to the
//! `next_hole`). [`ListZipper`] is the one concrete instance upstream
//! provides: a zipper over a list.
//!
//! # Deviation from the Haskell original
//! - `nextHole`'s `Either (Carrier z) (Element z, z)` becomes the dedicated
//!   [`NextHole`] enum rather than `Result`: the "no more holes" case is not
//!   an error, and naming it separately reads better at call sites than
//!   `Err`/`Ok` would.
//! - `ListZipper`'s two Haskell fields are both plain cons-lists, with the
//!   "before" side kept *reversed* (nearest-to-hole element first) purely so
//!   that `plugHole`'s `reverse ys ++ x : zs` and `nextHole`'s `ListZip (x :
//!   ys) zs` are O(1) cons-list operations. `Vec<T>` already gives O(1) push
//!   at its end, so this port stores the "before" side in its natural
//!   left-to-right order and never needs to reverse it; the "after" side
//!   uses a `VecDeque<T>` instead of `Vec<T>` so that consuming its front
//!   element (mirroring `nextHole`'s `z : zs` pattern match) is also O(1)
//!   rather than an O(n) shift. The externally observable behaviour of every
//!   [`Zipper`] method is unchanged by this representation choice.
//! - `ComposeZipper` (composing two zippers into one over their nested
//!   structure) is not ported: it is a generic composition combinator with
//!   no user yet in this crate, out of scope for porting the base trait and
//!   its one list instance. Add it alongside whichever module first needs
//!   to zip through a nested structure.

use std::collections::VecDeque;

/// `nextHole`'s result: either there was no next hole and the whole
/// `Carrier` has been rebuilt, or there was one, and the zipper is now
/// focused on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NextHole<C, E, Z> {
    Done(C),
    Found(E, Z),
}

/// `Agda.Utils.Zipper.Zipper`.
pub trait Zipper: Sized {
    type Carrier;
    type Element;

    /// `firstHole`: focus a carrier on its first element, if it has one.
    fn first_hole(carrier: Self::Carrier) -> Option<(Self::Element, Self)>;

    /// `plugHole`: fill the current hole and rebuild the carrier.
    fn plug_hole(self, x: Self::Element) -> Self::Carrier;

    /// `nextHole`: fill the current hole and move focus to the next one, or
    /// rebuild the carrier if there is no next hole.
    fn next_hole(self, x: Self::Element) -> NextHole<Self::Carrier, Self::Element, Self>;
}

/// `Agda.Utils.Zipper.ListZipper`: a zipper over a list. See the module
/// deviation note for why the two sides use different underlying
/// collections.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListZipper<T> {
    before: Vec<T>,
    after: VecDeque<T>,
}

impl<T> Zipper for ListZipper<T> {
    type Carrier = Vec<T>;
    type Element = T;

    fn first_hole(carrier: Vec<T>) -> Option<(T, Self)> {
        let mut after: VecDeque<T> = carrier.into();
        let x = after.pop_front()?;
        Some((x, ListZipper { before: Vec::new(), after }))
    }

    fn plug_hole(self, x: T) -> Vec<T> {
        let mut out = self.before;
        out.push(x);
        out.extend(self.after);
        out
    }

    fn next_hole(mut self, x: T) -> NextHole<Vec<T>, T, Self> {
        match self.after.pop_front() {
            None => {
                self.before.push(x);
                NextHole::Done(self.before)
            }
            Some(z) => {
                self.before.push(x);
                NextHole::Found(z, self)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_hole_of_empty_carrier_is_none() {
        assert!(ListZipper::<i32>::first_hole(vec![]).is_none());
    }

    #[test]
    fn first_hole_then_plug_hole_is_the_identity() {
        let carrier = vec![1, 2, 3];
        let (x, z) = ListZipper::first_hole(carrier.clone()).unwrap();
        assert_eq!(x, 1);
        assert_eq!(z.plug_hole(x), carrier);
    }

    #[test]
    fn plug_hole_can_replace_the_focused_element() {
        let (x, z) = ListZipper::first_hole(vec![1, 2, 3]).unwrap();
        assert_eq!(x, 1);
        assert_eq!(z.plug_hole(100), vec![100, 2, 3]);
    }

    #[test]
    fn walking_next_hole_visits_every_element_in_order_then_rebuilds() {
        let carrier = vec![1, 2, 3, 4];
        let (x0, z0) = ListZipper::first_hole(carrier.clone()).unwrap();
        assert_eq!(x0, 1);

        let (x1, z1) = match z0.next_hole(10) {
            NextHole::Found(x, z) => (x, z),
            NextHole::Done(_) => panic!("expected another hole"),
        };
        assert_eq!(x1, 2);

        let (x2, z2) = match z1.next_hole(20) {
            NextHole::Found(x, z) => (x, z),
            NextHole::Done(_) => panic!("expected another hole"),
        };
        assert_eq!(x2, 3);

        let (x3, z3) = match z2.next_hole(30) {
            NextHole::Found(x, z) => (x, z),
            NextHole::Done(_) => panic!("expected another hole"),
        };
        assert_eq!(x3, 4);

        match z3.next_hole(40) {
            NextHole::Done(rebuilt) => assert_eq!(rebuilt, vec![10, 20, 30, 40]),
            NextHole::Found(..) => panic!("expected no more holes"),
        }
    }

    #[test]
    fn single_element_carrier_goes_straight_to_done() {
        let (x, z) = ListZipper::first_hole(vec![42]).unwrap();
        assert_eq!(x, 42);
        match z.next_hole(99) {
            NextHole::Done(rebuilt) => assert_eq!(rebuilt, vec![99]),
            NextHole::Found(..) => panic!("expected no more holes"),
        }
    }
}
