-- Issue4702's shape without the INLINE pragma: case_of_ is a single Done
-- leaf, uses x and f once each and leaves A and B unused, so --auto-inline
-- marks it INLINE, it is unfolded at its use, and plus terminates.
{-# OPTIONS --auto-inline #-}
module AccAutoInline where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
plus : Nat → Nat → Nat
plus m n = case m of λ { zero → n ; (suc m') → suc (plus m' n) }
