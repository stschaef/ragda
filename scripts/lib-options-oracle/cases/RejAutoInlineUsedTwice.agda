-- shouldInline' needs every variable used at most once: case_of_and_ uses x
-- twice (y is unused, so that half of the criterion holds), so --auto-inline
-- does not inline it and plus does not terminate.  AccAutoInlineUsedOnce is
-- the twin that uses x once.  (k is postulated so that it cannot itself be
-- inlined away, and every argument is explicit so that no instantiated
-- implicit argument counts as a use.)
{-# OPTIONS --auto-inline #-}
module RejAutoInlineUsedTwice where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
postulate
  k : Nat → Nat → Nat
case_of_and_ : Nat → (Nat → Nat) → Nat → Nat
case x of f and y = k (f x) x
plus : Nat → Nat → Nat
plus m n = case m of (λ { zero → n ; (suc m') → suc (plus m' n) }) and zero
