-- RejAutoInlineUsedTwice's twin: x used once, y unused, so shouldInline'
-- holds, case_of_and_ is inlined and plus terminates.
{-# OPTIONS --auto-inline #-}
module AccAutoInlineUsedOnce where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
postulate
  k : Nat → Nat → Nat
case_of_and_ : Nat → (Nat → Nat) → Nat → Nat
case x of f and y = k (f x) zero
plus : Nat → Nat → Nat
plus m n = case m of (λ { zero → n ; (suc m') → suc (plus m' n) }) and zero
