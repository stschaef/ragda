-- shouldInline' also needs some bound variable unused: every one of
-- case_of_'s bound variables occurs here, so it is not inlined.
{-# OPTIONS --auto-inline #-}
module RejAutoInlineAllUsed where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
case_of_ : Nat → (Nat → Nat) → Nat
case x of f = f x
plus : Nat → Nat → Nat
plus m n = case m of λ { zero → n ; (suc m') → suc (plus m' n) }
