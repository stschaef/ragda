module ClauseRewriteApplies where

-- The twin of ClauseRewriteNothing: every rewrite applies.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate
  comm : ∀ n m → n + m ≡ m + n
  P    : Nat → Set
  p    : ∀ n → P n

t1 : ∀ x y → P (x + y)
t1 x y rewrite comm x y = p (y + x)

module Inner where
  t3 : (x y : Nat) → P (x + y)
  t3 x y rewrite comm x y = p (y + x)
