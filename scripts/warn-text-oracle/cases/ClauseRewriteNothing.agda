module ClauseRewriteNothing where

-- RewritesNothing under `CheckClause`: the frame prints the `rewrite`
-- equations and the right-hand side as written.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate
  comm : ∀ n m → n + m ≡ m + n
  P    : Nat → Set
  p    : ∀ n → P n

-- The equation's left-hand side does not occur in the goal.
t1 : ∀ x y → P (x + y)
t1 x y rewrite comm y x = p (x + y)

-- Two equations: the first applies, the second does not.
t2 : ∀ x y → P (x + y)
t2 x y rewrite comm x y | comm x x = p (y + x)

module Inner where
  t3 : (x : Nat) → P x
  t3 x rewrite comm x x = p x
