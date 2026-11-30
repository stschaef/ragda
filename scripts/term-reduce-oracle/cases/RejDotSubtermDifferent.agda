-- AccDotSubtermEqual's must-fail twin: `h x` is NOT the dot term `g x`, so
-- the first argument is not a subterm of `.(suc (g x))`, the second is not
-- a subterm of `c x`, and nothing decreases.  An equality test that answered
-- "equal" for these would accept a non-terminating definition.
module RejDotSubtermDifferent where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  g h : Nat → Nat

data D : Nat → Set where
  c : (x : Nat) → D (suc (g x))

postulate
  d : (n : Nat) → D n

f : (n : Nat) → D n → Nat
f .(suc (g x)) (c x) = f (h x) (d (h x))
