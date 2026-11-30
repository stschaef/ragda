-- subTerm's `equal t (DotP _ t')` (Termination/TermCheck.hs): the call's
-- first argument `g x` is syntactically the dot term inside the first
-- pattern `.(suc (g x))`, so it is a strict subterm of it and the call
-- decreases.  The comparison is upstream's syntactic `Eq Term`, which this
-- port must not read as `TermId` identity (scratch terms are not
-- hash-consed) nor apply to an uninstantiated meta link.
module AccDotSubtermEqual where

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
f .(suc (g x)) (c x) = f (g x) (d (g x))
