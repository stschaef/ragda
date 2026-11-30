-- `occurrences` skips an `Unused` argument of a definition outside the
-- block (`occurrencesInDefArg`, OccurrenceAnalysis.hs:391), so the
-- negative occurrence in `Phantom`'s second argument does not count, and
-- that argument is not normalised (upstream's `normalise tel1` is lazy).
module AccUnusedArgSkipped where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

_^_ : (Set → Set) → Nat → Set → Set
(F ^ zero)  A = A
(F ^ suc n) A = F ((F ^ n) A)

Neg : Set → Set
Neg X = X → ⊥

data Phantom (A B : Set) : Set where
  mk : A → Phantom A B

data D : Set where
  c : Phantom Nat ((Neg ^ suc zero) D) → D

record R : Set where
  inductive
  field f : Phantom Nat ((Neg ^ suc (suc (suc zero))) R)
