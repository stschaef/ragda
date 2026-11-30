module GTLBase where

-- Shared helper of the gen-tel-let-oracle rows (not a row itself).
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

postulate
  P : Nat → Set
  Q : Nat → Set

module R (n : Nat) where
  postulate s : P n
  two : Nat
  two = n + n

record Value : Set₁ where
  field
    family : Nat → Set
    pt     : family 0

variable l : Nat
