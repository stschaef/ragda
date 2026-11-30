-- AccRecPatCover with a wrong value: f (mk false false) is c = false.
module RejRecPatCoverValue where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  constructor mk
  field
    b : Bool
    c : Bool

f : R → Bool
f record { b = true } = true
f record { b = false ; c = c } = c

t2 : f (mk false false) ≡ true
t2 = refl
