module RejPartialTypeLevel where
open import Agda.Builtin.Bool
-- A later definition uses the missing case in a type.  F false is stuck, so
-- it is not Unit and tt does not check; the proof would go through if the
-- missing case reduced to anything of F true's shape.
data ⊥ : Set where
data Unit : Set where
  tt : Unit
F : Bool → Set
F true = Unit
x : F false
x = tt
