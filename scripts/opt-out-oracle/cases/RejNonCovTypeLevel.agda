module RejNonCovTypeLevel where
open import Agda.Builtin.Bool
-- F false is stuck, so it is not Unit.
data Unit : Set where
  tt : Unit
{-# NON_COVERING #-}
F : Bool → Set
F true = Unit
x : F false
x = tt
