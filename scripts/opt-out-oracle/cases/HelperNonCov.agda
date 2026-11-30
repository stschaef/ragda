module HelperNonCov where
open import Agda.Builtin.Bool
data Unit : Set where
  tt : Unit
{-# NON_COVERING #-}
F : Bool → Set
F true = Unit
