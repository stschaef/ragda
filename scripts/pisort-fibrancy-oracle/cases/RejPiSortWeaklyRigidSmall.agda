{-# OPTIONS --cubical #-}
module RejPiSortWeaklyRigidSmall where

open import Agda.Primitive
open import Agda.Builtin.Nat

-- A weakly rigid dependency that does not reduce away (`ℓ` is a variable)
-- is `Setω`, so this type is not in `Set₁`.
module _ (ℓ : Nat → Level) where
  T : Set₁
  T = (i : Nat) → Set (ℓ i)
