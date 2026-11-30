{-# OPTIONS --cubical #-}
-- `telePiPath`'s `getLevel` (`Telescope/Path.hs:65`): the with-expression
-- `p i` puts the interval variable in Δ₁, *before* the module parameters
-- `ℓ A d e` (which it does not mention, so they land in Δ₂).  The path's
-- codomain is then `{ℓ : Level} {A : Set ℓ} (d e : A) → A`, which is not in
-- `Type l` for a fixed `l`: agda 2.9.0 reports `[PathAbstractionFailed]`.
-- This port raises the same error at the same place.
module RejWithPathAbstractionFailed where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module _ {ℓ} {A : Set ℓ} (d e : A) where
  kd : A
  kd = d

  f : (b : Bool) (p : b ≡ b) → kd ≡ kd
  f b p i with p i
  ... | true  = kd
  ... | false = kd
