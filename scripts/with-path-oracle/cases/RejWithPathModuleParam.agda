{-# OPTIONS --cubical #-}
-- The twin of AccWithPathModuleParam: `kd` is the module's `d`, not its
-- `e`, whichever way the parameters are counted.
module RejWithPathModuleParam where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module _ {ℓ} {A : Set ℓ} (d e : A) where
  kd : A
  kd = d

  g : (b : Bool) → e ≡ e
  g b i with b
  ... | true  = kd
  ... | false = kd
