{-# OPTIONS --cubical #-}
module RejPathAppEndpoint where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

f : (p : zero ≡ suc zero) → p i0 ≡ suc zero
f p = λ _ → suc zero
