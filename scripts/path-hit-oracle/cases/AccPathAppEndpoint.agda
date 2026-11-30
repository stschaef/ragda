{-# OPTIONS --cubical #-}
module AccPathAppEndpoint where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

f : (p : zero ≡ suc zero) → p i0 ≡ zero
f p = λ _ → zero

g : (p : zero ≡ suc zero) → p i1 ≡ suc zero
g p = λ _ → suc zero
