module AccAbsurdLamEq where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

f g : ⊥ → Nat
f = λ ()
g = λ ()

p : f ≡ g
p = refl
