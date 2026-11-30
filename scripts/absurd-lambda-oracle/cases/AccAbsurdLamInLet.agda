module AccAbsurdLamInLet where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

f : ⊥ → Nat
f = let g : ⊥ → Nat
        g = λ ()
    in g

p : f ≡ λ ()
p = refl
