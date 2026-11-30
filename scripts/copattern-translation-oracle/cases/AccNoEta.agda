-- A record without eta is not translated: `mkU n` unfolds to the record
-- value, so it is equal to it by refl.
module AccNoEta where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record U : Set where
  no-eta-equality
  field
    u : Nat
open U

mkU : Nat → U
mkU n = record { u = n }

t : (n : Nat) → mkU n ≡ record { u = n }
t n = refl

t₁ : (n : Nat) → u (mkU n) ≡ n
t₁ n = refl
