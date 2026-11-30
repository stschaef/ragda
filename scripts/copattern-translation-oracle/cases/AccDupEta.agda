-- `dup x` is stuck after the translation, but eta for _×_ still makes it
-- equal to `x , x`.
module AccDupEta where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dup : Nat → Nat × Nat
dup x = record { fst = x ; snd = x }

t : (x : Nat) → dup x ≡ (x , x)
t x = refl

t₁ : (x : Nat) → fst (dup x) ≡ x
t₁ x = refl

t₂ : (x : Nat) → dup x .snd ≡ x
t₂ x = refl
