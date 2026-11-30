-- Nested record expressions are translated recursively
-- (`traverse recordExpressionsToCopatterns`).
module AccNested where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

nest : Nat → (Nat × Nat) × Nat
nest x = record { fst = record { fst = x ; snd = suc x } ; snd = x }

t : (x : Nat) → nest x .fst .snd ≡ suc x
t x = refl

t₁ : (x : Nat) → nest x ≡ ((x , suc x) , x)
t₁ x = refl

t₂ : (x : Nat) → nest x .fst ≡ (x , suc x)
t₂ x = refl
