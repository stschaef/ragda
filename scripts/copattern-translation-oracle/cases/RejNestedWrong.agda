module RejNestedWrong where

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

t : (x : Nat) → nest x .fst .snd ≡ x
t x = refl
