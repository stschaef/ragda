-- A stuck copattern definition is not equal to just any pair.
module RejDupWrongEta where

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

t : (x : Nat) → dup x ≡ (x , suc x)
t x = refl
