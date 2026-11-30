-- The translated copattern clauses must keep each field's own value.
module RejDupWrongField where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

pair : Nat → Nat × Nat
pair x = record { fst = x ; snd = suc x }

t : (x : Nat) → snd (pair x) ≡ x
t x = refl
