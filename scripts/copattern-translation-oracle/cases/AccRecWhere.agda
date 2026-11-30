-- `record where` is ConORecWhere, also translated.
module AccRecWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dupW : Nat → Nat × Nat
dupW x = record where
  fst = x
  snd = x

t : (x : Nat) → dupW x ≡ (x , x)
t x = refl

t₁ : (x : Nat) → snd (dupW x) ≡ x
t₁ x = refl
