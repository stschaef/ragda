module Eta where

open import Agda.Builtin.Equality

record P (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open P

eta : {A B : Set} (p : P A B) → p ≡ (fst p , snd p)
eta p = refl
