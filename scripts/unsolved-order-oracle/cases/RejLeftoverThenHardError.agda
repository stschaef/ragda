module RejLeftoverThenHardError where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record C (A : Set) : Set where
  field v : A
open C {{...}}
postulate
  instance ca cb : C Nat
  P : Nat → Set
  z : P v
y : Nat
y = true
