module RejLeftoverThenLaterLeftover where
open import Agda.Builtin.Nat
record C (A : Set) : Set where
  field v : A
open C {{...}}
postulate instance ca cb : C Nat
x : Nat
x = v
y : Nat
y = v
