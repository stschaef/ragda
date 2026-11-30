module RejHiddenAfterArgThenInstance where
open import Agda.Builtin.Nat
record C (A : Set) : Set where
  field v : A
open C {{...}}
postulate
  instance ca cb : C Nat
  k : Nat → {A : Set} → Nat → Nat
t : Nat
t = k v zero
