module RejMetaThenAmbiguousInstance where
open import Agda.Builtin.Nat
record C (A : Set) : Set where
  field v : A
open C {{...}}
postulate instance ca cb : C Nat
y : Nat
y = _
x : Nat
x = v
