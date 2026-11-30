module RejTwoSurvive where
open import Agda.Builtin.Nat
open import Agda.Builtin.List
record C (A : Set) : Set where
  field val : Nat
open C {{...}}
instance
  cg : {A : Set} → C A
  cg = record { val = 0 }
  cn : C (List Nat)
  cn = record { val = 1 }
x : Nat
x = val {List Nat}
