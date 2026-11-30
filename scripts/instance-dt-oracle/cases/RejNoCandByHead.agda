module RejNoCandByHead where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List
record C (A : Set) : Set where
  field val : Nat
open C {{...}}
instance
  cn : C (List Nat)
  cn = record { val = 1 }
x : Nat
x = val {List Bool}
