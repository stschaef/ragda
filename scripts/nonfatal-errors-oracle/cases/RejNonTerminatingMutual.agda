module RejNonTerminatingMutual where
open import Agda.Builtin.Nat
mutual
  f : Nat → Nat
  f x = g x
  g : Nat → Nat
  g x = f x
h : Nat → Nat
h x = f x
