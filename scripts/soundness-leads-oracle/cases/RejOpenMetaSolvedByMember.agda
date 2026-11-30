{-# OPTIONS --allow-unsolved-metas #-}
-- agda solves f's meta to `g n` from p's type, and g calls f: a loop.
module RejOpenMetaSolvedByMember where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
mutual
  f : Nat → Nat
  f n = _
  p : (n : Nat) → f n ≡ g n
  p n = refl
  g : Nat → Nat
  g n = f n
