-- Twin of AccUnifyNullaryCon: `c {n} : D {n} (suc n)` cannot have the
-- type `D {3} 3`, so the unification fails.
module RejUnifyNullaryCon where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.List

data D : {n : Nat} → Nat → Set where
  c : {n : Nat} → D {n} (suc n)

macro
  m : Term → TC ⊤
  m hole = unify (con (quote c) []) hole

x : D {3} 3
x = m
