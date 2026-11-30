module RejTacticFails where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List

no : Term → TC ⊤
no hole = typeError (strErr "no" ∷ [])

f : {@(tactic no) n : Nat} → n ≡ 3 → Nat
f {n} _ = n

-- Unification alone would solve the hidden argument to 3; the tactic runs
-- first and fails.
x : Nat
x = f refl
