module RejTacticIllTyped where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Equality

str : Term → TC ⊤
str hole = unify hole (lit (string "three"))

f : {@(tactic str) n : Nat} → n ≡ 3 → Nat
f {n} _ = n

-- The tactic's term does not have the hole's type.
x : Nat
x = f refl
