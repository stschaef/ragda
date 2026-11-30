module RejTacticOnLambda where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac42 : Term → TC ⊤
tac42 hole = unify hole (lit (nat 42))

-- TacticAttributeNotAllowed (issue #6783).
bar : {n : Nat} → Nat
bar = λ {@(tactic tac42) n : Nat} → n
