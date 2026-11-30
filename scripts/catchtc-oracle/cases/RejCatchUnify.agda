module RejCatchUnify where

-- AccCatchUnify's twin: the handler's value is 7, not 3.
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List

macro
  pick : Term → TC ⊤
  pick hole = catchTC (unify hole (lit (string "no"))) (unify hole (lit (nat 7)))

x : Nat
x = pick

p : x ≡ 3
p = refl
