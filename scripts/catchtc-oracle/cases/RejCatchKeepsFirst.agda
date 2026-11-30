module RejCatchKeepsFirst where

-- When the first branch succeeds the handler must not run: `x` is 5.
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List

macro
  pick : Term → TC ⊤
  pick hole = catchTC (unify hole (lit (nat 5))) (unify hole (lit (nat 7)))

x : Nat
x = pick

p : x ≡ 7
p = refl
