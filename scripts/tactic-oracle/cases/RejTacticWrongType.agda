module RejTacticWrongType where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat

-- A tactic must be a `Term → TC ⊤`.
notTac : Nat
notTac = 3

f : {@(tactic notTac) n : Nat} → Nat
f {n} = n
