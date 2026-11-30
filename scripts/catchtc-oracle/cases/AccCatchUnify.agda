module AccCatchUnify where

-- catchTC catches a failed `unify` ([UnequalTerms], a vetted upstream
-- error) and runs the handler, as upstream's `catchError` does.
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

p : x ≡ 7
p = refl
