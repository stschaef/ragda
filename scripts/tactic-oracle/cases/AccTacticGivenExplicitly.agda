module AccTacticGivenExplicitly where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List

no : Term → TC ⊤
no hole = typeError (strErr "no" ∷ [])

f : {@(tactic no) n : Nat} → Nat
f {n} = n

-- A hidden argument given by the user is not inserted, so its tactic never
-- runs.
_ : f {7} ≡ 7
_ = refl
