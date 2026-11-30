module MacroBinder where

open import Agda.Builtin.Reflection
open import Agda.Builtin.String
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List

macro
  binder : Term → Term → TC ⊤
  binder (lam _ (abs s _)) hole = unify hole (lit (string s))
  binder _ hole = typeError (strErr "not a lambda" ∷ [])

test : binder (λ (α : Set) → α) ≡ "α"
test = refl
