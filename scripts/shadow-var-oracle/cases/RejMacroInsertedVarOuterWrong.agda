module RejMacroInsertedVarOuterWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List

macro
  pick : Nat → Term → TC ⊤
  pick i hole = unify hole (var i [])

f : {m n : Nat} → Nat
f = pick 1

check : f {suc zero} {suc (suc zero)} ≡ suc (suc zero)
check = refl
