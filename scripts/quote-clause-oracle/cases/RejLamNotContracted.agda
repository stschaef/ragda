module RejLamNotContracted where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f = λ x → suc x

-- Stored clauses are eta-contracted by instantiateFull.
_ : defOf f ≡ "function (clause [] | [] = (lam v x. (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ []))) ∷ []"
_ = refl
