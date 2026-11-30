module AccLam where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f = λ x → suc x

_ : defOf f ≡ "function (clause [] | [] = (con Agda.Builtin.Nat.Nat.suc [])) ∷ []"
_ = refl
