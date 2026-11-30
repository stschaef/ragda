module AccLetBody where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f n = let m = suc n in m

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
