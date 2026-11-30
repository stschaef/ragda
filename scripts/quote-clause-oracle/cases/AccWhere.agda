module AccWhere where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f n = g n
  where
  g : Nat → Nat
  g m = suc m

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (def AccWhere._.g vrw:(var 0 []) ∷ vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
