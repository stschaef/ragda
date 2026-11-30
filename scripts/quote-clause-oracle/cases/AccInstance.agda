module AccInstance where

open import ShowDef
open import Agda.Builtin.Bool

f : {{_ : Nat}} → Nat
f {{n}} = n

_ : defOf f ≡ "function (clause n@irw:(def Agda.Builtin.Nat.Nat []) ∷ [] | irw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
