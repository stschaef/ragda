module AccRecPWild where

open import ShowDef
open import Agda.Builtin.Bool

record R : Set where
  constructor mk
  field a b : Nat
f : R → Nat
f (mk _ y) = y

_ : defOf f ≡ "function (clause a@vrw:(def Agda.Builtin.Nat.Nat []) ∷ y@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con AccRecPWild.mk vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
_ = refl
