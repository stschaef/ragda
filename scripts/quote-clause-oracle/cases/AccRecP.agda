module AccRecP where

open import ShowDef
open import Agda.Builtin.Bool

record R : Set where
  constructor mk
  field a b : Nat
f : R → Nat
f record { a = x } = x

_ : defOf f ≡ "function (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ b@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con AccRecP.mk vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ []"
_ = refl
