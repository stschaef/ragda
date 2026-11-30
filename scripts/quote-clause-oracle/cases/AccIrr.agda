module AccIrr where

open import ShowDef
open import Agda.Builtin.Bool

f : .Nat → Nat
f _ = 0

_ : defOf f ≡ "function (clause x@virw:(def Agda.Builtin.Nat.Nat []) ∷ [] | virw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
