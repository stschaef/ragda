module AccAsPat where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f n@(suc m) = n
f zero = zero

_ : defOf f ≡ "function (clause m@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ [])) ∷ (clause [] | vrw:(con Agda.Builtin.Nat.Nat.zero []) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ []"
_ = refl
