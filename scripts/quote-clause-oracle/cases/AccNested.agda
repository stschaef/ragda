module AccNested where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f (suc (suc n)) = n
f _ = zero

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0) ∷ []) ∷ []) ∷ [] = (var 0 [])) ∷ (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ []"
_ = refl
