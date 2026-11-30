module AccNatCase where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f zero = zero
f (suc n) = n

_ : defOf f ≡ "function (clause [] | vrw:(con Agda.Builtin.Nat.Nat.zero []) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
_ = refl
