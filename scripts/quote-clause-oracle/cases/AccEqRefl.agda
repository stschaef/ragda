module AccEqRefl where

open import ShowDef
open import Agda.Builtin.Bool

f : {x y : Nat} → x ≡ y → y ≡ x
f refl = refl

_ : defOf f ≡ "function (clause x@hrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | hrw:(var 0) ∷ hrw:(dot (var 0 [])) ∷ vrw:(con Agda.Builtin.Equality._≡_.refl []) ∷ [] = (con Agda.Builtin.Equality._≡_.refl hrw:? ∷ hrw:? ∷ hrw:? ∷ [])) ∷ []"
_ = refl
