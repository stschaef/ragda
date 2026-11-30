module AccDot where

open import ShowDef
open import Agda.Builtin.Bool

f : (x y : Nat) → x ≡ y → Nat
f x .x refl = x

_ : defOf f ≡ "function (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ vrw:(dot (var 0 [])) ∷ vrw:(con Agda.Builtin.Equality._≡_.refl []) ∷ [] = (var 0 [])) ∷ []"
_ = refl
