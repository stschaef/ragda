module AccImplicitBound where

open import ShowDef
open import Agda.Builtin.Bool

f : {A : Set} → A → A
f {A} x = x

_ : defOf f ≡ "function (clause A@hrw:(sort (lit 0)) ∷ x@vrw:(var 0 []) ∷ [] | hrw:(var 1) ∷ vrw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
