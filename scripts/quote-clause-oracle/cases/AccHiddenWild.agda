module AccHiddenWild where

open import ShowDef
open import Agda.Builtin.Bool

f : {A : Set} → {B : Set} → A → A
f {_} {_} x = x

_ : defOf f ≡ "function (clause A@hrw:(sort (lit 0)) ∷ B@hrw:(sort (lit 0)) ∷ x@vrw:(var 1 []) ∷ [] | hrw:(var 2) ∷ hrw:(var 1) ∷ vrw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
