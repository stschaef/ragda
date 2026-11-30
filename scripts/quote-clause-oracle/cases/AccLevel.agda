module AccLevel where

open import ShowDef
open import Agda.Builtin.Bool

open import Agda.Primitive
f : ∀ {ℓ} {A : Set ℓ} → A → A
f x = x

_ : defOf f ≡ "function (clause ℓ@hrw:(def Agda.Primitive.Level []) ∷ A@hrw:(sort (set (var 0 []))) ∷ x@vrw:(var 0 []) ∷ [] | hrw:(var 2) ∷ hrw:(var 1) ∷ vrw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
