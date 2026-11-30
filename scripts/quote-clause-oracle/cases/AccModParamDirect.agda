module AccModParamDirect where

open import ShowDef
open import Agda.Builtin.Bool

module M (A : Set) where
  f : A → A
  f x = x
open M

_ : defOf f ≡ "function (clause A@vrw:(sort (lit 0)) ∷ x@vrw:(var 0 []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
