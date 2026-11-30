module AccModParamProjLike where

-- A projection-like function asked about from inside its parameterised
-- module: applied only to parameters, the clauses stay and projIndex drops.
open import ShowDef
module M (A : Set) where
  data Box : Set where box : A → Box
  unbox : Box → A
  unbox (box x) = x
  _ : defOf unbox ≡ "function (clause A@vrw:(sort (lit 0)) ∷ x@vrw:(var 0 []) ∷ [] | vrw:(con AccModParamProjLike.M.Box.box vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
  _ = refl
