module RejModParamProjLikeRestored where

-- AccModParamProjLike with projIndex not lowered by the applied module
-- parameter: one parameter pattern restored.  Must not be provable.
open import ShowDef
module M (A : Set) where
  data Box : Set where box : A → Box
  unbox : Box → A
  unbox (box x) = x
  _ : defOf unbox ≡ "function (clause A@vrw:(sort (lit 0)) ∷ x@vrw:(var 0 []) ∷ [] | vrw:(var 1) ∷ vrw:(con RejModParamProjLikeRestored.M.Box.box vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
  _ = refl
