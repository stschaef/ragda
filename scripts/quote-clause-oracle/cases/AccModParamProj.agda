module AccModParamProj where

-- A proper projection from inside the record's parameterised module.
open import ShowDef
module M (A : Set) (B : Set) where
  record R : Set where
    field fld : A
          gld : B
  _ : defOf R.gld ≡ "function (clause A@hrw:(sort (lit 0)) ∷ B@hrw:(sort (lit 0)) ∷ fld@vrw:(var 1 []) ∷ gld@vrw:(var 1 []) ∷ [] | vrw:(con AccModParamProj.M.R.constructor vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
  _ = refl
