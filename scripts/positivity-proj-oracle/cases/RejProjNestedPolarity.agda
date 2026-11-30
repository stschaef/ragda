-- As RejProjPolarity, with the argument behind two projections.
module RejProjNestedPolarity where

open import ProjCommon

F : Wrap2 → Bool → Set
F w true  = Ty (inner w)
F w false = ⊥

test : (a b : Wrap2) (x : Bool) → F a x ≡ F b x
test a b x = refl
