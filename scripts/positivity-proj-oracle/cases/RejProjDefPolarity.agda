-- As RejProjPolarity, with the argument under `idW` before the projection.
module RejProjDefPolarity where

open import ProjCommon

F : Wrap → Bool → Set
F w true  = Ty (idW w)
F w false = ⊥

test : (a b : Wrap) (x : Bool) → F a x ≡ F b x
test a b x = refl
