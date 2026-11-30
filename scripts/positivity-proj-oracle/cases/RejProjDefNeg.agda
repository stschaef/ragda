-- A projection in a `Def` spine: `Def idW [Apply w, Proj Ty]`.  The argument
-- before the projection belongs to idW, not to Ty.
module RejProjDefNeg where

open import ProjCommon

data Bad : Set
F : Wrap → Bool → Set

data Bad where
  c : (b : Bool) → F (record { Ty = Bad }) b → Bad

F w true  = Ty (idW w) → ⊥
F w false = ⊥
