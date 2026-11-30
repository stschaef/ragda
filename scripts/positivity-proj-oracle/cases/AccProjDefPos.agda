module AccProjDefPos where

open import ProjCommon

data Good : Set
F : Wrap → Bool → Set

data Good where
  c : (b : Bool) → F (record { Ty = Good }) b → Good

F w true  = Ty (idW w)
F w false = ⊥
