module AccProjNestedPos where

open import ProjCommon

data Good : Set
F : Wrap2 → Bool → Set

data Good where
  c : (b : Bool) → F (record { inner = record { Ty = Good } }) b → Good

F w true  = Ty (inner w)
F w false = ⊥
