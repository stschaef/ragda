-- `Ty w → ⊥` is `Var w [Proj Ty]` to the left of an arrow.  `unSpine` makes
-- it `Def Ty [Apply w]`, so `w` (argument 0 of F) occurs negatively, and Bad
-- reaches it through `F (record { Ty = Bad }) b`.  F is stuck on `b`, so
-- normalising the constructor type does not expose the arrow.
module RejProjVarNeg where

open import ProjCommon

data Bad : Set
F : Wrap → Bool → Set

data Bad where
  c : (b : Bool) → F (record { Ty = Bad }) b → Bad

F w true  = Ty w → ⊥
F w false = ⊥
