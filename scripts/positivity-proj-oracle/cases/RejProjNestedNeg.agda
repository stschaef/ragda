-- Two projections in one spine: `Var w [Proj inner, Proj Ty]`, which
-- `unSpineLoop` turns into `Def Ty [Apply (Def inner [Apply w])]`.  Losing the
-- inner level loses the occurrence of `w`.
module RejProjNestedNeg where

open import ProjCommon

data Bad : Set
F : Wrap2 → Bool → Set

data Bad where
  c : (b : Bool) → F (record { inner = record { Ty = Bad } }) b → Bad

F w true  = Ty (inner w) → ⊥
F w false = ⊥
