{-# OPTIONS --cubical #-}
-- The twin of AccIApplyCopyProj: the boundary check itself.  At `i = i0`
-- the clause must give the endpoint's field `a`, and `not a` is not `a`.
module RejIApplyCopyProjBoundary where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

not : Bool → Bool
not true  = false
not false = true

module M (X : Set) where
  record R : Set where
    constructor mk
    field
      fld : X

module N = M Bool
open N

q : (x : R) → x ≡ x
R.fld (q (mk a) i) = not a
