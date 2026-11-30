{-# OPTIONS --cubical #-}
-- `checkIApplyConfluence` starts with `ps <- normaliseProjP ps`
-- (`IApplyConfluence.hs:87`).  The projection of a copattern clause is
-- written with the name in scope, here the copy `N.R.fld` made by the module
-- application; the left-hand side at `i = i0` is the endpoint `mk a`
-- eliminated by that projection, and `conApp` finds a field by its
-- *original* name.  `Cubical.Categories.Instances.SubObject`'s
-- `isPropSubObjMor` (`SliceHom.S-hom` out of `Slice C c`).
module AccIApplyCopyProj where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module M (X : Set) where
  record R : Set where
    constructor mk
    field
      fld : X

module N = M Bool
open N

q : (x : R) → x ≡ x
R.fld (q (mk a) i) = a

-- Two constructor endpoints, as in `isPropSubObjMor`.
c : (x y : R) → R.fld x ≡ R.fld y → x ≡ y
R.fld (c (mk a) (mk b) e i) = e i

t : R.fld (q (mk true) i0) ≡ true
t = λ _ → true
