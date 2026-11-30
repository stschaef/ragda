-- Test/Succeed/Issue1071's shape: the equation `f' =?= f : F R` is
-- heterogeneous (its type mentions the equation variable `R`) until the
-- equation for `R` has been solved.  rightToLeftStrategy and isHom
-- (Unify.hs:243, :267) make the search skip it and come back.
module AccIsHomRightToLeft where

postulate
  F : Set -> Set
  A : Set

data P : Set -> Set1 where
  c : (R : Set) -> P (F R)

data Q : (R : Set) -> R -> P R -> Set1 where
  d : (R : Set) (f : F R) -> Q (F R) f (c R)

Foo : (f' : F A) -> Q (F A) f' (c A) -> Set1
Foo ._ (d ._ _) = Set
