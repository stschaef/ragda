-- Which argument did the copy keep?
--
-- `module A = M true` makes `A.Ty` a copy of `M.Ty` applied to `true`, so
-- `A.Ty` must reduce to `T true = Unit`.  A copy made with the wrong
-- argument, or with the parameter left dangling, is still a well-formed
-- definition and still typechecks; only this discriminator sees it.
-- `RejCopyChoice` is the swapped sibling and must fail.
module AccCopyChoice where

%PRELUDE%

module M (b : Bool) where
  Ty : Set
  Ty = T b

module A = M true

w : A.Ty
w = unit
