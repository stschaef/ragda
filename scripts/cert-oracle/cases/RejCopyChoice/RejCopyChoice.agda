-- The swapped sibling of `AccCopyChoice`.  `A.Ty` is `T false = Empty`, so
-- `w = unit` must be rejected.  If this one is accepted the copy kept the
-- wrong argument and every `module A = M e` in the corpus is checking a
-- different program from the one that was written.
module RejCopyChoice where

%PRELUDE%

module M (b : Bool) where
  Ty : Set
  Ty = T b

module A = M false

w : A.Ty
w = unit
