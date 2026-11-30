module AccCopyData where

%PRELUDE%

module M (X : Set) where
  data Box : Set where
    box : X → Box

module A = M Unit

b : A.Box
b = A.box unit
