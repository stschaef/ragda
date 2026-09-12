module AccCopyFun where

%PRELUDE%

module M (X : Set) where
  Id : X → X
  Id x = x

module A = M Bool

w : T (A.Id true)
w = unit
