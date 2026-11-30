module RejCopyTermFun where

module M (X : Set) where
  F : Set
  F = X

Bad : Set
open M Bad
Bad = F
