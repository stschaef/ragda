{-# OPTIONS -Werror #-}
module RejDuplicateRecordDirectiveWerror where

record R : Set₁ where
  inductive
  inductive
  field A : Set
