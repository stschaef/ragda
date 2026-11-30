{-# OPTIONS --cubical #-}
-- As RejDataSortIUniv, for a record (Rules/Record.hs:293).
module RejRecordSortIUniv where

open import Agda.Primitive.Cubical

mutual
  record R : _ where
  FR : IUniv
  FR = R
