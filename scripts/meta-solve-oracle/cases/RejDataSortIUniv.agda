{-# OPTIONS --cubical #-}
-- The sort meta of D is solved, after D is checked, to IUniv, which does not
-- admit data definitions: the postponed CheckDataSort must reject.
module RejDataSortIUniv where

open import Agda.Primitive.Cubical

mutual
  data D : _ where
  FD : IUniv
  FD = D
