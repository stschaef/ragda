{-# OPTIONS --without-K #-}
-- Nothing solves the constructor's argument type: the meta (and the
-- UsableAtModality constraint on it) stay unsolved, which must reject.
module RejUsableModUnsolved where

data D : Set where
  c : _ → D
