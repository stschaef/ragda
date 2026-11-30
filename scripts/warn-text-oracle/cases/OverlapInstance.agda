module OverlapInstance where

-- The twin: on an instance the pragma is not useless.
postulate
  C : Set
  instance X : C
{-# OVERLAPPING X #-}
