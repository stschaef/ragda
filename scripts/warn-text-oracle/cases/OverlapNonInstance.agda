module OverlapNonInstance where

-- UselessPragma under CheckPragma: range of the pragma, and the frame.
postulate X : Set
{-# OVERLAPPING X #-}
postulate Y : Set
{-# INCOHERENT Y #-}
