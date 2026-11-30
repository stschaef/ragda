{-# OPTIONS --two-level #-}
-- `SSet : SSet₁`, not `SSet : SSet`.
module RejSSetSelf where

open import Agda.Primitive

bad : SSet
bad = SSet
