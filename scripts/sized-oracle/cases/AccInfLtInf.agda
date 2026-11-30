{-# OPTIONS --sized-types #-}
module AccInfLtInf where

open import Agda.Builtin.Size

-- The known inconsistency: ∞ < ∞ (Conversion.hs coerceSize, SizeInf -> done).
h : Size< ∞
h = ∞
