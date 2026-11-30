module RejNonCovSibling where
open import Agda.Builtin.Bool
-- The pragma covers the next function only.
{-# NON_COVERING #-}
f : Bool → Bool
f true = true
g : Bool → Bool
g true = true
