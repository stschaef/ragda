{-# OPTIONS --safe #-}
module RejNonCovSafe where
open import Agda.Builtin.Bool
{-# NON_COVERING #-}
f : Bool → Bool
f true = true
