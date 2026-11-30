module AccNonCov where
open import Agda.Builtin.Bool
{-# NON_COVERING #-}
f : Bool → Bool
f true = true
