module AccCatchallInvalid where
open import Agda.Builtin.Bool
{-# CATCHALL #-}
f : Bool → Bool
f b = b
