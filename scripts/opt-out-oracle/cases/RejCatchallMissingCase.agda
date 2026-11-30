module RejCatchallMissingCase where
open import Agda.Builtin.Bool
eq : Bool → Bool → Bool
eq true true = true
{-# CATCHALL #-}
eq false _ = false
