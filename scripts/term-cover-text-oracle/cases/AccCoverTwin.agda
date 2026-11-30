module AccCoverTwin where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool

_==_ : Nat → Nat → Bool
zero  == zero  = true
suc n == suc m = n == m
_     == _     = false
