{-# OPTIONS --rewriting #-}
module Lib.RwUse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib.RwBase

-- Lib.Rw's rule is checked earlier in the same process but not imported here
-- (#4343).
p : f ≡ zero
p = refl
