module RejPatLamModuleArgCoverage where

open import Agda.Builtin.Nat

module M (f : Nat → Nat) where
  g : Nat → Nat
  g = f

-- Coverage is still checked for a lambda outside any mutual block.
open M (λ { zero → zero })
