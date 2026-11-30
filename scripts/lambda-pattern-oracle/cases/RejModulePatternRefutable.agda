module RejModulePatternRefutable where
open import Agda.Builtin.Nat

-- A let pattern must be irrefutable: `suc n` is a data pattern.
module M ((suc n) : Nat) where
  x : Nat
  x = n
