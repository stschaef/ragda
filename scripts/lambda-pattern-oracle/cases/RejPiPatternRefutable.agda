module RejPiPatternRefutable where
open import Agda.Builtin.Nat

-- A let pattern must be irrefutable: `suc n` is a data pattern.
F : Set
F = ((suc n) : Nat) → Nat
