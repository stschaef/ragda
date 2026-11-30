module RejPartialAndAbsurdInferred where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
-- One missing case is absurd (inferred), the other is really missing.
f : (b : Bool) → Nat → b ≡ true → Bool
f true zero refl = false
