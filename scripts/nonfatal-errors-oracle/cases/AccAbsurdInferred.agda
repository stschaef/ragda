module AccAbsurdInferred where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- The missing case is absurd, so it is inferred and nothing is recorded.
f : (b : Bool) → b ≡ true → Bool
f true refl = false
