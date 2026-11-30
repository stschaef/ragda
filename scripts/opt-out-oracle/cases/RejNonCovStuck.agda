module RejNonCovStuck where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- The missing case is stuck: it reduces to nothing.
{-# NON_COVERING #-}
f : Bool → Bool
f true = false
q : f false ≡ false
q = refl
