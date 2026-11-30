module AccNonCovLambda where
open import Agda.Builtin.Bool
-- An extended lambda is checked under the enclosing eCoverageCheck.
{-# NON_COVERING #-}
f : Bool → Bool → Bool
f true = λ { true → false }
