module AccNonCovReduces where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- The covered case of the partial case tree reduces.
{-# NON_COVERING #-}
f : Bool → Bool
f true = false
p : f true ≡ false
p = refl
