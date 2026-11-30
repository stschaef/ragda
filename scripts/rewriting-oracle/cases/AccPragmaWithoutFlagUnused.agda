-- Without --rewriting a REWRITE pragma is only a warning.
module AccPragmaWithoutFlagUnused where
open import Agda.Builtin.Equality
data N : Set where
  z : N
postulate p : z ≡ z
{-# REWRITE p #-}
