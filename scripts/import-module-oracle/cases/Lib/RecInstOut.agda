module Lib.RecInstOut where

-- The same use *outside* R₂'s record module: a no-eta record variable is not
-- expanded into its fields there, so no instance of R₁ is found.
record R₁ : Set₁ where
  field
    A : Set

open R₁ ⦃ … ⦄

record R₂ : Set₁ where
  no-eta-equality
  field
    ⦃ r₁ ⦄ : R₁

B : ⦃ r : R₂ ⦄ → Set
B = A
