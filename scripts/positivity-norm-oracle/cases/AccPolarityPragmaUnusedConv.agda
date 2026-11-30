-- A `_` (Unused) polarity makes the argument Nonvariant, which conversion
-- skips (polFromOcc, compareElims): agda accepts this.
module AccPolarityPragmaUnusedConv where

open import Agda.Builtin.Equality

data ⊤ : Set where
  tt : ⊤

data Bool : Set where
  true false : Bool

postulate
  F : Set → Set

{-# POLARITY F _ #-}

test : F ⊤ ≡ F Bool
test = refl
