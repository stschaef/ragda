-- Twin of AccPolarityPragmaUnusedConv: a `++` argument is compared.
module RejPolarityPragmaConv where

open import Agda.Builtin.Equality

data ⊤ : Set where
  tt : ⊤

data Bool : Set where
  true false : Bool

postulate
  F : Set → Set

{-# POLARITY F ++ #-}

test : F ⊤ ≡ F Bool
test = refl
