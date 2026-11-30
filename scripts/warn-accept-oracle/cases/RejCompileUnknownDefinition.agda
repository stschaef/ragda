module RejCompileUnknownDefinition where

open import WABool

-- A COMPILE pragma on a bound variable's name is no warning.
f : Bool → Bool
f x = x
  where
  {-# COMPILE GHC x = y #-}
  g : Bool
  g = x x
