module RejIllegalDeclarationInData where

-- Only constructor signatures belong in a data definition; anything else is
-- IllegalDeclarationInDataDefinition, in errorWarnings
-- (ConcreteToAbstract.hs:2419).
data D : Set where
  c : D
  f : D
  f = c
