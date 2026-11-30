module FrInstMod (A : Set) (a : A) where

record Has (B : Set) : Set where
  field get : B
open Has public

instance
  hasA : Has A
  hasA = record { get = a }
