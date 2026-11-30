-- Shared definitions for the positivity-through-projection rows.  Not a row
-- itself: the oracle only runs files named Acc* and Rej*.
module ProjCommon where

data ⊥ : Set where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set₁} (x : A) : A → Set₁ where
  refl : x ≡ x

record Wrap : Set₁ where
  field Ty : Set
open Wrap public

record Wrap2 : Set₁ where
  field inner : Wrap
open Wrap2 public

idW : Wrap → Wrap
idW w = w
