module Prelude0 where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

not : Bool → Bool
not true  = false
not false = true

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
