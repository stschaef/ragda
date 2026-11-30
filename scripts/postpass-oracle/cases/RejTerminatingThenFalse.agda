module RejTerminatingThenFalse where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# TERMINATING #-}
f : Bool → Bool
f true  = false
f false = f true

test : f false ≡ true
test = refl
