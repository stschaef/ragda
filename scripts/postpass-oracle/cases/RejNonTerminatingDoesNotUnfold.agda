module RejNonTerminatingDoesNotUnfold where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# NON_TERMINATING #-}
f : Bool → Bool
f true  = true
f false = f false

test : f true ≡ true
test = refl
