module RejStillAmbiguous where

data Q : Set where
  a : Q

data O : Set where
  a : O

apply : {T : Set} → (T → T) → T → T
apply f x = f x

-- Issue480: never resolved, so agda reports UnsolvedConstraints.
postulate helper : ∀ {T : Set} → (T → T) → Set

test : Set
test = helper λ { a → a }
