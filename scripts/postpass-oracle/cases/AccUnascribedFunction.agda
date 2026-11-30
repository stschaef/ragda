module AccUnascribedFunction where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

not : Bool → Bool
not true  = false
not false = true

not2 = not

test : not2 true ≡ false
test = refl
