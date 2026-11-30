-- A record with a relevant field of non-singleton type is not a singleton,
-- so `X z z` stays non-linear.
module RejRecordNonLinear where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record R : Set where
  constructor r
  field b : Bool

test : let X : R → R → R
           X = _
       in (z : R) → X z z ≡ z
test z = refl
