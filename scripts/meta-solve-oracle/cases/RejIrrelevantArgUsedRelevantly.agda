-- `X .x y ≡ x`: `x` is only available irrelevantly in the spine, so no
-- solution may return it.  agda leaves X unsolved.
module RejIrrelevantArgUsedRelevantly where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

test : let X : .Bool → Bool → Bool
           X = _
       in (x y : Bool) → X x y ≡ x
test x y = refl
