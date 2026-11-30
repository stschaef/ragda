-- `X x .x`: the irrelevant copy of `x` is not a second binding of `x`
-- (inverseSubst's `cons`), so the spine is linear and `X := λ a _ → a`.
module AccIrrelevantNonLinear where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

test : let X : Bool → .Bool → Bool
           X = _
       in (x : Bool) → X x x ≡ x
test x = refl
