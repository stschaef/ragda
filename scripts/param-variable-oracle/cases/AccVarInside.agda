-- A `variable` declared under module parameters, used inside the module:
-- createGenValue's instantiateDef applies A and B back off, so x : A.
module AccVarInside where

data _≡_ {A : Set₁} (x : A) : A → Set where
  refl : x ≡ x

module M (A B : Set) where
  variable
    x : A

  postulate
    P : A → Set
    p : P x

  -- The generalised type of p, stated by hand.
  check : ({y : A} → P y) ≡ ({y : A} → P y)
  check = refl

  q : {y : A} → P y
  q = p
