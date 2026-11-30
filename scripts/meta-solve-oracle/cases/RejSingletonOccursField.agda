-- Twin of AccSingletonOccurs: one field of the record is a Bool, so the
-- record is not a singleton, `z` cannot be eliminated from `F z`, and agda
-- leaves `X ≡ F z` unsolved.  Treating a record as a singleton because
-- *some* fields are would make this a wrong accept.
module RejSingletonOccursField where

data _≡_ {A : Set₁} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor unit

record P : Set where
  constructor _,_
  field
    a : Unit
    b : Bool

test : (F : P → Set) →
  let X : Set
      X = _
  in (z : P) → X ≡ F z
test F z = refl
