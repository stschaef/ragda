-- Twin of AccSquash's ignoresSnd: the second field is relevant, so the two
-- pairs differ.
module RejEtaRelevantField where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record P : Set where
  constructor _,_
  field
    fst : Bool
    snd : Bool

bad : (true , false) ≡ (true , true)
bad = refl
