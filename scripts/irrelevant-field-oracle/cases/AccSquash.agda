-- Constructing and mapping over a record with one irrelevant field; the
-- pattern-bound field is used only irrelevantly.  Eta plus irrelevance makes
-- any two squashes equal (the record and its self variable are irrelevant,
-- #392).
module AccSquash where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A

map : {A B : Set} → (A → B) → Squash A → Squash B
map f (squash a) = squash (f a)

allEq : (a b : Squash Bool) → a ≡ b
allEq a b = refl

t : Squash Bool
t = squash true

record P : Set where
  constructor _,_
  field
    fst  : Bool
    .snd : Bool
open P

proj : P → Bool
proj p = fst p

ignoresSnd : (true , false) ≡ (true , true)
ignoresSnd = refl
