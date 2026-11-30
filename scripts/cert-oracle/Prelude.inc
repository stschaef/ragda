data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

-- `w : T e` typechecks iff `e` reduces to `true`, `w : S e` iff to `false`.
-- The point of the technique here is that a *copy* made with the wrong
-- argument still typechecks as a definition; only a discriminator sees which
-- argument it kept.
T : Bool → Set
T true  = Unit
T false = Empty

S : Bool → Set
S true  = Empty
S false = Unit
