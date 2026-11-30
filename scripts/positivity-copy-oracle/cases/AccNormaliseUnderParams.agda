-- A constructor argument whose strictly-positive occurrence shows only
-- after normalising under the data type's parameter.
module AccNormaliseUnderParams where

Id : Set → Set
Id X = X

data Pair (A B : Set) : Set where
  _,_ : A → B → Pair A B

data T (A : Set) : Set where
  leaf : A → T A
  node : Id (Pair (T A) (T A)) → T A
