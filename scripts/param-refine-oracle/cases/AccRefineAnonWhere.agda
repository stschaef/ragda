-- An anonymous where-block of a refining clause is fine: its definitions
-- are only visible inside the clause, where `n` is `zero`.
module AccRefineAnonWhere where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Unit : Set where
  tt : Unit

data Empty : Set where

T : Nat -> Set
T zero    = Unit
T (suc _) = Empty

module M (n : Nat) where
  f : n ≡ zero -> T n
  f refl = w
    where
      w : T n
      w = tt
