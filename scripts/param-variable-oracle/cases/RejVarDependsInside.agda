-- ragda-error: UnequalTerms
-- AccVarDependsInside, but the check claims All of a vector over Nat:
-- `all` is generalised over vectors of the module parameter A only.
module RejVarDependsInside where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

module M (A : Set) where
  variable
    n  : Nat
    xs : Vec A n

  postulate
    All : {B : Set} {m : Nat} → Vec B m → Set
    all : All xs

  chk : {m : Nat} {ys : Vec Nat m} → All ys
  chk = all
