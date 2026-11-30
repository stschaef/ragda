-- A variable whose type mentions both a module parameter and another
-- variable: nGen counts the module parameters and n, and inside the module
-- only the parameters are applied back off.
module AccVarDependsInside where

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
    All : {m : Nat} → Vec A m → Set
    all : All xs

  chk : {m : Nat} {ys : Vec A m} → All ys
  chk = all
