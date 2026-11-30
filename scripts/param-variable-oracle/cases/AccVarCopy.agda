-- A module application copies the variable with the parameter applied
-- (`apply` subtracts the argument count from nGen), so N.x : Nat.
module AccVarCopy where

data Nat : Set where
  zero : Nat

module M (A : Set) where
  variable
    x : A

module N = M Nat
open N

postulate
  Q : Nat → Set
  q : Q x

chk : {n : Nat} → Q n
chk = q
