-- `suc n =?= 0` is a Conflict once 0 is read as `zero`: the constructor
-- cannot build an `Ix 0`, and agda 2.9.0 rejects the clause.
module RejNatLitConflict where

open import Agda.Builtin.Nat

data Ix : Nat -> Set where
  mk : (n : Nat) -> Ix (suc n)

bad : Ix 0 -> Nat
bad (mk n) = n
