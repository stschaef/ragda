-- AccNatLitConForm's sibling: after `h (mk n)` the unifier binds n := 2, so
-- the goal is IsTwo 3, which `isTwo` does not inhabit.
module RejNatLitConForm where

open import Agda.Builtin.Nat

data Ix : Nat -> Set where
  mk : (n : Nat) -> Ix (suc n)

data IsTwo : Nat -> Set where
  isTwo : IsTwo 2

idx : {k : Nat} -> Ix k -> Nat
idx (mk n) = n

h : (i : Ix 3) -> IsTwo (suc (idx i))
h (mk n) = isTwo
