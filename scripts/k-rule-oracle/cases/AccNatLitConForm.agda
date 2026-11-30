-- `suc n =?= 3`: dataStrategy's eqConstructorForm reads 3 as `suc 2`, so
-- Injectivity then Solution gives n := 2.  `h` checks only if the unifier
-- really bound 2 (IsTwo (idx (mk 2)) = IsTwo 2); RejNatLitConForm is the
-- sibling that needs 3.  (The Conflict half, `suc n =?= 0`, is
-- RejNatLitConflict.)
module AccNatLitConForm where

open import Agda.Builtin.Nat

data Ix : Nat -> Set where
  mk : (n : Nat) -> Ix (suc n)

data IsTwo : Nat -> Set where
  isTwo : IsTwo 2

idx : {k : Nat} -> Ix k -> Nat
idx (mk n) = n

h : (i : Ix 3) -> IsTwo (idx i)
h (mk n) = isTwo
