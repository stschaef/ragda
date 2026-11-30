-- The row that separates *refusal* from *correctness*.
--
-- A port that answers `CannotDecide` the moment it sees `--guardedness` — as
-- this one did until `term_function` landed — passes every `Rej*` row in this
-- suite by accident.  This case has nothing to do with coinduction: it is
-- plain structural recursion on `Nat`, in a file whose only distinguishing
-- feature is that the flag is on.  Read it with the `Rej*` column or not at
-- all.
{-# OPTIONS --guardedness #-}
module AccStructuralGuardedness where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

plus : Nat → Nat → Nat
plus zero    m = m
plus (suc n) m = suc (plus n m)
