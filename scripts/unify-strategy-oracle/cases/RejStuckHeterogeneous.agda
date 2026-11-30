-- A stuck heterogeneous equation with no split to rescue it (upstream's
-- Fail/Issue1427a, minimised): `zero {n} : Fin (suc n)` against
-- `zero {m} : Fin (suc m)` gives `Fin (suc n) =?= Fin (suc m) : Set`, where
-- no unification rule applies (dataStrategy wants a data type, and Set is
-- not one).  Upstream: [SplitError.UnificationStuck].  Accepting would prove
-- n ≡ m from a heterogeneous equation alone.
module RejStuckHeterogeneous where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data HEq (A : Set) (a : A) : (B : Set) (b : B) -> Set1 where
  refl : HEq A a A a

data Fin : Nat -> Set where
  zero : {n : Nat} -> Fin (suc n)

inj : ∀ {n m} -> HEq (Fin (suc n)) zero (Fin (suc m)) zero -> n ≡ m
inj refl = refl
