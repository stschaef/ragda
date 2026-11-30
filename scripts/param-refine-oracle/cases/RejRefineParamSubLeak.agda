-- AccRefineParamSub's must-fail twin, across clauses.  The first clause
-- refines `n := zero` and applies `idT` at `zero`; the second does not, so
-- there `idT` is at `n`, `idT tt` needs `tt : T n`, and the clause must be
-- rejected.  If the first clause's paramSub were reused for the second,
-- `idT` would again be at `zero` and the clause would be accepted.
module RejRefineParamSubLeak where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Unit : Set where
  tt : Unit

data Empty : Set where

T : Nat -> Set
T zero    = Unit
T (suc _) = Empty

module M (n : Nat) where
  idT : T n -> T n
  idT x = x

  h : Bool -> n ≡ zero -> T zero
  h true  refl = idT tt
  h false e    = idT tt
