-- The refinement is per clause.  `h true refl` refines `n := zero`; the
-- second clause, `h false e`, matches nothing on `e`, so there `n` is still
-- arbitrary and `tt : T n` must not check.  A refinement carried from the
-- first clause into the second would accept a clause whose body is
-- ill-typed at every `n = suc _`.
module RejRefineLeakOtherClause where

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
  h : Bool -> n ≡ zero -> T n
  h true  refl = tt
  h false e    = tt
