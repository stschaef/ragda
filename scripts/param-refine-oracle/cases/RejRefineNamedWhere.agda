-- A named where-module of a clause that refined a module parameter could be
-- applied outside the clause, where the refinement does not hold (upstream's
-- Fail/Issue2897): [NamedWhereModuleInRefinedContext].  Allowing it would
-- let `bad` below inhabit Empty.
module RejRefineNamedWhere where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Empty : Set where

T : Nat -> Set
T zero    = Empty
T (suc n) = Nat

module M (n : Nat) where

  foo : n ≡ zero -> T n -> Nat
  foo refl t = zero
    module M' where
      bar : Empty
      bar = t

  bad : Empty
  bad = M'.bar

loop : Empty
loop = M.bad zero
