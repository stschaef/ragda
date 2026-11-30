-- The right-hand side of a refining clause refers to another definition of
-- the same module, `idT`.  It must be applied to the *refined* parameter
-- (paramSub, Rules/LHS.hs:827), so that it has type `T zero → T zero` there
-- and `tt` fits.
module AccRefineParamSub where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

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

  f : n ≡ zero -> T n
  f refl = idT tt
