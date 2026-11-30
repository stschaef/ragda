-- AccRefineParam's must-fail twin: the refinement `n := zero` holds inside
-- `f`'s clause only.  `g`, a later definition of the same module, still sees
-- an arbitrary `n`, so `T n` does not reduce and `tt` does not check.  Were
-- the refinement to leak into the module, `M.g (suc zero) : Empty` would be
-- a proof of Empty.
module RejRefineLeakOtherDef where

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
  f : n ≡ zero -> T n
  f refl = tt

  g : T n
  g = tt

boom : Empty
boom = M.g (suc zero)
