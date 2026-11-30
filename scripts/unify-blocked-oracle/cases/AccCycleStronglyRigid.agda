module AccCycleStronglyRigid where

open import Agda.Builtin.Equality

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data D : Set where
  c1 : D → D → D
  c2 : D → D

-- `n ≟ suc n`: a strongly rigid occurrence, so a Cycle (Unify.hs:361).
f : (n : Nat) → n ≡ suc n → ⊥
f n ()

-- Under two fully applied inductive constructors, also a Cycle.
g : (x y : D) → x ≡ c2 (c1 y x) → ⊥
g x y ()
