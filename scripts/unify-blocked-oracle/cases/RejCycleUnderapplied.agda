module RejCycleUnderapplied where

open import Agda.Builtin.Equality

data ⊥ : Set where

data D : Set where
  c1 : D → D → D
  c2 : (D → D) → D

-- `c1 x` is not fully applied, so the occurrence under it is weakly rigid
-- (#4995): x ≡ c2 (c1 x) is not a Cycle.
f : (x : D) → x ≡ c2 (c1 x) → ⊥
f x ()
