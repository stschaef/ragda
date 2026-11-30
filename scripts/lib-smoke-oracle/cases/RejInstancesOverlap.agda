module RejInstancesOverlap where

open import Smoke.Base
open import Smoke.Instances

-- A second Semigroup ℕ: `_<>_` at ℕ is now ambiguous.
instance
  Semigroup-ℕ′ : Semigroup ℕ
  Semigroup-ℕ′ ._<>_ = _*ℕ_

six : ℕ
six = 2 <> 3
