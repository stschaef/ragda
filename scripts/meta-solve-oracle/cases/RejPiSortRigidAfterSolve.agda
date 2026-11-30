-- The codomain sort of the Pi mentions the bound level only through a
-- solved meta (_a := suc l); after instantiation the occurrence is rigid, so
-- the type lives in Setω, not Set₁.
module RejPiSortRigidAfterSolve where

open import Agda.Primitive

postulate
  F : ∀ {a} → Set a → Set a

T : Set₁
T = (l : Level) → F {_} (Set l)
