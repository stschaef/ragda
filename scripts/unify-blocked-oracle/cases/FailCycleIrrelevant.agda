module FailCycleIrrelevant where

open import Agda.Builtin.Equality

data ⊥ : Set where

data T : Set where
  w : T
  t : .T → T

-- The occurrence is strongly rigid but irrelevant: no Cycle, and the
-- recursive equation is stuck (UnifyRecursiveEq), so the absurd pattern is
-- an unsolvable IsEmpty constraint.  `t w ≡ t (t w)` by refl.
f : (x : T) → x ≡ t x → ⊥
f x ()

boom : ⊥
boom = f (t w) refl
