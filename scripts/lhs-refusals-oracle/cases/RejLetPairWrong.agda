module RejLetPairWrong where

-- A let pattern that bound its variables to the wrong projections would make
-- `first (5 , 7)` reduce to 7.

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

first : Σ Nat (λ _ → Nat) → Nat
first p = let (a , b) = p in a

test : first (5 , 7) ≡ 7
test = refl
