module RejAbsurdLamBodyless where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- Two absurd lambdas are equal, but an absurd lambda is not equal to an
-- arbitrary neutral of the same type.
p : (k : ⊥ → Nat) → k ≡ λ ()
p k = refl
