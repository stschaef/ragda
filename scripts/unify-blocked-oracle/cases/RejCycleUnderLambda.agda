module RejCycleUnderLambda where

open import Agda.Builtin.Equality

data ⊥ : Set where

data N : Set where
  ze : N
  su : (⊥ → N) → N

-- λ is not guarding (Free/Generic.hs:166): n ≡ su (λ _ → n) is not a Cycle,
-- and with funext it is inhabited (#4995).
f : (n : N) → n ≡ su (λ _ → n) → ⊥
f n ()
