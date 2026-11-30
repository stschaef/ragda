module RejUsingSuc where

open import UsingBase

-- A refutable pattern would make this a proof that every number is a
-- successor.
pred' : (n : Nat) → Σ Nat (λ m → n ≡ suc m)
pred' n using suc m ← n = m , refl
