module PL2 where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

h : Σ Nat (λ _ → Nat) → Nat
h s = let a = (λ (a , _) → a) s in a
