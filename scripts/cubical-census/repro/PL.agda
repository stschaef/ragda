module PL where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

f : Σ Nat (λ _ → Nat) → Nat
f = λ (a , _) → a

g : Σ Nat (λ _ → Nat) → Nat
g = λ (a' , p) → p
