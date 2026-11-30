module AccLetPair where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

swap : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
swap p = let (a , b) = p in (b , a)

test : swap (1 , 2) ≡ (2 , 1)
test = refl

first : Σ Nat (λ _ → Nat) → Nat
first p = let (a , _) = p in a

test2 : first (5 , 7) ≡ 5
test2 = refl
