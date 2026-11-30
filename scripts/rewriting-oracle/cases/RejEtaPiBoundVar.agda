{-# OPTIONS --rewriting #-}
-- AccEtaPiBoundVar against λ x → g z: after eta-expansion the PTerm (var 0)
-- does not equal z, so the rule does not fire.
module RejEtaPiBoundVar where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
NN : Set
NN = N → N
postulate
  K : (A : Set) → A → N
  H : (A : Set) → (A → N) → Bool
  r : (A : Set) → H A (λ g → K A g) ≡ true
{-# REWRITE r #-}
t : H NN (λ g → K NN (λ x → g z)) ≡ true
t = refl
