module RejDomRefl where

open import Common

t : F (3 ≡ 3) (λ _ → Nat) ≡ ((x : 4 ≡ 4) → Nat)
t = refl
