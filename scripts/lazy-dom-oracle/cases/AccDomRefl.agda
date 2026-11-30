module AccDomRefl where

open import Common

t : F (3 ≡ 3) (λ _ → Nat) ≡ ((x : 3 ≡ 3) → Nat)
t = refl
