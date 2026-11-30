module RejDomEta where

open import Common

e : (f : F Bool T) (g : F Bool T) → f ≡ (λ x → g x)
e f g = refl
