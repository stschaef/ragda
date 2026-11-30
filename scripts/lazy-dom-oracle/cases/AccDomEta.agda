module AccDomEta where

open import Common

e : (f : F Bool T) → f ≡ (λ x → f x)
e f = refl
