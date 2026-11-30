module RejUsingNeutral where

open import UsingBase

swap : {A : Set} → A × A → A × A
swap p using a , b ← p = b , a

-- On a neutral argument `swap p` is `(snd p , fst p)`, never `p`.
bad : {A : Set} (p : A × A) → swap p ≡ p
bad p = refl
