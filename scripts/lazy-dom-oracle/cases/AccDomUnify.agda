module AccDomUnify where

open import Common

data D : Set → Set₁ where
  d : (A : Set) → D (A → Nat)
u : (A : Set) → D A → Set
u .(B → Nat) (d B) = B
t : u (Bool → Nat) (d Bool) ≡ Bool
t = refl
