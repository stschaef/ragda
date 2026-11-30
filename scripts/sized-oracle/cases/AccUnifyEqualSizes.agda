{-# OPTIONS --sized-types #-}
-- The same J at one size: the variable's type is the equation's type.
module AccUnifyEqualSizes where
open import Agda.Builtin.Equality
open import Agda.Builtin.Size
data D : Size → Set where
J= : ∀ {ℓ} {s : Size} (x₀ : D s)
   → (P : (x : D s) → _≡_ {A = D s} x₀ x → Set ℓ)
   → P x₀ refl → (x : D s) (e : _≡_ {A = D s} x₀ x) → P x e
J= _ P p _ refl = p
