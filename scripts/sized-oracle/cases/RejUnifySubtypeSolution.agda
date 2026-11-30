{-# OPTIONS --sized-types #-}
-- Fail/UnificationAndSubtyping's J~: neither x₀ : D s' nor x : D s'' has
-- the equation's type D s (Issue 2407), so the unifier is stuck and must
-- not instantiate either.
module RejUnifySubtypeSolution where
open import Agda.Builtin.Equality
open import Agda.Builtin.Size
data D : Size → Set where
J~ : ∀ {ℓ} {s : Size} {s' s'' : Size< s} (x₀ : D s')
   → (P : (x : D s) → _≡_ {A = D s} x₀ x → Set ℓ)
   → P x₀ refl → (x : D s'') (e : _≡_ {A = D s} x₀ x) → P x e
J~ _ P p _ refl = p
