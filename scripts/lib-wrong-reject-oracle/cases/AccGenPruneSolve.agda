-- test/Succeed/Issue3519: the {A = _} meta of a generalised signature is
-- pruned through its killArgs permutation into Γ Θ Δ, then solved by the
-- clause (pruneMeta, Generalize.hs:614).
module AccGenPruneSolve where

open import Agda.Primitive
open import Agda.Builtin.Sigma

variable
  ℓ₁ ℓ₂ : Level

is-universal-element : {X : Set ℓ₁} {A : X → Set ℓ₂} → Σ X A → Set (ℓ₁ ⊔ ℓ₂)
is-universal-element {ℓ₁} {ℓ₂} {X} {A} (x , a) = ∀ y → A y

fails : {X : Set ℓ₁} {A : X → Set ℓ₂} (x : X) (a : A x)
      → is-universal-element {A = _} (x , a) → (y : X) → A y
fails {ℓ₁} {ℓ₂} {X = X} {A} x a u y = u y
