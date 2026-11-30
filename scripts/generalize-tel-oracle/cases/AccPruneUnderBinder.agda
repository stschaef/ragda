module AccPruneUnderBinder where
open import Agda.Primitive
open import Agda.Builtin.Sigma

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

section : (f : A → B) → (g : B → A) → Set _
section f g = ∀ b → g b ≡ g b
  where open import Agda.Builtin.Equality

isIso : (A → B) → Set _
isIso {A = A} {B = B} f = Σ (B → A) λ g → section f g
