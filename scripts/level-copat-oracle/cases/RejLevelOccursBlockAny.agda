module RejLevelOccursBlockAny where
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

variable
  ℓ ℓ' : Level
  A B : Set ℓ

postulate
  isE : {X : Set ℓ} {Y : Set ℓ'} → (X → Y) → Set (ℓ ⊔ ℓ')

_≃_ : (X : Set ℓ) (Y : Set ℓ') → Set (ℓ ⊔ ℓ')
X ≃ Y = Σ (X → Y) isE

postulate
  comp comp' : A ≃ B → A ≃ B

c6 : (f : A ≃ A) → comp f ≡ comp' f
c6 f = refl
