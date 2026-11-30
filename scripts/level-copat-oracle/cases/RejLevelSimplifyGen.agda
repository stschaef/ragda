module RejLevelSimplifyGen where
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

variable
  ℓ ℓ' : Level
  A B C : Set ℓ

postulate
  isE : {X : Set ℓ} {Y : Set ℓ'} → (X → Y) → Set (ℓ ⊔ ℓ')

_≃_ : (X : Set ℓ) (Y : Set ℓ') → Set (ℓ ⊔ ℓ')
X ≃ Y = Σ (X → Y) isE

postulate
  comp : A ≃ B → B ≃ C → A ≃ C

c6 : (e : A ≃ B) → (f : A ≃ A) → comp f e ≡ comp e f
c6 e f = refl
