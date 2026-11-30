module RejSetUnderscoreLevelPinned where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

P : (A → A) → Set _
P {A = A} f = A

Q : {ℓ : Level} {A : Set ℓ} → (A → A) → Set
Q = P
