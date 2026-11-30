module RejUnderscoreInGeneralisedSig where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

postulate
  X : (A → A) → Set _
