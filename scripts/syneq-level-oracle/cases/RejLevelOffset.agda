-- Same atom, different offsets: `Set ℓ` is not `Set (lsuc ℓ)`.
module RejLevelOffset where
open import Agda.Primitive

f : ∀ {ℓ} → Set ℓ → Set (lsuc ℓ)
f A = A
