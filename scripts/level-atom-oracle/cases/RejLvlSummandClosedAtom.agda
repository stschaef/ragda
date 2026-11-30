module RejLvlSummandClosedAtom where

open import Agda.Primitive

-- The pointwise arm pairs a closed summand with a neutral one: lsuc (lsuc
-- lzero) against F a is a mismatch, whatever the other pair says.
postulate
  F : (Level → Level) → Level
  a g h : Level → Level
  P : (l : Level) → Set l → Set
  A : Set (lsuc (lsuc lzero) ⊔ F g)
  B : Set (lsuc (lsuc lzero) ⊔ F h)

test₁ : Set
test₁ = P (F a ⊔ F (λ x → g x)) A

