module RejLvlSummandOffset where

open import Agda.Primitive

-- equalLevel's pointwise arm compares summands by offset, then atom:
-- lsuc b and b differ even beside an equal neutral F a.
module _ (F : Level → Level) where
  test : (a b : Level) → Set (F a ⊔ lsuc b) → Set (F a ⊔ b)
  test a b x = x
