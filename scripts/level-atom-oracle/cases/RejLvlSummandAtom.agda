module RejLvlSummandAtom where

open import Agda.Primitive

-- Same offsets, different atoms: F a and F b are not equal.
module _ (F : Level → Level) where
  test : (a b : Level) → Set (F a ⊔ lsuc b) → Set (F b ⊔ lsuc b)
  test a b x = x
