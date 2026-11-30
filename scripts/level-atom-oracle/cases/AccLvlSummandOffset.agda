module AccLvlSummandOffset where

open import Agda.Primitive

-- Equal summands with a non-zero offset beside a neutral atom compare
-- equal (reallyUnLevelView gives lsuc b on both sides).
module _ (F : Level → Level) where
  test : (a b : Level) → Set (F a ⊔ lsuc b) → Set (lsuc b ⊔ F a)
  test a b x = x

  test2 : (a b : Level) → Set (F (a ⊔ b) ⊔ lsuc (lsuc b)) → Set (lsuc (lsuc b) ⊔ F (b ⊔ a))
  test2 a b x = x
