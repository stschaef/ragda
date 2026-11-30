module AccLvlImageUnderF where

open import Agda.Primitive

-- TypeTopology Quotient.Large-Variation: the result type mentions the
-- implicit levels under a neutral F, so comparing it with the expected type
-- before the arguments fix the levels must postpone, not fail.
module _ (F : Level → Level) where
  postulate
    image : {u v : Level} {X : Set u} {Y : Set v} → (X → Y) → Set (F (u ⊔ v) ⊔ v)

  test : (a b : Level) (X : Set a) (Y : Set (a ⊔ lsuc b)) (f : X → Y)
       → Set (F (a ⊔ lsuc b) ⊔ a ⊔ lsuc b)
  test a b X Y f = image f
