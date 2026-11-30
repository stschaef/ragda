module RejLvlImageUnderF where

open import Agda.Primitive

-- AccLvlImageUnderF with the wrong level under F.
module _ (F : Level → Level) where
  postulate
    image : {u v : Level} {X : Set u} {Y : Set v} → (X → Y) → Set (F (u ⊔ v) ⊔ v)

  test : (a b : Level) (X : Set a) (Y : Set (a ⊔ lsuc b)) (f : X → Y)
       → Set (F (a ⊔ b) ⊔ a ⊔ lsuc b)
  test a b X Y f = image f
