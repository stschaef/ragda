{-# OPTIONS --type-in-type #-}
module AccAllLevelsEqual where
open import Agda.Primitive
data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x
level0≡1 : lzero ≡ lsuc lzero
level0≡1 = refl
