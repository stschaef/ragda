{-# OPTIONS --cubical #-}
module AccHITDefinitions where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Susp (A : Set) : Set where
  north south : Susp A
  merid : A → north ≡ south

data ∥_∥ (A : Set) : Set where
  ∣_∣ : A → ∥ A ∥
  squash : ∀ (x y : ∥ A ∥) → x ≡ y

l0 : loop i0 ≡ base
l0 i = base

m1 : {A : Set} (a : A) → merid a i1 ≡ south
m1 a i = south

sq : {A : Set} (x : ∥ A ∥) (y : ∥ A ∥) → squash x y i0 ≡ x
sq x y i = x

lp : base ≡ base
lp = loop

lp2 : base ≡ base
lp2 i = loop (~ i)
