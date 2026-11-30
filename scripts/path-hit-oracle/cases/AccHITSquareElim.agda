{-# OPTIONS --cubical #-}
module AccHITSquareElim where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} _ = x

data T : Set where
  pt : T
  p  : pt ≡ pt
  sq : PathP (λ i → p i ≡ p i) p p

-- the confluent version of R3: agrees on all four sides
f : T → T
f pt = pt
f (p i) = p i
f (sq i j) = sq i j

t : (i j : I) → f (sq i j) ≡ sq i j
t i j = refl

t0 : (i : I) → f (sq i i0) ≡ p i
t0 i = refl
