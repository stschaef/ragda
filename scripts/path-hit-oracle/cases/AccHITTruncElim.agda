{-# OPTIONS --cubical #-}
module AccHITTruncElim where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} _ = x

-- propositional truncation and its eliminator into a proposition
data ∥_∥ (A : Set) : Set where
  ∣_∣ : A → ∥ A ∥
  squash : ∀ (x y : ∥ A ∥) → x ≡ y

elim : ∀ {A : Set} (P : Set) → ((x y : P) → x ≡ y) → (A → P) → ∥ A ∥ → P
elim P Pprop f ∣ x ∣          = f x
elim P Pprop f (squash x y i) = Pprop (elim P Pprop f x) (elim P Pprop f y) i

postulate
  A P : Set
  a : A
  f : A → P
  Pprop : (x y : P) → x ≡ y

t1 : elim P Pprop f ∣ a ∣ ≡ f a
t1 = refl

t2 : (i : I) → elim P Pprop f (squash ∣ a ∣ ∣ a ∣ i) ≡ Pprop (f a) (f a) i
t2 i = refl

t3 : elim P Pprop f (squash ∣ a ∣ ∣ a ∣ i0) ≡ f a
t3 = refl
