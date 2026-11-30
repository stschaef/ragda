{-# OPTIONS --cubical #-}
module AccIsContrFiber where

open import Agda.Primitive
open import Agda.Primitive.Cubical public
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Sigma public

isContr : ∀ {ℓ} → Set ℓ → Set ℓ
isContr A = Σ A \ x → (∀ y → x ≡ y)

fiber : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) (y : B) → Set (ℓ ⊔ ℓ')
fiber {A = A} f y = Σ A \ x → f x ≡ y

record isEquiv {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) : Set (ℓ ⊔ ℓ') where
  no-eta-equality
  field
    equiv-proof : (y : B) → isContr (fiber f y)

open isEquiv public

t1 : ∀ {ℓ} (A : Set ℓ) (y : A) → isContr (fiber (λ (x : A) → x) y)
t1 A y = ((y , λ _ → y) , λ z i → z .snd (primINeg i)
  , λ j → z .snd (primIMax (primINeg i) j))

t2 : (A : Set) (y : A) → isContr (fiber (λ (x : A) → x) y)
t2 A y = ((y , λ _ → y) , λ z i → z .snd (primINeg i)
  , λ j → z .snd (primIMax (primINeg i) j))

idIsEquiv : ∀ {ℓ} (A : Set ℓ) → isEquiv (λ (x : A) → x)
equiv-proof (idIsEquiv A) y =
  ((y , λ _ → y) , λ z i → z .snd (primINeg i)
  , λ j → z .snd (primIMax (primINeg i) j))
