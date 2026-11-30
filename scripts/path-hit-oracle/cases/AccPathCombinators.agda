{-# OPTIONS --cubical #-}
module AccPathCombinators where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMin to _∧_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym p = λ i → p (~ i)

cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p = λ i → f (p i)

funExt : {A B : Set} {f g : A → B} → ((x : A) → f x ≡ g x) → f ≡ g
funExt h = λ i x → h x i

symsym : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
symsym p = refl

congid : {A : Set} {x y : A} (p : x ≡ y) → cong (λ z → z) p ≡ p
congid p = refl

plus0 : (n : Nat) → n + 0 ≡ n
plus0 zero = refl
plus0 (suc n) = cong suc (plus0 n)

sq : {A : Set} {x y : A} (p : x ≡ y) → PathP (λ i → p i ≡ y) p refl
sq p = λ i j → p (i ∨ j)

ends : {A : Set} {x y : A} (p : x ≡ y) → p i0 ≡ x
ends p = refl
