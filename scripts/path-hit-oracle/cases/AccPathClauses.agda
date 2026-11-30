{-# OPTIONS --cubical #-}
module AccPathClauses where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym p i = p (~ i)

cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

funExt : {A B : Set} {f g : A → B} → ((x : A) → f x ≡ g x) → f ≡ g
funExt h i x = h x i

sq : {A : Set} {x y : A} (p : x ≡ y) → PathP (λ i → p i ≡ y) p refl
sq p i j = p (i ∨ j)

plus0 : (n : Nat) → n + 0 ≡ n
plus0 zero = refl
plus0 (suc n) i = suc (plus0 n i)

symsym : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
symsym p = refl
