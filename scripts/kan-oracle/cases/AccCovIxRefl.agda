{-# OPTIONS --cubical-compatible #-}
module AccCovIxRefl where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
-- matching refl, an indexed family of its own
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
