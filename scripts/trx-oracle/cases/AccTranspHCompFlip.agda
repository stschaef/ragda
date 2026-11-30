{-# OPTIONS --cubical #-}
-- A transport at the inductive equality of an `hcomp` there: trD's hcomp
-- clause puts the hcomp outside (`hcomp {i0} _ (transpX-_≡_ loop i0 refl)`),
-- so this runs the indexed family's hcomp clause and then trX-con, and
-- flips the fibre once.  (No closed term reaches trX-hcomp.)
module AccTranspHCompFlip where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

hc : base ≡ base
hc = hcomp {φ = i0} (λ _ → isOneEmpty) refl

along : base ≡ base
along = transp (λ i → base ≡ loop i) i0 hc

test : transport Flip along true ≡ false
test = refl
