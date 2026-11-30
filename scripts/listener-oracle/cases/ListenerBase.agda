module ListenerBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

-- An extensionality class in the style of 1lab's `Extensional`: the second
-- index is an output, so a goal `C A _n` waits for the end-of-declaration
-- wake (`wakeupConstraints_` under `stInstanceHack`).
record C (A : Set) (n : Nat) : Set₁ where
  field
    R  : A → A → Set
    to : ∀ {x y} → R x y → x ≡ y
open C public

postulate
  funext : {A B : Set} {f g : A → B} → (∀ x → f x ≡ g x) → f ≡ g

instance
  C-default : {A : Set} → C A 0
  C-default .R = _≡_
  C-default .to p = p
  {-# INCOHERENT C-default #-}

  C-fun : {A B : Set} {n : Nat} ⦃ _ : C B n ⦄ → C (A → B) (suc n)
  C-fun ⦃ e ⦄ .R f g = ∀ x → e .R (f x) (g x)
  C-fun ⦃ e ⦄ .to h = funext λ x → e .to (h x)

ext : {A : Set} {n : Nat} ⦃ e : C A n ⦄ {x y : A} → e .R x y → x ≡ y
ext ⦃ e ⦄ = e .to

data Sing {B : Set} : B → Set where
  sing : (b : B) → Sing b

c : {B : Set} {b : B} → (Nat → Sing b) → Nat
c _ = 0

postulate
  f g : Nat → Nat
  h : (z x : Nat) → f x ≡ f x
