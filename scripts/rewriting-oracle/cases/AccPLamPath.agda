{-# OPTIONS --cubical --rewriting #-}
-- A pattern at a path type is a pattern lambda over the interval:
-- is-refl refl ↦ true, refl's body being PVar x [] (Succeed/HigherOrderPathRewriting).
module AccPLamPath where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality renaming (_≡_ to _≣_)
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  is-refl : ∀ {A : Set} {x : A} → x ≡ x → Bool
  is-refl-true : ∀ {A : Set} {x : A} → is-refl {A} {x} (λ _ → x) ≣ true
{-# REWRITE is-refl-true #-}
t : ∀ {x} → is-refl {N} {x} (λ _ → x) ≣ true
t = refl
t' : is-refl {N} (λ _ → s z) ≣ true
t' = refl
