{-# OPTIONS --cubical --rewriting #-}
-- The twin of AccPLamPath with the wrong right-hand side.
module RejPLamPathWrong where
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
t' : is-refl {N} (λ _ → s z) ≣ false
t' = refl
