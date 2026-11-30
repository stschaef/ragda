{-# OPTIONS --cubical --rewriting #-}
-- is-refl (λ _ → x) ↦ true must not fire on a neutral path q: the
-- pattern variable x of the path's body may not depend on the interval
-- variable (NonLinMatch.hs PLam over IApply, reallyFree).
module RejPLamPathNotRefl where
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
  q : z ≡ z
{-# REWRITE is-refl-true #-}
t : is-refl q ≣ true
t = refl
