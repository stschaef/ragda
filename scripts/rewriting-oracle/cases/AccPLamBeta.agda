{-# OPTIONS --rewriting #-}
-- A pattern at a function type is a pattern lambda (PLam): app (lam b) a ↦ b a,
-- with b bound as PVar b [x] under the lambda (Succeed/Issue4048's rule).
module AccPLamBeta where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  Π : (A : Set) (B : A → Set) → Set
  lam : {A : Set} {B : A → Set} (b : (a : A) → B a) → Π A B
  app : {A : Set} {B : A → Set} (f : Π A B) (a : A) → B a
  Π-β : {A : Set} {B : A → Set} (b : (a : A) → B a) (a : A) → app (lam b) a ≡ b a
{-# REWRITE Π-β #-}
data N : Set where
  z : N
  s : N → N
t : app {N} {λ _ → N} (lam s) z ≡ s z
t = refl
t' : (g : N → N → N) (y : N) → app {N} {λ _ → N} (lam (λ x → g x y)) z ≡ g z y
t' g y = refl
