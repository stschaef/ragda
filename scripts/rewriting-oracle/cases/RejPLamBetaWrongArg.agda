{-# OPTIONS --rewriting #-}
-- app (lam b) a ↦ b a, where b is matched as PVar b [x] and abstracted back
-- over x (teleLam): with g x y the reduct is g z y, never g y z.
module RejPLamBetaWrongArg where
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
t : (g : N → N → N) (y : N) → app {N} {λ _ → N} (lam (λ x → g x y)) z ≡ g y z
t g y = refl
