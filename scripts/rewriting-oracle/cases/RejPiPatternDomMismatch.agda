{-# OPTIONS --rewriting #-}
-- F (A → A) ↦ U is non-linear in A: on N → M the domain binds A := N and
-- the codomain M must then equal it, so the rule does not fire.
module RejPiPatternDomMismatch where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N M U : Set
  F : Set → Set
  r : (A : Set) → F (A → A) ≡ U
{-# REWRITE r #-}
t : F (N → M) ≡ U
t = refl
