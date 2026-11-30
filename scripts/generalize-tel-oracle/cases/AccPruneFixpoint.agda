{-# OPTIONS --cubical #-}
module AccPruneFixpoint where
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path

private
  variable
    ℓ : Level
    A : Set ℓ

Fixpoint : (A → A) → Set _
Fixpoint {A = A} f = Σ A (λ x → f x ≡ x)

fixpoint : {f : A → A} → Fixpoint f → A
fixpoint = fst

fixpointPath : {f : A → A} → (p : Fixpoint f) → f (fixpoint p) ≡ fixpoint p
fixpointPath = snd
