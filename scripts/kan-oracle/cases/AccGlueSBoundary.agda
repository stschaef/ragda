{-# OPTIONS --cubical #-}
module AccGlueSBoundary where
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)
open import Agda.Builtin.Cubical.Glue using (_≃_ ; equivFun ; primGlue) renaming (prim^glue to glue)

postulate
  ℓ ℓ' : Level

Glue : (A : Set ℓ) {φ : I} → (Te : Partial φ (Σ (Set ℓ') (λ T → T ≃ A))) → Set ℓ'
Glue A Te = primGlue A (λ x → Te x .fst) (λ x → Te x .snd)

module GluePrims (A : Set ℓ) {φ : I} (Te : Partial φ (Σ (Set ℓ') (λ T → T ≃ A))) where
  T : Partial φ (Set ℓ')
  T φ1 = Te φ1 .fst
  e : PartialP φ (λ φ → T φ ≃ A)
  e φ1 = Te φ1 .snd

  coeT→G : ∀ (t : PartialP φ T) → Partial φ (Glue A Te)
  coeT→G t (φ = i1) = t itIsOne

  trans-e : ∀ (t : PartialP φ T) → Partial φ A
  trans-e t ϕ1 = equivFun (e ϕ1) (t ϕ1)
  -- Cubical.Core.Glue's glue-S: glue's equivalence argument is an implicit
  -- meta over a finite (IsOne) domain, solved by the expected type, and the
  -- boundary check on its last argument then succeeds
  glue-S : ∀ (t : PartialP φ T) → Sub A φ (trans-e t) → Sub (Glue A Te) φ (coeT→G t)
  glue-S t s = inS (glue t (outS s))
