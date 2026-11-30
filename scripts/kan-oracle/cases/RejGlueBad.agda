{-# OPTIONS --cubical #-}
module RejGlueBad where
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
  -- "typechecking glue enforces this, e.g. you can not simply write
  --  glue-bad t s = glue t s" (Cubical.Core.Glue)
  glue-bad : (t : PartialP φ T) → A → Glue A Te
  glue-bad t s = glue t s
