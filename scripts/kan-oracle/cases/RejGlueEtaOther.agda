{-# OPTIONS --cubical #-}
module RejGlueEtaOther where
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)
open import Agda.Builtin.Cubical.Glue using (_≃_ ; equivFun ; primGlue ; prim^unglue) renaming (prim^glue to glue)

postulate
  ℓ : Level
  A : Set ℓ

Glue : {φ : I} → (Te : Partial φ (Σ (Set ℓ) (λ T → T ≃ A))) → Set ℓ
Glue Te = primGlue A (λ x → Te x .fst) (λ x → Te x .snd)

unglue : (φ : I) {T : Partial φ (Set ℓ)} {e : PartialP φ (λ o → T o ≃ A)} → primGlue A T e → A
unglue φ = prim^unglue {φ = φ}
-- ... but two elements whose ungluings differ are not equal
t : (φ : I) (Te : Partial φ (Σ (Set ℓ) (λ T → T ≃ A))) (x y : Glue Te) → x ≡ y
t φ Te x y = λ _ → x
