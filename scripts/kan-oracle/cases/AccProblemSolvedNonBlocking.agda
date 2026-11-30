{-# OPTIONS --cubical #-}
module AccProblemSolvedNonBlocking where
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue using (_≃_ ; primGlue ; prim^unglue)

fiber : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) (y : B) → Set (ℓ ⊔ ℓ')
fiber {A = A} f y = Σ A (λ x → f x ≡ y)

Glue : ∀ {ℓ ℓ'} (A : Set ℓ) {φ : I} → (Te : Partial φ (Σ (Set ℓ') (λ T → T ≃ A))) → Set ℓ'
Glue A Te = primGlue A (λ x → Te x .fst) (λ x → Te x .snd)

unglue : ∀ {ℓ ℓ'} {A : Set ℓ} (φ : I) {T : Partial φ (Set ℓ')}
         {e : PartialP φ (λ o → T o ≃ A)} → primGlue A T e → A
unglue φ = prim^unglue {φ = φ}

t7 : ∀ {ℓ} (A : Set ℓ) (φ : I) (f : PartialP φ (λ o → Σ (Set ℓ) (λ T → T ≃ A))) (b : A) →
     fiber {A = Glue A f} (unglue φ) b → fiber {A = Glue A f} (unglue φ) b
-- the annotation's level meta is left as a non-blocking LevelCmp, which must not
-- keep the annotated binder blocked (isProblemSolved, Monad/Constraints.hs:47)
t7 A φ f b = λ (v : fiber (unglue φ) b) → v
