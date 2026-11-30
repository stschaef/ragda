{-# OPTIONS --cubical #-}
module RejGlueTranspConst where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Sigma
postulate
  A B : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
idEquiv : (X : Set) → X ≃ X
idEquiv X = (λ x → x) , idIsEquiv
  where
  idIsEquiv : isEquiv (λ (x : X) → x)
  equiv-proof idIsEquiv y = (y , refl) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j)
Glue : (Y : Set) {φ : I} → Partial φ (Σ Set (λ T → T ≃ Y)) → Set
Glue Y Te = primGlue Y (λ o → fst (Te o)) (λ o → snd (Te o))
ua : {X Y : Set} → X ≃ Y → X ≡ Y
ua {X} {Y} e i = Glue Y (λ { (i = i0) → (X , e) ; (i = i1) → (Y , idEquiv Y) })
-- transport along a Glue family is not the identity on the underlying element
t : (e : A ≃ A) (x : A) → transp (λ i → ua e i) i0 x ≡ transp (λ _ → A) i0 x
t e x = refl
