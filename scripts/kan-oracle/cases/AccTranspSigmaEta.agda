{-# OPTIONS --cubical #-}
module AccTranspSigmaEta where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
postulate
  A : Set
  a : A
  B : I → Set
  C : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
-- no projection in sight: the conversion checker must eta-expand the stuck transp (cubSkipOk)
open import Agda.Builtin.Sigma
t : (p : Σ (B i0) (λ _ → A)) →
    transp (λ i → Σ (B i) (λ _ → A)) i0 p ≡ (transp (λ i → B i) i0 (fst p) , transp (λ _ → A) i0 (snd p))
t p = refl
