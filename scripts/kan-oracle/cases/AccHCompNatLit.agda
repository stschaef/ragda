{-# OPTIONS --cubical #-}
module AccHCompNatLit where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Nat
postulate
  A : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
-- every face and the base the same literal: the literal (compData's lit case)
t : (φ : I) → hcomp {φ = φ} (λ _ _ → 3) 3 ≡ 3
t φ = refl
