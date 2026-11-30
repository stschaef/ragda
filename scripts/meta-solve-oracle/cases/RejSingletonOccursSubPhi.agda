{-# OPTIONS --cubical #-}
-- Twin of AccSingletonOccursSub: the face is a variable, not i1, so
-- `Sub Nat φ (λ _ → 42)` is not a singleton (isSingletonType's `OTerm`
-- arm blocks) and `X ≡ F z` stays unsolved in agda.  Treating every `Sub`
-- as a singleton makes this a wrong accept.
module RejSingletonOccursSubPhi where

open import Agda.Builtin.Cubical.Sub
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat

refl : ∀ {l} {A : Set l} {x : A} → PathP (λ i → A) x x
refl {x = x} i = x

test : (φ : I) (F : Sub Nat φ (λ _ → 42) → Set) →
  let X : Set
      X = _
  in (z : Sub Nat φ (λ _ → 42)) → PathP (λ i → Set) X (F z)
test φ F z = refl
