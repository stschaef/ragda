{-# OPTIONS --cubical --two-level #-}
module RejSubOutWrongValue where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

postulate
  A : Set
  P : A → Set
  w : A
  C : (φ : I) (x : Sub A φ (λ _ → w)) → Set
  q : (φ : I) (x : Sub A φ (λ _ → w)) → P (outS x) → C φ x → Set
  w2 : A
  r : P w2
  c : (φ : I) → C φ (inS w)

test : I → Set
test φ = q φ _ r (c φ)
