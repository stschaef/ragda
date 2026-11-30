{-# OPTIONS --cubical -WnoUnsupportedIndexedMatch #-}
module RejTrXConUsableBlocked where

open import Agda.Primitive
open import Agda.Builtin.Equality

-- The counterpart of AccTrXConUsableBlocked: nothing ever fixes the type
-- the ambiguous `var` is at, so the usability constraint of the generated
-- transpX clause (and the constructor's own) stays unsolved.

data ⊥ : Set where

data _⊎_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

postulate V : Set

data Tok : Set where
  var : V → Tok

data Other : Set where
  var : V → Other

on : (v w : V) → (v ≡ w) ⊎ ((v ≡ w) → ⊥)
   → (var v ≡ var w) ⊎ ((var v ≡ var w) → ⊥)
on v w (inl refl) = inl refl
on v w (inr ne) = inr λ where refl → ne refl
