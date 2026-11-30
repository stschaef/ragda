{-# OPTIONS --cubical-compatible #-}
module IndexedAbsurd where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where

data Even : Nat → Set where
  ez : Even zero
  es : ∀ {n} → Even n → Even (suc (suc n))

no1 : Even 1 → ⊥
no1 ()

no3 : Even 3 → ⊥
no3 (es ())
