{-# OPTIONS --cubical-compatible #-}
module RejEtaRecordStuckWithoutK where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where

record Σ (A : Set₁) (B : A → Set) : Set₁ where
  constructor _,_
  field
    fst : A
    snd : B fst

no : _≡_ {A = Σ Set (λ X → X)} (Nat , 0) (Nat , 1) → ⊥
no ()
