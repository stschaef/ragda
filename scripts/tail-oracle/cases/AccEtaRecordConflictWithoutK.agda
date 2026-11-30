{-# OPTIONS --cubical-compatible #-}
module AccEtaRecordConflictWithoutK where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

no : _≡_ {A = Σ Nat (λ _ → Nat)} (zero , 0) (suc zero , 1) → ⊥
no ()
