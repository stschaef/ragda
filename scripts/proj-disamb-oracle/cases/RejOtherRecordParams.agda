-- `AccOtherRecordParams`'s must-reject twin: the same overloaded `.snd`
-- (so the other record's candidate is still tried and dropped), but the
-- result is used at the wrong type.
module RejOtherRecordParams where

open import Agda.Primitive

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst

record Σω (A : Setω) (B : A → Setω) : Setω where
  field
    fst : A
    snd : B fst

open Σ
open Σω

test : ∀ {A : Set} {B : A → Set} (p : Σ A B) → A
test p = p .snd
