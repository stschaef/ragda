-- An INLINE function is not translated (RecordPatterns.hs:167).
module AccInline where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dupI : Nat → Nat × Nat
dupI x = record { fst = x ; snd = x }
{-# INLINE dupI #-}

t : (x : Nat) → dupI x ≡ (x , x)
t x = refl

t₁ : (x : Nat) → fst (dupI x) ≡ x
t₁ x = refl
