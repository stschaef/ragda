-- Agda.Builtin.FromNat's Number, without its DISPLAY pragma, plus a Fin-like
-- type whose instance constrains the literal to be below a bound.
module LitOv.Number where
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record Number {a} (A : Set a) : Set (lsuc a) where
  field
    Constraint : Nat → Set a
    fromNat : ∀ n → {{_ : Constraint n}} → A

open Number {{...}} public using (fromNat)

{-# BUILTIN FROMNAT fromNat #-}

record ⊤ : Set where
  constructor tt

data ⊥ : Set where

IsTrue : Bool → Set
IsTrue true  = ⊤
IsTrue false = ⊥

record Small : Set where
  constructor mk
  field val : Nat

instance
  top : ⊤
  top = tt

  NumberNat : Number Nat
  NumberNat = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

  NumberSmall : Number Small
  NumberSmall = record { Constraint = λ n → IsTrue (n < 10) ; fromNat = λ n → mk n }
