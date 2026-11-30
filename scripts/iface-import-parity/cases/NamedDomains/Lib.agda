module Lib where

open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit

-- A named domain of the FromNat shape: `∀ n → {{_ : C n}} → A`.
record Num (A : Set) : Set₁ where
  field
    Ok   : Nat → Set
    from : ∀ n → {{_ : Ok n}} → A
open Num {{...}} public

instance
  NumNat : Num Nat
  NumNat = record { Ok = λ _ → ⊤ ; from = λ n → n }

-- Named hidden arguments, which an importer passes by name.
pick : {x : Nat} {y : Nat} → Nat
pick {x} {y} = x - y

-- Skipping a named argument by name: `{u}` is eta-solved.
skip : {u : ⊤} {y : Nat} → Nat
skip {y = y} = y

-- Agda.Builtin.FromNat's own named domain, instantiated: numeric literals
-- in Main go through it.
instance
  NumberNat : Number Nat
  NumberNat = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

instance
  unit : ⊤
  unit = tt
