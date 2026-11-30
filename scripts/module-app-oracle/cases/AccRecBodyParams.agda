-- A record body definition in a parameterised module, using an enclosing
-- module parameter, a record parameter and a field: the section is
-- {b} {A} (r : R A), every one of them hidden except r.
module AccRecBodyParams where
open import Prelude0

module Outer (b : Bool) where
  record R (A : Set) (a : A) : Set where
    field
      f : Bool
    g : Bool → Bool
    g true  = b
    g false = f

open Outer

r : R true Nat zero
r = record { f = false }

w₁ : T (R.g r true)
w₁ = unit

w₂ : R.g r false ≡ false
w₂ = refl
