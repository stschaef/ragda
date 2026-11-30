-- Twin of AccRecBodyParams: with the module parameter and the field
-- swapped round, `g true` is the field, which is `false`.
module RejRecBodyParams where
open import Prelude0

module Outer (b : Bool) where
  record R (A : Set) (a : A) : Set where
    field
      f : Bool
    g : Bool → Bool
    g true  = b
    g false = f

open Outer

r : R false Nat zero
r = record { f = true }

w₁ : T (R.g r true)
w₁ = unit
