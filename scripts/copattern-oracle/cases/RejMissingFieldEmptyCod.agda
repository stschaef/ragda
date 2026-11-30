module RejMissingFieldEmptyCod where

data ⊥ : Set where
data Bool : Set where true false : Bool

record Iso (A B : Set) : Set where
  field
    fun : A → B
    inv : B → A

open Iso

-- `inv : Bool → ⊥`: the empty type is the *codomain*, not an argument, so
-- the missing case `h .inv b` is genuinely missing.
h : Iso ⊥ Bool
fun h ()

boom : ⊥
boom = inv h true
