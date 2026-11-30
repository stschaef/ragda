module RejMissingFieldInhabitedDom where

data ⊥ : Set where
data Bool : Set where true false : Bool

record Iso (A B : Set) : Set where
  field
    fun : A → B
    inv : B → A

open Iso

-- `inv : (⊥ → Bool) → ⊥` has an inhabited domain: the missing case is not
-- absurd, and `inv h (λ ())` would be a closed proof of ⊥.
h : Iso ⊥ (⊥ → Bool)
fun h x ()

boom : ⊥
boom = inv h (λ ())
