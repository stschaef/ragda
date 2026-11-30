module AccMissingFieldEmptyDom where

data ⊥ : Set where

record Iso (A B : Set) : Set where
  field
    fun : A → B
    inv : B → A

open Iso

-- `inv` has no clause; its argument is of the empty type, so the missing
-- case `h .inv x` is an inferred absurd clause (Coverage.hs:169).
h : Iso ⊥ ⊥
fun h x = x
