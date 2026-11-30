-- The IsEmpty constraint on `_A` is posted and nothing ever solves `_A`:
-- the constraint (and the meta) are left over, and the module is rejected.
module RejIsEmptyMetaNeverSolved where

data ⊥ : Set where

app : {A : Set} -> (A -> ⊥) -> A -> ⊥
app f x = f x

bad : ⊥
bad = app (λ { () }) _
