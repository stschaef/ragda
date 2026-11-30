-- RejIsEmptyLaterNonEmpty's twin: the IsEmpty constraint posted on `_A`
-- wakes once the second argument solves `_A := ⊥`, and is discharged.
module AccIsEmptyLaterEmpty where

data ⊥ : Set where

app : {A : Set} -> (A -> ⊥) -> A -> ⊥
app f x = f x

ok : ⊥ -> ⊥
ok x = app (λ { () }) x
