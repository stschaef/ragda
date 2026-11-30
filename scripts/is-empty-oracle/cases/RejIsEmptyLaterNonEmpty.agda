-- The absurd pattern is checked while its type is still the meta `_A`, so
-- `ensureEmptyType` answers DontKnow and posts an IsEmpty constraint
-- (Empty.hs:52).  The next argument, `zero`, solves `_A := Nat`; the
-- constraint wakes, `Nat` is not empty, and the clause is rejected.
-- Dropping the constraint instead would prove ⊥.
module RejIsEmptyLaterNonEmpty where

data ⊥ : Set where

data Nat : Set where
  zero : Nat

app : {A : Set} -> (A -> ⊥) -> A -> ⊥
app f x = f x

bad : ⊥
bad = app (λ { () }) zero
