-- Matching on the constructor binds the irrelevant field as an irrelevant
-- variable; returning it is VariableIsIrrelevant.
module RejMatchIrrelevantVar where

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A

bad : {A : Set} → Squash A → A
bad (squash a) = a
