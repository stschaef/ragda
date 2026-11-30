module InstanceExplicitArg where

-- InstanceWithExplicitArg: an instance whose type has a visible argument is
-- never a candidate.  Raised at the name of a postulate (no frame) and at
-- the `instance` keyword of a record constructor (under `CheckRecDef`).
postulate
  X : Set
  instance _ : Set → X
  instance named : Set → X

record R (A : Set) : Set where
  instance constructor r
  field
    a : A
