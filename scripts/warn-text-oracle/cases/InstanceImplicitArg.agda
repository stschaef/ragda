module InstanceImplicitArg where

-- The twin of InstanceExplicitArg: the arguments are hidden or instance
-- arguments, so every instance is usable and nothing is warned about.
postulate
  X : Set
  instance _ : {A : Set} → X
  instance named : {A : Set} → X

record R (A : Set) : Set where
  instance constructor r
  field
    ⦃ a ⦄ : A
