module ShadowsNothing where

-- The twin: a record constructor that cannot be matched on is not
-- shadowed (issue #6829), nor is a constructor of another type.
module A where
  data C : Set where
    x : C
    c : C → C

  record B : Set where
    constructor y; no-eta-equality

  data D : Set where
    d : D

open A using (C; c; B; D)

g : B → D → D
g y x = x
