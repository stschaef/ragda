module ShadowsConstructor where

-- A user-written pattern variable named like a constructor of its type:
-- PatternShadowsConstructor (noShadowingOfConstructors, Rules/LHS.hs:329)
-- at the variable, under `when checking the clause left hand side`.
-- (test/Succeed/PatternShadowsConstructor, Issue6325-4.)
module A where
  data C : Set where
    x : C
    c : C → C

  record B : Set where
    constructor y; no-eta-equality; pattern

open A using (C; c; B)

f : C → C
f (c x) = c x
f w = w

g : B → C → C
g y z@x = z
