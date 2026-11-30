module AccUselessPublicModuleStillDefined where

open import WAUselessPublic

-- The module macro still defines C, and the opened import is reexported.
x : C.Bool
x = C.true

n : Nat
n = zero
