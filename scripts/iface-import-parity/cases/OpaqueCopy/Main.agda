module Main where

-- test/Succeed/Issue6972{a,b,c}: `unfolding B` names a module-application
-- copy of A's opaque B.  The copy is C's (`open import A X public` inside
-- C) and the importer's own copy (`open import C Set`); the block is found
-- through the original.  Needs A's opaque blocks and names in A's interface
-- (and the copies' association, `addBackcopy`).
open import Agda.Builtin.Equality

open import C Set

opaque
  unfolding B

  _ : B ≡ Set
  _ = refl
