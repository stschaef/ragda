module Main where

open import L

-- `unfolding` of an imported opaque name needs the imported module's
-- opaque blocks (`iOpaqueBlocks` / `iOpaqueNames`).  Without them the warm
-- run, whose L comes from an interface, warns UnfoldTransparentName and
-- rejects both proofs that the cold run accepts.
opaque
  unfolding f

  test : f ≡ 1
  test = refl

-- Transitively: unfolding h brings in h's block's unfolding set, which
-- contains f.
opaque
  unfolding h

  test2 : h ≡ 1
  test2 = refl
