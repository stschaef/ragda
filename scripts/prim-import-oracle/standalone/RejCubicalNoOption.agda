-- `Agda.Primitive.Cubical` declares `--cubical=no-glue` in its own header, and
-- `--cubical` is infective, so importing it from a file that does not enable
-- one is `[CoInfectiveImport]` -- measured against `agda` 2.9.0, which exits
-- 42.  This build refuses the import outright, which reaches the same verdict.
module RejCubicalNoOption where

open import Agda.Primitive.Cubical
