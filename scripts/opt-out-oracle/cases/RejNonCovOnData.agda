module RejNonCovOnData where
open import Agda.Builtin.Bool
-- InvalidCoverageCheckPragma: in front of a data type it covers nothing.
{-# NON_COVERING #-}
data D : Set where
  c : D
f : Bool → Bool
f true = true
