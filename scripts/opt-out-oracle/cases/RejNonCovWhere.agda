module RejNonCovWhere where
open import Agda.Builtin.Bool
-- A where block is its own mutual declaration: the pragma does not reach it.
{-# NON_COVERING #-}
f : Bool → Bool
f true = go true
  where
  go : Bool → Bool
  go true = false
