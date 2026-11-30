module AccNonCovMutual where
open import Agda.Builtin.Bool
-- In front of a mutual block the pragma covers every member.
{-# NON_COVERING #-}
mutual
  f : Bool → Bool
  f true = true
  g : Bool → Bool
  g true = true
