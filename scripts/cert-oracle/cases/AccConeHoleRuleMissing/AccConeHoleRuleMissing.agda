{-# OPTIONS --rewriting #-}
module AccConeHoleRuleMissing where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import HoleLib

-- agda accepts by the imported rule `fz`.  This build refused the pragma
-- that declares it, so `refl` fails here with [UnequalTerms] -- the hole's
-- error, not agda's.  ragda must say 86, not 42.
t : f zero ≡ zero
t = refl
