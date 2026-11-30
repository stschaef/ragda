-- The import's open `X` is a constant to the importer: `X ≡ Nat` cannot be
-- proved by solving it, so agda rejects.  Excusing the import's open meta
-- must not excuse the constraint this module leaves on it.
module RejImportAllowedUnsolvedUsed where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import MetaSolveImports.Allowed

test : X ≡ Nat
test = refl
