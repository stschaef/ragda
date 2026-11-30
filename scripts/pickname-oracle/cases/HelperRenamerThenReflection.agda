-- Helper (not a row): imports a module that respells Nat (HelperRenamed)
-- BEFORE Agda.Builtin.Reflection, so that with a fresh primitive-library
-- cache the image of Agda.Builtin.Reflection is written by a run in which
-- Nat is already marked.  scripts/pickname-cache-oracle.sh runs it first.
module HelperRenamerThenReflection where
open import HelperRenamed
open import Agda.Builtin.Reflection

x : Name
x = quote f
