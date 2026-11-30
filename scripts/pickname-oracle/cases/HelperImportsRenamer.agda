-- Helper (not a row): checks, and has an IMPORT (HelperRenamed) that respells
-- Nat.  scripts/pickname-cache-oracle.sh runs it first against a fresh
-- primitive-library cache.
module HelperImportsRenamer where
open import Agda.Builtin.Nat
open import HelperRenamed

x : Nat
x = f 1
