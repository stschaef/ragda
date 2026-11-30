module RejNonCovImportStuck where
open import Agda.Builtin.Bool
open import HelperNonCov
-- The missing case is stuck for an importer too.
x : F false
x = tt
