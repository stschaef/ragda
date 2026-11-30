module RejOptAllowIncompleteImportStuck where
open import Agda.Builtin.Bool
open import HelperAllowIncomplete
-- The missing case is stuck for an importer too.
x : H false
x = tt
