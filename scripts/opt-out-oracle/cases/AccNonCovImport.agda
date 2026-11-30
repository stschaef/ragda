module AccNonCovImport where
open import Agda.Builtin.Bool
open import HelperNonCov
-- The importer may use the covered case.
x : F true
x = tt
