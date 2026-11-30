module AccImportStatic where
-- An import this build refuses (STATIC) that agda accepts: must stay 86,
-- never become the SolvedButOpenHoles rejection.
open import HelperStatic

z : Nat
z = idN 0
