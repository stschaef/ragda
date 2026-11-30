-- ... and again the alias is not filtered by it.
module AccOpenImportAsUsingQualified where
open import AsLib as L using (A; foo)
q : A
q = L.bar
