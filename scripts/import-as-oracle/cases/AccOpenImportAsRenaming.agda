module AccOpenImportAsRenaming where
open import AsLib as L renaming (foo to foo')
q : A
q = foo'
