-- A renamed name is gone under its old spelling.
module RejOpenImportAsRenamingOld where
open import AsLib as L renaming (foo to foo')
q : A
q = foo
