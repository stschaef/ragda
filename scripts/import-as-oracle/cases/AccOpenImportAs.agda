-- `open import M as L` opens *and* aliases: the unqualified name is in scope.
module AccOpenImportAs where
open import AsLib as L
q : A
q = foo
