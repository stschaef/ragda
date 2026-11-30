-- The alias a nested `import … as L` binds is private to N: `open N` does not
-- bring L into scope ([NotInScope]).
module RejNestedImportAfterOpen where

open import NestedImport.Ty

module N where
  import NestedImport.Lib as L

  y : D
  y = L.x

open N

z : D
z = L.x
