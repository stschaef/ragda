-- An import inside a nested module is usable inside that module.
module AccNestedImportInside where

open import NestedImport.Ty

module N where
  import NestedImport.Lib as L

  y : D
  y = L.x

z : D
z = N.y
