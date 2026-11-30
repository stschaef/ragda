-- What a nested import binds goes out of scope with the module:
-- L.x is not in scope after N closes ([NotInScope]).
module RejNestedImportQualified where

open import NestedImport.Ty

module N where
  import NestedImport.Lib as L

  y : D
  y = L.x

z : D
z = L.x
