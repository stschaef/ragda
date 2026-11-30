-- A module of the import cone (NestedImport.Mid) imports inside a nested
-- module and uses the instance there; importing it is fine.
module AccNestedImportInCone where

open import NestedImport.Ty
open import NestedImport.Mid

z : D
z = Inner.inside
