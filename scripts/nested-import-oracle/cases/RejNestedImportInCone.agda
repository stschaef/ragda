-- Mid's nested import of Lib does not make Lib's instance a candidate here:
-- Lib is in the signature but nowhere in this file's scope
-- ([InstanceNoCandidate]).
module RejNestedImportInCone where

open import NestedImport.Ty
open import NestedImport.Mid

z : D
z = !
