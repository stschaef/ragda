-- Helper for nested-import-oracle: only the type, so that importing it does
-- not bring Lib's instance into scope.
module NestedImport.Ty where

open import NestedImport.Lib public using (D; d)
