-- `open import … public` inside a nested module re-exports: `open N` brings x.
module AccNestedImportPublic where

open import NestedImport.Ty

module N where
  open import NestedImport.Lib public using (x)

open N

z : D
z = x
