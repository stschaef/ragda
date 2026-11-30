-- Helper for nested-import-oracle: a module with an import inside a nested
-- module, which uses Lib's instance there.  Checked as part of an import
-- cone, not as the top-level file.
module NestedImport.Mid where

open import NestedImport.Ty

! : ⦃ _ : D ⦄ → D
! ⦃ v ⦄ = v

module Inner where
  import NestedImport.Lib as L

  inside : D
  inside = !
