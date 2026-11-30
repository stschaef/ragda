-- Inside the nested module the imported instance is a candidate.
module AccNestedImportInstance where

open import NestedImport.Ty

! : ⦃ _ : D ⦄ → D
! ⦃ v ⦄ = v

module _ where
  import NestedImport.Lib as L

  inside : D
  inside = !
