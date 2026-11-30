-- test/Fail/Issue1913b's shape: the instance a nested import brings is not a
-- candidate after the module closes ([InstanceNoCandidate]).
module RejNestedImportInstance where

open import NestedImport.Ty

module _ where
  import NestedImport.Lib as L

  inside : D
  inside = L.x

! : ⦃ _ : D ⦄ → D
! ⦃ v ⦄ = v

outside : D
outside = !
