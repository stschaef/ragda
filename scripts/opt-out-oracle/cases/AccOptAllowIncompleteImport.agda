module AccOptAllowIncompleteImport where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import HelperAllowIncomplete
-- The imported module carries the option; this one does not need it.
_ : h zero ≡ zero
_ = refl
x : H true
x = tt
