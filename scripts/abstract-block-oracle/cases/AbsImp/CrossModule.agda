module AbsImp.CrossModule where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import AbsImp.Secret

-- An abstract block in another top-level module does not see Secret's body.
abstract
  leak : b ≡ true
  leak = refl
