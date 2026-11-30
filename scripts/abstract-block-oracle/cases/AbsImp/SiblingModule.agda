module AbsImp.SiblingModule where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

module M where
  abstract
    b : Bool
    b = true

-- An abstract block in a *different* module does not see M's body.
module N where
  abstract
    leak : M.b ≡ true
    leak = refl
