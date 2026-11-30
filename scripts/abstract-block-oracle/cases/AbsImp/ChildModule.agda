module AbsImp.ChildModule where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  b : Bool
  b = true

-- An abstract block in a child module sees its parent's abstract bodies.
module Child where
  abstract
    ok : b ≡ true
    ok = refl
