module AccTwoBlocksSameModule where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  b : Bool
  b = true

-- A second abstract block in the same module sees the first one's body.
abstract
  later : b ≡ true
  later = refl
