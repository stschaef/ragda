module RejTypeSigInsideBlock where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- Issue #418: the *type* of an abstract definition is checked in concrete
-- mode, even inside the block, so it cannot depend on a sibling's body.
abstract
  b : Bool
  b = true

  P : b ≡ true → Set
  P _ = Bool

  x : P refl
  x = true
