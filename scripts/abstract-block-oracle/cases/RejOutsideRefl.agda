module RejOutsideRefl where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  Answer : Set
  Answer = Bool

-- Outside the block it does not.
unfold : Answer ≡ Bool
unfold = refl
