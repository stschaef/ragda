module Lib.OpqUnfold where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Lib.Opq

opaque
  unfolding b

  p : b ≡ true
  p = refl
