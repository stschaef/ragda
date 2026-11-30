-- A constructor's domain sort `Set l` does not fit in `Set l`.
module RejDataSize where

open import Agda.Primitive

data D (l : Level) : Set l where
  c : (A : Set l) → D l
