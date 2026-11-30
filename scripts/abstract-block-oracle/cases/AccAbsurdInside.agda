module AccAbsurdInside where

open import Agda.Builtin.Bool

abstract
  data Empty : Set where

  elim : Empty → Bool
  elim ()
