module RejAbsurdOutside where

open import Agda.Builtin.Bool

abstract
  data Empty : Set where

-- Emptiness of an abstract type is not visible outside the block.
elim : Empty → Bool
elim ()
