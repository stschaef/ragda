module RejSplitOutside where

open import Agda.Builtin.Bool

abstract
  data B : Set where
    x y : B

-- SplitOnAbstract / AbstractConstructorNotInScope.
f : B → Bool
f x = true
f y = false
