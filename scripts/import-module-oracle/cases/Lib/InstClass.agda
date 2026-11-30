module Lib.InstClass where

open import Agda.Builtin.Bool

record Default (A : Set) : Set where
  field default : A

open Default ⦃ … ⦄ public
