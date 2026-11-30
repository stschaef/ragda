module RejModuleCopyLeak where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

module M (A : Set) where
  abstract
    b : Bool
    b = true

module N = M Bool

leak : N.b ≡ true
leak = refl
