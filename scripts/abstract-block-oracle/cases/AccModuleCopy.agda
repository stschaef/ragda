module AccModuleCopy where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

module M (A : Set) where
  abstract
    b : Bool
    b = true

    ok : b ≡ true
    ok = refl

module N = M Bool

copied : N.b ≡ M.b Bool
copied = refl
