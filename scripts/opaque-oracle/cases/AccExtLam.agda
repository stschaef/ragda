module AccExtLam where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

opaque
  not : Bool → Bool
  not = λ { true → false ; false → true }

  ok : not true ≡ false
  ok = refl
