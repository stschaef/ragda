module RejExtLam where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

opaque
  not : Bool → Bool
  not = λ { true → false ; false → true }

leak : not true ≡ false
leak = refl
