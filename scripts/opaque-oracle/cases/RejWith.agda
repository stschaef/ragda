module RejWith where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

opaque
  not : Bool → Bool
  not b with b
  ... | true  = false
  ... | false = true

leak : not true ≡ false
leak = refl
