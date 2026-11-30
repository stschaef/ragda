-- no flag
module RejLossyOff where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
test : 3 + 4 ≡ _ + _
test = refl
