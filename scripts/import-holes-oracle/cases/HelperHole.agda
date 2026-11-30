module HelperHole where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

test : zero ≡ {!!}
test = refl
