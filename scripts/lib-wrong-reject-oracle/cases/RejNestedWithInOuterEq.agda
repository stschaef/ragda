-- Twin of AccNestedWithIn: in the nested `false` branch the outer equation
-- is `not a ≡ false`, so it does not inhabit `not a ≡ true`.
module RejNestedWithInOuterEq where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool

not : Bool → Bool
not true  = false
not false = true

t : (a b : Bool) → not a ≡ true
t a b with not a in e
... | true = e
... | false with not b in e′
...   | true = e
...   | false = e
