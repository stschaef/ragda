-- Twin of AccNestedStripped: two with-functions deep, the outer `in`
-- equation is `not a ≡ false`, so it does not prove `not a ≡ true`.
module RejNestedStrippedEq where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool

not : Bool → Bool
not true = false
not false = true

g : (a b : Bool) → not a ≡ true
g a b with not a in e
... | true rewrite e = refl
... | false with not b in e′
...   | true rewrite e′ = e
...   | false rewrite e′ = e
