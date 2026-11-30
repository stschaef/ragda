-- Twin of AccNestedWithIn: `t₁ true false` takes the inner `true` branch
-- (`not false`), so it is 1, not 2.
module RejNestedWithInValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

not : Bool → Bool
not true  = false
not false = true

t₁ : Bool → Bool → Nat
t₁ a b with not a in e
... | true = 0
... | false with not b
...   | true = 1
...   | false = 2

c₁ : t₁ true false ≡ 2
c₁ = refl
