-- Twin of AccNestedWithIn: in the nested clause the outer equation is
-- `not a ≡ false` and the inner one `not b ≡ true`; swapping them is a
-- type error.
module RejNestedWithInSwap where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool

not : Bool → Bool
not true  = false
not false = true

data Case (a b : Bool) : Set where
  left  : not a ≡ true → Case a b
  mid   : not a ≡ false → not b ≡ true → Case a b
  right : not a ≡ false → not b ≡ false → Case a b

t₂ : (a b : Bool) → Case a b
t₂ a b with not a in e
... | true = left e
... | false with not b in e′
...   | true = mid e′ e
...   | false = right e e′
