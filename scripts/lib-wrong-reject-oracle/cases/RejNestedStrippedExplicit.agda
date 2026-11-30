-- Twin of AccNestedStrippedExplicit: two with-functions deep the repeated
-- parent pattern is `zero`, which does not match the parent's `suc n`.
module RejNestedStrippedExplicit where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

not : Bool → Bool
not true = false
not false = true

+zero : ∀ n → n + 0 ≡ n
+zero zero = refl
+zero (suc n) rewrite +zero n = refl

t : Nat → Bool → Nat
t zero b = 0
t (suc n) b rewrite +zero n with not b
t (suc n) b | x with x
t zero b | x | true = 0
t (suc n) b | x | false = suc n
