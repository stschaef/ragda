-- Twin of AccNestedStrippedExplicit: two with-functions deep the repeated
-- parent pattern `false` does not match the parent's `true`.
module RejNestedStrippedExplicitBool where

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
t n false = 0
t n true rewrite +zero n with not true
t n true | x with x
t n false | x | true = 1
t n true | x | false = 2
