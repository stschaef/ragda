-- Twin of AccNestedStripped: `f 2 3` is `pred (2 + 3)`, i.e. 4, not 5.
module RejNestedStrippedValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

+zero : ∀ n → n + 0 ≡ n
+zero zero = refl
+zero (suc n) rewrite +zero n = refl

+suc : ∀ m n → m + suc n ≡ suc (m + n)
+suc zero n = refl
+suc (suc m) n rewrite +suc m n = refl

com : ∀ a b → a + b ≡ b + a
com zero b rewrite +zero b = refl
com (suc a) b rewrite com a b | +suc b a = refl

f : Nat → Nat → Nat
f a b rewrite com a b with a + b
... | s with s
... | zero = 100
... | suc t = t

c₁ : f 2 3 ≡ 5
c₁ = refl
