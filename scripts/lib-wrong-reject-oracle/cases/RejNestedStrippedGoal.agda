-- Twin of AccNestedStripped: thm′ with a goal that is false
-- (`c + c`, not `c + b`); the nested with-clauses cannot prove it.
module RejNestedStrippedGoal where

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

thm′ : ∀ a b c → a + (b + c) ≡ (c + c) + a
thm′ a b c rewrite com b c with c + b
... | cb with com a cb
... | p rewrite p = refl
