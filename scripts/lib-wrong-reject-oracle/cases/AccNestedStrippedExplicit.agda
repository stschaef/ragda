-- Explicit parent patterns repeated two with-functions deep, under a
-- `rewrite`: they are stripped against the parent's (stripWithClausePatterns)
-- and re-checked in the nested with-function's context (updateRHS's
-- patSubst, Rules/Def.hs:745).
module AccNestedStrippedExplicit where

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
t (suc n) b | x | true = n
t (suc n) b | x | false = suc n

c₁ : t 3 true ≡ 3
c₁ = refl

c₂ : t 3 false ≡ 2
c₂ = refl
