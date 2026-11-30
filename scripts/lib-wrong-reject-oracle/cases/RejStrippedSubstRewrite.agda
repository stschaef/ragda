-- Twin of AccStrippedSubst, two with-functions deep under a `rewrite`:
-- the repeated parent pattern `c` binds, through its stripped pattern, to
-- `a` (= 4 here), not to `b`.
module RejStrippedSubstRewrite where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

+zero : ∀ n → n + 0 ≡ n
+zero zero = refl
+zero (suc n) rewrite +zero n = refl

g : Nat → Nat → Nat
g a b rewrite +zero a with a
g a b | zero with b
g c d | zero | k = c
g a b | suc n with b
g c d | suc n | k = c

c₄ : g 4 7 ≡ 7
c₄ = refl
