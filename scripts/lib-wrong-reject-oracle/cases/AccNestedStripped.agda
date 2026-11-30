-- Stripped patterns two with-functions deep: a `rewrite` (or `with … in`)
-- followed by nested `with`s.  updateRHS (Rules/Def.hs:745) substitutes
-- patSubst into every nested clause's stripped patterns; ragda refused
-- below the first level ("nested with-clause carrying inherited stripped
-- patterns, two with-functions deep"; stdlib Data.Fin.Permutation.Components
-- and a 70-module cone; test/Succeed/Rewrite's thm').
module AccNestedStripped where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

+zero : ∀ n → n + 0 ≡ n
+zero zero = refl
+zero (suc n) rewrite +zero n = refl

+suc : ∀ m n → m + suc n ≡ suc (m + n)
+suc zero n = refl
+suc (suc m) n rewrite +suc m n = refl

com : ∀ a b → a + b ≡ b + a
com zero b rewrite +zero b = refl
com (suc a) b rewrite com a b | +suc b a = refl

-- test/Succeed/Rewrite's thm'.
thm′ : ∀ a b c → a + (b + c) ≡ (c + b) + a
thm′ a b c rewrite com b c with c + b
... | cb with com a cb
... | p rewrite p = refl

-- A function computed through rewrite + nested with, checked on values.
f : Nat → Nat → Nat
f a b rewrite com a b with a + b
... | s with s
... | zero = 100
... | suc t = t

c₀ : f 0 0 ≡ 100
c₀ = refl

c₁ : f 2 3 ≡ 4
c₁ = refl

not : Bool → Bool
not true = false
not false = true

-- The stdlib shape: nested `with … in` and `rewrite` in the inner clauses.
g : (a b : Bool) → not a ≡ not a
g a b with not a in e
... | true rewrite e = refl
... | false with not b in e′
...   | true rewrite e′ = refl
...   | false rewrite e | e′ = refl
