-- updateRHS's patSubst (Rules/Def.hs:745): the stripped patterns of a
-- nested with-clause live in the parent with-function's argument context
-- (a b w) and must be moved to the parent clause's left-hand-side context
-- (a b, with w := zero / suc n).  The repeated parent patterns `c d` bind
-- through those stripped patterns, so without the substitution `d` would
-- name the wrong variable.
module AccStrippedSubst where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat → Nat
f a b with a
f a b | zero with b
f c d | zero | k = d
f a b | suc n with b
f c d | suc n | k = c + n

c₁ : f 0 5 ≡ 5
c₁ = refl

c₂ : f 3 5 ≡ 5
c₂ = refl

-- Two with-functions deep, under a `rewrite`.
+zero : ∀ n → n + 0 ≡ n
+zero zero = refl
+zero (suc n) rewrite +zero n = refl

g : Nat → Nat → Nat
g a b rewrite +zero a with a
g a b | zero with b
g c d | zero | k = d
g a b | suc n with b
g c d | suc n | k = n

c₃ : g 0 7 ≡ 7
c₃ = refl

c₄ : g 4 7 ≡ 3
c₄ = refl

h : Nat → Nat → Nat
h a b rewrite +zero a with a
h a b | zero with b
h c d | zero | k = c
h a b | suc n with b
h c d | suc n | k = c

c₅ : h 4 7 ≡ 4
c₅ = refl
