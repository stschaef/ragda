module RejRewriteWhereLeak where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : (n : Nat) → n ≡ 0 → Nat
f n eq rewrite eq = y
  where
    y : Nat
    y = 0

g : Nat
g = y
