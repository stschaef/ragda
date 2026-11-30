module Main where
-- A named domain by its binder (q) rather than its name (p).
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

t5 : h {q = 1} {r = 2} ≡ 3
t5 = refl
