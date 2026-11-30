{-# OPTIONS --without-K #-}
-- The MGS.hlevels shape: a `where` function whose non-linear pattern
-- `a x (refl x)` shadows the enclosing clause's `x`, and unification solves
-- both occurrences to that outer `x` (a parameter of the where-module).
module AccParamSolvedVarWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Id {A : Set} : A → A → Set where
  refl : (x : A) → Id x x

f : (k : Nat) (x : Nat) (y : Nat) → Id x y → Nat
f k x = a
 where
  a : (y : Nat) (p : Id x y) → Nat
  a x (refl x) = x

test : f 7 3 3 (refl 3) ≡ 3
test = refl
