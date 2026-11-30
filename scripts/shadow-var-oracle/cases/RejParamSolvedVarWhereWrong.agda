{-# OPTIONS --without-K #-}
-- Twin of AccParamSolvedVarWhere: the pattern `x` is the where-module's `x`
-- (3), not `k` (7).
module RejParamSolvedVarWhereWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Id {A : Set} : A → A → Set where
  refl : (x : A) → Id x x

f : (k : Nat) (x : Nat) (y : Nat) → Id x y → Nat
f k x = a
 where
  a : (y : Nat) (p : Id x y) → Nat
  a x (refl x) = x

test : f 7 3 3 (refl 3) ≡ 7
test = refl
