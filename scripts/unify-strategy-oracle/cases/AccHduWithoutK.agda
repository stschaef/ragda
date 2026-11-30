{-# OPTIONS --without-K #-}
-- Injectivity at an indexed data type (Vec), which needs the
-- higher-dimensional unification (Unify.hs:551): the index `suc n` is
-- generalised to the constructor's `suc n'`, `n' := n`, and the equation
-- then decomposes -- with no K, so it is fine under --without-K.
module AccHduWithoutK where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Vec (A : Set) : Nat -> Set where
  []   : Vec A zero
  _::_ : {n : Nat} -> A -> Vec A n -> Vec A (suc n)

f : {n : Nat} (x y : Nat) (xs ys : Vec Nat n) -> (x :: xs) == (y :: ys) -> x == y
f x .x xs .xs refl = refl

g : {n : Nat} (x y : Nat) (xs ys : Vec Nat n) -> (x :: xs) == (y :: ys) -> xs == ys
g x .x xs .xs refl = refl
