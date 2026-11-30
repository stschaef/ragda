{-# OPTIONS --cubical #-}
-- `AccOccursReduct` claiming the solution is `P b`: the reduct is `P a`.
module RejOccursReductValue where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x

postulate
  A : Set
  a b : A
  P : A → Set
  u : (i : I) → P (refl {x = a} i)

c : {X : Set} → (I → X) → Set
c {X} _ = X

test : c u ≡ P b
test _ = P b
