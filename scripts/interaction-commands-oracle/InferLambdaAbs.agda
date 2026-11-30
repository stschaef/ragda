-- Inferred function types keep the binder's name where upstream does.
-- checkLambda's dontUseTargetType builds `telePi tel t1` on the type meta
-- `t1` as is (Rules/Term.hs:646), so `λ (z : A) → n` infers `(z : A) →
-- Nat`.  A record constructor's type is `telePi_ ftel rect`
-- (Rules/Record.hs:152), so every field is named: `(A : Set₁) → R`
-- (test/interaction/Issue8625; agda 2.9.0 itself crashes on `R.constructor`,
-- fixed upstream later, so a named constructor stands in).  A written
-- function type is `telePi` on the
-- instantiated codomain: `(z : A) → Nat` written prints `A → Nat`.
module InferLambdaAbs where

open import Agda.Builtin.Nat

record R : Set₂ where
  constructor mkR
  field B : Set₁

record S (X : Set) : Set where
  constructor mk
  field
    x : X
    y : Nat

postulate
  A : Set
  n : Nat
  a : A

f : (z : A) → Nat
f z = n
