{-# OPTIONS --cubical #-}
-- The quoted reference to a system lambda, `def (quote x) (drop n ts)`,
-- unquotes again: inside the module (its parameter re-applied by
-- freeVarsToApply) and outside it.
module AccSystemLamRoundTrip where

open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

macro
  nf : Term → Term → TC ⊤
  nf t hole = normalise t >>= unify hole

module N (b : Bool) where
  P : (i : I) → Partial (i ∨ ~ i) Bool
  P i = λ { (i = i0) → b ; (i = i1) → true }

  inside : (i : I) → Partial (i ∨ ~ i) Bool
  inside i = nf (P i)

outside : (i : I) → Partial (i ∨ ~ i) Bool
outside i = nf (N.P false i)
