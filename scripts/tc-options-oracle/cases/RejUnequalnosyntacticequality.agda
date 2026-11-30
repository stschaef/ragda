{-# OPTIONS --no-syntactic-equality #-}
module RejUnequalnosyntacticequality where
-- tag: UnequalTerms

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

t : (f : Nat → Nat) (n : Nat) → f (n + 1) ≡ f (1 + n)
t f n = refl
