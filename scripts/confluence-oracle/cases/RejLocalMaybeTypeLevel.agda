{-# OPTIONS --rewriting --local-confluence-check #-}
-- Fail/ConfluenceTypeLevelReduction under the local check: unifying
-- f u (a u) with f u' (b u') compares a _u =?= b _u' at A _u, which is
-- blocked, so tryUnification is left with a constraint:
-- RewriteMaybeNonConfluent.
module RejLocalMaybeTypeLevel where

open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

data Unit : Set where unit : Unit

A : Unit → Set
A unit = ⊤

postulate
  a b : (u : Unit) → A u
  f : (u : Unit) → A u → Bool
  f-a : (u : Unit) → f u (a u) ≡ true
  f-b : (u : Unit) → f u (b u) ≡ false

{-# REWRITE f-a #-}
{-# REWRITE f-b #-}
