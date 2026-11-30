{-# OPTIONS --rewriting --local-confluence-check #-}
-- Rules whose left-hand sides do not unify, and a function defined
-- afterwards whose clauses match on nothing with rules.
module AccLocalNoOverlap where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Bool
  f-zero : f zero ≡ true
  f-suc  : (n : Nat) → f (suc n) ≡ false

{-# REWRITE f-zero #-}
{-# REWRITE f-suc #-}

not : Bool → Bool
not true  = false
not false = true

test : (n : Nat) → not (f (suc n)) ≡ true
test n = refl
