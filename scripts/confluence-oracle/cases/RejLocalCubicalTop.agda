{-# OPTIONS --cubical --rewriting --local-confluence-check #-}
-- Under --cubical (ConfluenceForCubicalNotSupported, checked all the same): two rules for f that disagree at f zero: step 1,
-- checkConfluenceTop, RewriteNonConfluent.  One pragma, so neither rule
-- sees the other when it is checked (#3795).
module RejLocalCubicalTop where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-any  : (n : Nat) → f n ≡ zero
  f-zero : f zero ≡ suc zero

{-# REWRITE f-any f-zero #-}
