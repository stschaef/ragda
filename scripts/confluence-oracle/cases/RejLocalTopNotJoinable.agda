{-# OPTIONS --rewriting --local-confluence-check #-}
-- Two rules for f that overlap at the top, f zero, and disagree: step 1,
-- checkConfluenceTop, RewriteNonConfluent.  One pragma, so neither rule
-- sees the other when it is checked (#3795).
module RejLocalTopNotJoinable where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-any  : (n : Nat) → f n ≡ zero
  f-zero : f zero ≡ suc zero

{-# REWRITE f-any f-zero #-}
