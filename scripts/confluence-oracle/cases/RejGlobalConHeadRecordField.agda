{-# OPTIONS --rewriting --confluence-check #-}
-- Fail/Issue3538-2-record: a rule on a record constructor against the
-- projection's clause.  The constructor's defMatchable holds the fields
-- (Rules/Record.hs:391); without it step 3 never meets unD-clause1.
module RejGlobalConHeadRecordField where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}
record R : Set₁ where
  constructor c
  field unD : Set
open R
postulate rew : c (Nat → Nat) ≡ c (Nat → Bool)
{-# REWRITE rew #-}
