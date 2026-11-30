{-# OPTIONS --rewriting --local-confluence-check #-}
-- The rule added *second* is the inner one: h-ss is checked after h-assoc is
-- already in the signature, so the overlap is found by step 3 (rules of the
-- symbols that match on h, i.e. h itself through defMatchable).
module RejLocalStep3NotJoinable where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  h : Nat → Nat → Nat
  h-assoc : (k l m : Nat) → h (h k l) m ≡ h k (h l m)
  h-ss    : (a b : Nat) → h (suc a) (suc b) ≡ suc (h a b)

{-# REWRITE h-assoc #-}
{-# REWRITE h-ss #-}
