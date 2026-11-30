{-# OPTIONS --allow-unsolved-metas #-}
-- The must-fail for keeping the record in compare_term_inner's MetaV arm.
-- agda solves the instance meta to `A′.i`, i.e. `suc x`, so the call is
-- `f (suc x)` from `f (suc x)`: no descent, [TerminationIssue].  If this port
-- leaves the meta open, upstream's optimistic order for it (decr by the
-- pattern's depth, 1) would read the call as descending; only the record
-- (CannotDecide) keeps that from being exit 0.
module RejMetaArgUnderSolved where
open import Agda.Builtin.Nat

data Empty : Set where

it : ⦃ Nat ⦄ → Nat
it ⦃ n ⦄ = n

f : Nat → Empty
f zero    = f zero
f (suc x) = f it where open import RejMetaArgLib.Import {b = suc x} as A′

absurd : Empty
absurd = f zero
