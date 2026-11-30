{-# OPTIONS --rewriting --local-confluence-check #-}
-- The left-hand side of assoc contains g x y, which g-ss also rewrites
-- (step 2, checkConfluenceSub); the two reducts of g (g (suc a) (suc b)) c
-- do not join.  The rules are on separate pragmas, so step 1 alone sees no
-- top overlap with assoc (g (g k l) m against g (suc a) (suc b) does not
-- unify under onlyReduceTypes).
module RejLocalSubNotJoinable where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  g : Nat → Nat → Nat
  g-ss    : (a b : Nat) → g (suc a) (suc b) ≡ suc (g a b)
  g-assoc : (k l m : Nat) → g (g k l) m ≡ g k (g l m)

{-# REWRITE g-ss #-}
{-# REWRITE g-assoc #-}
