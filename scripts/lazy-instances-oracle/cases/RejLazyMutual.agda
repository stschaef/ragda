{-# OPTIONS --experimental-lazy-instances #-}
-- AccLazyOverlap with one candidate (`c-bool`) defined in the mutual block of
-- the use.  shouldBlockOverlap's `mutual <&> (`Set.disjoint` cands)` (the
-- #7186 workaround, InstanceArguments.hs:243) then does not block: the goal
-- `C ?A` is tried while `?A` is a meta, the overlap rules drop `c-gen`, and
-- nothing fits `C (List Bool)`.
module RejLazyMutual where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List

record C (A : Set) : Set where
  field dummy : Nat

postulate
  instance
    c-gen  : ∀ {A : Set} → C (List A)
    c-nat  : C (List Nat)
{-# OVERLAPPING c-nat #-}

record D (B : Set) : Set where
  field dummy : Nat

postulate
  instance d-nat : D Nat

foo : {A B : Set} ⦃ _ : D B ⦄ ⦃ _ : C A ⦄ → B → A → Nat
foo _ _ = 0

mutual
  instance
    c-bool : C Bool
    c-bool = record { dummy = 0 }

  test : Nat
  test = let f = foo 0 in f (true ∷ [])
