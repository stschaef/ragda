{-# OPTIONS --experimental-lazy-instances #-}
-- As AccLazyOverlap, with the meta one level down: the goal is `C (List ?X)`
-- when first met.  `c-nat`'s path cases on the position of `?X`, so the
-- lookup is blocked on `?X` (two candidates), and the goal waits until
-- `?X := Bool`, where only `c-gen` fits.
module AccLazyDeep where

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

foo : {X B : Set} ⦃ _ : D B ⦄ ⦃ _ : C (List X) ⦄ → B → X → Nat
foo _ _ = 0

test : Nat
test = let f = foo 0 in f true
