{-# OPTIONS --experimental-lazy-instances #-}
-- The goal `C ?A` is first met while `?A` is a meta.  Tried then, the overlap
-- rules drop `c-gen` (overlapped by `c-nat`), the survivors are stored, and
-- once `?A := List Bool` none of them fits.  Under
-- --experimental-lazy-instances the discrimination tree lookup is blocked on
-- `?A` with more than one candidate, so the goal waits (shouldBlockOverlap,
-- InstanceArguments.hs:206).
module AccLazyOverlap where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List

record C (A : Set) : Set where
  field dummy : Nat

postulate
  instance
    c-gen  : ∀ {A : Set} → C (List A)
    c-nat  : C (List Nat)
    c-bool : C Bool
{-# OVERLAPPING c-nat #-}

record D (B : Set) : Set where
  field dummy : Nat

postulate
  instance d-nat : D Nat

foo : {A B : Set} ⦃ _ : D B ⦄ ⦃ _ : C A ⦄ → B → A → Nat
foo _ _ = 0

id' : {A : Set} → A → A
id' x = x

bar : {A : Set} → (A → Nat) → A → Nat
bar f x = f x

test : Nat
test = let f = foo 0 in f (true ∷ [])
