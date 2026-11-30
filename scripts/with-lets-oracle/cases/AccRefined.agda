module AccRefined where

open import WLBase

-- The with-clause refines a variable the inherited binding mentions:
-- matching `refl : m ≡ k` identifies m and k, and `base` follows.
h : Nat → Nat → Nat
h zero n = n
h base@(suc k) n = helper k refl
  where
  helper : (m : Nat) → m ≡ k → Nat
  helper m e with e
  ... | refl = base

neutral : (k n : Nat) → h (suc k) n ≡ suc k
neutral k n = refl

-- Two levels: a with-clause of a with-clause.
h₂ : Nat → Nat → Nat
h₂ zero n = n
h₂ base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | suc x = x
  ... | zero with zero
  ...   | zero  = base + m
  ...   | suc y = y

two : (k n : Nat) → h₂ (suc k) n ≡ suc (k + n)
two k n = refl
