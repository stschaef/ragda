module RejQuotePostponedEarly where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)

data A : Set where
  c : A
  k : Nat → A
data B : Set where
  c : B
  k : Bool → B
  d : B

sel : {X : Set} → X → X → X
sel x _ = x

one : {X : Set} → X → Nat
one _ = 0

-- `quoteTerm (sel c d)` is checked while `c` is still ambiguous, so it is
-- postponed (DoQuoteTerm) and quoted once `c` is B.c. Quoting early would
-- see a meta in that argument position.
secondIsBc : Term → Bool
secondIsBc (def _ (_ ∷ arg _ (con f []) ∷ _)) = primQNameEquality f (quote B.c)
secondIsBc _ = false

p : secondIsBc (quoteTerm (sel c d)) ≡ false
p = refl
