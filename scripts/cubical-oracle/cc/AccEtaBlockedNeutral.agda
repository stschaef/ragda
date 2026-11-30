{-# OPTIONS --cubical #-}

-- At an eta record type, a term *blocked* on a meta is neutral
-- (Conversion.hs:325-339: `isNeutral Blocked{} = False` is commented out),
-- so `h _ x = h y x : Σ Nat (λ _ → Nat)` goes to compareAtom unexpanded,
-- where the injectivity of `h` (both clauses headed by `_,_`) compares the
-- spines and solves the meta := y.  Eta-expanding first instead gives
-- `h _ x .fst = h y x .fst`, an over-applied call whose heads are unknown,
-- and the meta stays unsolved.  Reduced from Cubical.Data.Fin.Properties
-- `Fin≠Fin` (swapFin's with-function).  The sibling
-- RejEtaBlockedNeutral asks for a second argument the spines disagree on.

module AccEtaBlockedNeutral where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

h : Bool → Nat → Σ Nat (λ _ → Nat)
h true  n = n , n
h false n = n , 0

postulate
  P : Σ Nat (λ _ → Nat) → Set
  p : (b : Bool) (x : Nat) → P (h b x)

test : (y : Bool) (x : Nat) → P (h y x)
test y x = p _ x
