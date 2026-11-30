{-# OPTIONS --experimental-lazy-instances #-}
-- Order twin (coordinator's skeptical read): the instance goal C (F ?n) is
-- met before the explicit argument fixes ?n.  Only cz survives while ?n is
-- open, so trying early commits ?n := zero; the argument then needs ?n = 1.
-- Lazy agda reaches the same goal with ?n = 1 and finds no candidate.
-- Both must reject.
module RejLazyInstOrder where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data F : Nat → Set where
  mk : (n : Nat) → F n

record C (A : Set) : Set where
  field val : Nat

instance
  cz : C (F zero)
  cz = record { val = 0 }
  cb : C Bool
  cb = record { val = 1 }

f : {n : Nat} → ⦃ C (F n) ⦄ → F n → Nat
f ⦃ c ⦄ _ = C.val c

t : f (mk 1) ≡ 0
t = refl
