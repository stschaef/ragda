{-# OPTIONS --experimental-lazy-instances #-}
-- AccLazyInstOrder with the value of the candidate that ?n = 1 rules out.
-- ?n is open (upstream postpones on the discrimination tree, this port on
-- the two survivors); the explicit argument fixes ?n = 1 and cs is chosen.
module RejLazyInstOrder2 where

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
  cs : C (F (suc zero))
  cs = record { val = 1 }
  cb : C Bool
  cb = record { val = 2 }

f : {n : Nat} → ⦃ C (F n) ⦄ → F n → Nat
f ⦃ c ⦄ _ = C.val c

t : f (mk 1) ≡ 0
t = refl
