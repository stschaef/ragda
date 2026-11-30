{-# OPTIONS --experimental-lazy-instances #-}
-- The goal `C ?A (λ n → P (suc n))` reaches both instances in the
-- discrimination tree (a non-constant lambda is a wildcard there) and is
-- blocked on `?A`, which nothing else solves.  At the end of the declaration
-- `wakeupConstraints_` runs under stInstanceHack (Rules/Decl.hs:231), every
-- candidate is tried, and only `c1` fits, which solves `?A := Nat`.
module AccLazyHack where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record C (A : Set) (F : Nat → Set) : Set where
  field val : Nat

postulate
  P Q : Nat → Set

instance
  c1 : C Nat (λ n → P (suc n))
  c1 = record { val = 1 }
  c2 : C Bool (λ n → Q (suc n))
  c2 = record { val = 2 }

get : {A : Set} (F : Nat → Set) ⦃ _ : C A F ⦄ → Nat
get F ⦃ c ⦄ = C.val c

test : get (λ n → P (suc n)) ≡ 1
test = refl
