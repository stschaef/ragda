{-# OPTIONS --experimental-lazy-instances #-}
-- The goal's type is never determined: two candidates remain at the end of
-- the declaration (stInstanceHack tries both, both fit), so the instance
-- meta stays unsolved.  Solving it early by picking one would be a wrong
-- accept.
module RejLazyInstUnsolved where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record Default (A : Set) : Set where
  field def : A
open Default ⦃ ... ⦄

instance
  dNat : Default Nat
  dNat = record { def = 3 }
  dBool : Default Bool
  dBool = record { def = true }

postulate
  F : {A : Set} → A → Set

y : Set
y = F def
